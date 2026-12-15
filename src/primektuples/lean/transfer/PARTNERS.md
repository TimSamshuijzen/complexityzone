# When every partner comparison fails

The [partner test](COLLISIONS.md) groups starts by the prime that
first deletes them and the offset it hits. It charges the starts in
a group only if **every** eligible start fails a comparison with
surviving partners. This note bounds that charge from above, improves
the test, and extends the unconditional lower bound for pairs.

## Main results

For every fixed admissible pair $H$ and all sufficiently large $x$,

$$
 \boxed{R(\lfloor x^{41/200}\rfloor)
    \ge \frac{3}{1000}(x+1)\rho(\lfloor x^{41/200}\rfloor).}
$$

Here $R(v)$ counts starts $0\le n\le x$ that survive through $v$, and
$\rho(v)$ is their predicted fraction from a full period.
The new exponent $0.205$ is a small increase over the previous
Lean range $\alpha<60/293\approx 0.204778$.
The [context for these bounds](LOWER.md#proven-positive-fractions)
includes stronger classical sieve results.

For the comparison near the square root, write

$$
 X=x+1,\quad u=\lfloor x^{1/5}\rfloor,\quad
 y=\lfloor\sqrt{x}\exp(-\sqrt{\log x})\rfloor,\quad
 M=X\rho(u),\qquad B=M/\sqrt{\log x}.
$$

Let $U(T)$ be the number of charged starts defined below.
For each fixed $\delta>0$ the first inequality holds simultaneously
for all real $T>0$ once $x$ is sufficiently large. The second uses
the single threshold 2.

$$
 \begin{aligned}
 U(T)&\le \max\left(0,\frac{36 M}{5T}-(1-\delta)B-R(y)\right),\\
 R(y)+U(2)&>\frac{3}{1000}M .
 \end{aligned}
$$

In particular
[`two_partner_test`](TupleTransfer/TwoPartners.lean) gives

$$
 \boxed{U(2)\le M/1000\quad\Longrightarrow\quad
 R(y)>M/500,\qquad
 \frac{\pi_H(x)(\log x)^2}{x}\ge\frac{P_H}{100}.}
$$

Here $\pi_H(x)$ counts actual prime pairs and
$P_H=S_H(2e^{-\gamma})^2$ is the limiting sieve prediction at the
square root, with $S_H$ the singular series.
It suffices for the hypothesis to hold at arbitrarily large $x$.
This would give a positive upper limit on the normalized prime count.
**That hypothesis remains open.** The unconditional upper bound
at $T=2$ still allows $3.6 M$ before subtracting the other terms.

The [follow-up estimates](CONCENTRATION.md) charge only the excess
above twice the current mean, with a weight for the remaining primes.
They also give a separate test using intersections on a fixed set
of starts.

## The local comparison

For $u<p\le y$ prime and $h\in H$, the row $F_{p,h}$ consists of
starts still alive just before $p$ with $p\mid n+h$. Write $d$ for
its size, $N=R(p-1)$ and $R=R(p)$. Different rows are disjoint
when $u$ exceeds all the offsets. Put $P(n)=\prod_{g\in H}(n+g)$.

For $n\in F_{p,h}$ above $B$, count partners $m>B$ with $|n-m|>B$.

* $a(n)$ counts partners in the same row with $\gcd(P(n),P(m))=p$.
* $j(n)$ counts starts alive before $p$ with $\gcd(P(n),P(m))=1$.
  These all survive $p$.

One witness $p\,a(n)\le T(j(n)+B)$ clears the entire row.
Otherwise all its starts above $B$ count toward $U(T)$.

### Sharper local estimates

For every fixed $\delta>0$ the following hold uniformly over all
the rows and their starts once $x$ is large. They work for all
nonempty admissible patterns at a [proven starting depth](TupleTransfer/StartingDepth.lean).

$$
 p\,\#\{m\in F_{p,h}:m\le B\}\le\delta B,\qquad
 0\le p(d-a(n))\le\delta B,\qquad 0\le N-j(n)\le\delta B .
$$

To see this, take a fixed earlier sieve through the prime of index
$w$. Put $r_w=\rho(p_w)$, let $D_w$ denote its Legendre error bound
and put $A=X/u$. The two short intervals that exclude small and
nearby partners contain at most $5Br_w+4D_w$ earlier survivors.
In the class $-h\bmod p$ the corresponding bound is
$5Br_w/p+4D_w$. This uses the difference of two prefix estimates
for a progression, with $p$ coprime to the earlier primorial.
See [SiftedWindows](TupleTransfer/SiftedWindows.lean).

The [extra prime factor estimate](COLLISIONS.md#how-many-partners-can-be-excluded)
can use $A$ in place of $B$ because it has no distance restriction.
Thus one common error for all three bounds is

$$
 \eta=5Br_w+(4D_w+C)A,\qquad
 C=7+2|H|^2\,\frac{\log(2X)}{\log u}.
$$

First choose $w$ with $5r_w<\delta$. Then $C$ stays bounded and
$B/A\to\infty$ as $x$ grows. Hence $\eta\le\delta B$ eventually.
See [PartnerPrecision](TupleTransfer/PartnerPrecision.lean) and
[`precision_eventually`](TupleTransfer/WindowScale.lean).

### When a charge is possible

Suppose $p d\le cM$ throughout the interval. Any positive charge
forces $T(N+B-\eta)<p d\le cM$. Thus the population **before** the
first charge is below $cM/T-B+\eta$. Every charged start is removed
from this population and $R(y)$ of its starts survive. Equivalently,
telescope the count clipped from above at that height. This proves
the first bound on $U(T)$ once $c=36/5$ is supplied below.

For general patterns [HitCeiling](TupleTransfer/HitCeiling.lean)
gives $p d\le KX\rho(p-1)\le KM$ with the existing class constant
$K$. Applying the class estimate to one offset avoids the factor
$|H|$ in a bound using all deletions at $p$.
See [PartnerTail](TupleTransfer/PartnerTail.lean) and
[PairTail](TupleTransfer/PairTail.lean).

## Using the full length of a progression

If $p\le x^\beta$, the progression available for $n$ has length
parameter $X/p\ge x^{1-\beta}$. Upper-bound the row by keeping only
the sieve through the *initial* cutoff $\lfloor x^\alpha\rfloor$.
The [integer certificate](TupleTransfer/PairTable.lean) for pairs
applies at any grid index $120\le j\le840$ satisfying

$$
 \frac{j}{60}\,\alpha<1-\beta .
$$

Indeed the logarithm of the length is at least $(1-\beta)\log x$,
and the fixed shift in the certificate's size parameter is negligible.
The sieve modulus at the initial cutoff is coprime to every new prime.
This gives $p d\le (1+\mathrm{hi}(j)/10^{10})X\rho(\lfloor x^\alpha\rfloor)$.
See [ClassLength](TupleTransfer/ClassLength.lean) and
[PairRows](TupleTransfer/PairRows.lean).

| Initial exponent $\alpha$ | Last exponent $\beta$ | $j$ | Certified factor | Rounded up |
| --- | --- | ---: | ---: | ---: |
| $1/5$ | $1/2$ | 149 | 7.1740275917 | $36/5$ |
| $20477/100000$ | $41/200$ | 232 | 2.9590997527 | $3$ |
| $1/5$ | $41/200$ | 238 | 2.8117820948 | $141/50$ |

### Extending the positive fraction

Set $v=\lfloor x^{0.20477}\rfloor$, $w=\lfloor x^{0.205}\rfloor$.
The lower certificate at $j=293$ yields
$R(v)\ge (49/5000) X\rho(v)$. The second row of the table bounds
the losses between $v$ and $w$ by

$$
 R(v)-R(w)\le 3X\rho(v)\sum_{v<p\le w}\frac2p
 \le 3X\rho(v)\log\frac{\rho(v)}{\rho(w)} .
$$

The coefficient $3\log(\rho(v)/\rho(w))$ tends to
$6\log(20500/20477)<17/2500$. Subtracting gives
$R(w)\ge(3/1000)X\rho(v)\ge(3/1000)X\rho(w)$ eventually.
This is [`pair_extended`](TupleTransfer/RowSurvival.lean).

There is an immediate consequence for the original partner test.
The ratio $X\rho(w)/M$ tends to $(40/41)^2$, so eventually
$1000 R(w)\ge (141/50)M$. The last row of the table then rules out
every charge up to $w$ at every $T\ge1000$ using $\eta\le B$.
Thus [`later_only`](TupleTransfer/PairTail.lean) restricts the search
to $w<p\le y$ with the original buffer. The threshold 2 used for
the fixed test is outside this conclusion.

## Consequences for the remaining estimates

Put $L=\log(\rho(u)/\rho(y))$. At a row with a witness,
$p d\le T(R+B)+\eta$. In the other rows charge the starts above $B$
and use $p\,\#\mathrm{small}\le\eta$. The earlier logarithmic
telescoping argument gives the sharper inequality

$$
 (R(u)+B)e^{-TL}\le R(y)+B+\eta L+U(T).
$$

For $T=2$, divide by $M$, take $\eta\le B$ and use
$R(u)\ge(3/25)M$. The lower bound for $(R(y)+U(2))/M$ tends to
$(3/25)(4/25)^2=0.003072$, strictly above $0.003$.
[TwoPartners](TupleTransfer/TwoPartners.lean) transfers the remaining
$M/500$ to actual prime pairs by the [incomplete sieve comparison](WINDOWS.md).

At variable thresholds, if there were only finitely many prime pairs,
[`sharp_obstruction`](TupleTransfer/WitnessMargin.lean) implies,
for all sufficiently large $x$ and all $T$ in the indicated range,

$$
 0\le \frac{11}{6}T\le \log\sqrt{\log x}-6
 \quad\Longrightarrow\quad
 U(T)>\frac{M}{30}\exp(-11T/6).
$$

Here $\lim L=\log(25/4)<11/6$. Exceeding $30B$ survivors suffices
for infinitude along an unbounded sequence, since
$30\cdot25/4>180$ in the previous composite bound.
For example at $T=(\log\log x)/8$ it now suffices to prove
$U(T)\le M/(30(\log x)^{11/48})$ infinitely often. The upper bound
proved here is only of order $M/\log\log x$ at that threshold.

### Accuracy of the exchange sum

Write $E$ for the [sum of ratios of ordered partner counts](COLLISIONS.md#a-two-sided-estimate)
and $D(b)=\log((R(u)+b)/(R(y)+b))$.
The following bounds hold whenever $0\le\eta<B$.

$$
 D(B)-2\eta L/B\le E\le D(B-\eta)\le D(B)+\eta/(B-\eta).
$$

For a single row the ratio $e$ satisfies
$d\le e(R+B)+2\eta/p$ and $e(N+B-\eta)\le d$.
The first inequality includes an extra $\eta/p$ for omitting small
first starts. The second uses $j(n)+B\ge N+B-\eta$ for each first
start individually. On summing over offsets, use the upper and lower
bounds for the logarithmic drop and telescope. Taking $\eta=\delta B$
with arbitrarily small fixed $\delta$ gives

$$
 E-D(B)\longrightarrow 0.
$$

This replaces the bounded error in the earlier result. It also
explains the difficulty of estimating $E$ independently.
[RatioPrecision](TupleTransfer/RatioPrecision.lean),
[ExchangeError](TupleTransfer/ExchangeError.lean) and
[ExchangeLimit](TupleTransfer/ExchangeLimit.lean) prove the estimates.
[PairMargin](TupleTransfer/PairMargin.lean) shows that the saving
required in the pair test can be reduced from 8 to 6. It suffices that
$E\le\log\sqrt{\log x}-6$ at arbitrarily large $x$.

## Finite check for twins

A separate [integer scan](../checks/partner_windows.cpp) found
$U(2)=0$ for **every integer** $10^5\le x\le10^9$ for $H=\{0,2\}$.
In fact the comparison passed at $T=7/5$. This finite computation
is outside Lean. It does not show that the asymptotic threshold
has been reached.

The program avoids rounding any logarithms. Throughout this range
$\log x>9$, $e^3>16$ and $\rho(u)\le\rho(7)=1/14$.
It suffices to cover all primes satisfying
$256p^2\le x<p^5$ and every buffer with
$0\le\lfloor B\rfloor\le\lfloor(x+1)/42\rfloor$.

For each prime the scan partitions those $x$ into consecutive
integer intervals $[l,r]$. Write $b=\lfloor(r+1)/42\rfloor$.
It finds one $b<n\le l$ in the row with $n+h=pq$ and
$n+2-h=s$, where $q,s$ are prime. The witness works for the
whole interval.

1. For the upper bound on $p\,a(n)$ count all hits in that row up
   to $r$, subtract the witness itself and multiply by $p$.
2. For the lower bound on $j(n)$ use only starts $m\le l$ surviving
   through $p$ with $m>b$ and $|n-m|>b$. Remove at most
   $2\lfloor(l+2)/q\rfloor+2\lfloor(l+2)/s\rfloor$ to cover every
   possible shared prime other than $p$.
3. Compare the upper bound with $7/5$ times the lower bound using
   integer multiplication. This even omits the favorable $+B$ in
   the denominator.

The scan passed all 25,540 combinations of prime, offset and interval.
The largest ratio of the two bounds was $9570/6877$ at $p=11$,
$h=0$, $[l,r]=[127632,134013]$, $n=124487$.
Direct gcd enumeration at these endpoints gives the tighter lower
bound 6901 for $j(n)$.

To reproduce from `primektuples/lean` on Linux, run

```sh
g++ -O3 -std=c++17 checks/partner_windows.cpp -o /tmp/partner_windows
/tmp/partner_windows
python3 checks/test_collision_pairs.py
```

For the Lean results see the [build instructions](README.md#build-and-verification)
and [dependency audit](TupleTransfer.lean).

## What remains

The finite witnesses have one member of the form $pq$ with $q$ prime.
Their other member is prime. Requiring such a start in every row would add
simultaneous primality conditions. The theorem permits **any** witness.
One useful next target is to count all the starts deleted in rows where
the forbidden residue contains more than twice the mean number of
starts per residue. The local estimates above show that
a charged row must have this property for large $x$, since
$2(N+B-\eta)<p d$ and $\eta\le B$. Only those rows can contribute
to $U(2)$.
