# Ordered trial primes on neighboring members

## Results

Compare the trial-prime counts of the [cubic sieve](transfer/CONCENTRATION.md)
with the smaller divisors in the [binary and ternary test](SWITCHED_SEMIPRIMES.md).
On each member use its **own** square root as the trial cutoff. This leaves
one mixed third moment with products that can exceed the endpoint $X$.

* The long part $U$ is bounded above by a sum $H$ using only extra
  divisor products at most $X$. The resulting lower bound for prime
  pairs is [proved in Lean](BitstringSieve/OrderedTrials.lean). It is
  valid on arbitrary eligible samples and at any fixed gap.
* At gap two, pairing the two orientations gives the additional bounds
  $U\le 9(B+F)$ and $U-E\le 4B+2Q$ defined below. The earlier
  [sieve estimates](HIT_SPLITS.md) then give
  $\limsup U/\mathcal N<20.030$ and
  $\limsup (U-E)/\mathcal N<13.323$. These deductions are on paper.
  The earlier 2.409 applies to a different weight and a different long term.
* At $x=10^8$ the new short tests alone give at least 20,152 eligible
  twins. At $10^9$ the full sum is negative. Applying the same inequality
  to just the lower half of that sample gives at least 755,267.
  Positivity at arbitrarily large cutoffs remains open.

## 1. The local binary weight

Put $X=x+2$, $u=\lfloor X^{1/5}\rfloor$, $v=u+1$. Take both $n,n+2$
squarefree with $2\le n\le x$ and all prime factors at least $v$.
Let $N$ count the prime pairs among the chosen starts. In an orientation
write the members as $m,t$ and set

$$
P(m)=\{a\mid m:a\text{ prime},\ a^2\le m\},\qquad
i=|P(m)|,\qquad A=\#\{a\mid m:1<a<\sqrt m\}.
$$

Write $j,A'$ for the corresponding quantities on $t$. Use the weight

$$
K=3-2(i+j)+i(i-1)+j(j-1)-A-A'-AA'
       +2(Aj+A'i)-ij(i+j-2).
$$

At most four factors are possible because $v^5>X$. If $r=\omega(m)$
then $A=2^{r-1}-1$ by complementary subsets. At most one prime exceeds
$\sqrt m$. With four factors even that is impossible since the other
three have product at least $v^3>\sqrt m$. Here is the full table of
$K$ indexed by $(r,i)$. The labels mean prime, semiprime, unbalanced
three, balanced three and four.

| | P (1,0) | S (2,1) | D (3,2) | B (3,3) | F (4,4) |
|---|---:|---:|---:|---:|---:|
| P | 3 | 0 | −2 | 0 | 0 |
| S | 0 | 0 | 0 | 0 | 0 |
| D | −2 | 0 | 0 | −2 | −6 |
| B | 0 | 0 | −2 | −12 | −18 |
| F | 0 | 0 | −6 | −18 | −36 |

Thus $\sum K\le3N$. Every start containing a semiprime contributes
zero. See [JointSieve.lean](BitstringSieve/JointSieve.lean),
`semiprime_zero` and `local_bound`. Put $E=3N-\sum K$. The table
expresses $E$ by the negative cells alone.

The last subtraction counts a trial $a\in P(m)$ and a pair $p<q$
in $P(t)$ with weight two, in both orientations. Call the product
long if $apq>X$. Let $U$ be the sum of those weights and let
$C_{\rm loc}$ be the sum of $K$ omitting the long subtraction.
Consequently

$$
3N=C_{\rm loc}-(U-E),\qquad
3N\ge C_{\rm loc}-U\ge C_{\rm loc}-H .
$$

Here $C_{\rm loc}$ counts only short products. Each within-member
pair divides its member and two smaller divisors on opposite members
have product at most $X$. As in the previous tests, the base
squarefreeness and roughness restrictions remain in force.

## 2. A short upper bound for the whole long term

Fix $a\in P(m)$. For $p<q$ in $P(t)$ put $f=t/(pq)$. Then

$$
 apq>X\quad\Longleftrightarrow\quad fX<at .
$$

A long pair has $pq>\sqrt X$ and $1<f<\sqrt t$ since $p<q\le\sqrt t$.
Also $f<a$. Different pairs have different complements by prime
factorization. A composite complement can be charged directly to a
smaller divisor of $t$. A prime complement forces $t$ to have exactly
three prime factors, all in $P(t)$.

Define the following three nonnegative costs. In the tests put
$h(f)=\mathbf1_{fX<at}$ and $w(f)=3h(f)\mathbf1_{af^2>X}$.

$$
\begin{aligned}
M_a &= \sum_{f\in P(t)} w(f),\\
D_a &= 2\!\!\sum_{\substack{f\mid t,\ 1<f<\sqrt t\\ f\ {\rm composite}}} h(f),\\
R_a &= \sum_{\substack{c<d,\ c,d\in P(t),\ acd\le X\\
                         e=t/(cd),\ d<e,\ e^2\le t}}
       \big[2h(c)+2h(d)-w(d)\big]_+ .
\end{aligned}
$$

The brackets denote the positive part. Importantly, the recovery term
$R_a$ imposes **no primality test on $e$**. Also $af^2>X$ is a size
comparison. It requires just $a\mid m$ and $f\mid t$, with $af\le X$.
The composite divisor test can be implemented by enumerating products
of two primes below $\sqrt t$ since three factors exceed $\sqrt t$.

**Claim.** With both orientations included,

$$
\boxed{U\le H=\sum_{(m,t)}\sum_{a\in P(m)}(M_a+D_a+R_a).}
$$

If no long pair has prime complement, inject all long pairs into the
divisors counted by $D_a$. Otherwise write $t=cde$ with trial primes
$c<d<e$. The number of ordered long pairs at this $a$ is
$2(h(c)+h(d)+h(e))$.

* If $acd\le X$, then $h(e)=0$. The pair $c,d$ is present in $R_a$.
  Its contribution together with $w(d)$ pays at least $2h(c)+2h(d)$.
* If $acd>X$, all three pairs are long. Both $ad^2$ and $ae^2$ exceed
  $X$. Thus $w(d)=w(e)=3$ and the two marks pay for all six orders.
  No triple needs to be tested in this case.

This proves the claim. In fact, for exactly three balanced primes in
the first case the cost is exact. The smallest factor cannot be marked,
and if $d$ is marked then $h(c)=h(d)=1$. In the second case the excess
is three precisely when $c$ is marked as well.

The [formal proof](BitstringSieve/OrderedTrials.lean) includes
`inject_leftover`, `prime_shape`, `triangle_bound` and `long_bound`.
`mixed_bound` adds the short pairs back in. `lower_bound` evaluates
the result using only the short counts. `supply` requires strict
positivity along an unbounded sequence of roughness cutoffs. The proof
does not require a fixed fraction of a predicted main term.

## 3. Pairing the orientations

Let $B,F$ count **member occurrences** of the indicated types over
both orientations. Let $Q$ count the splits $t=cde$, $1<c<d<e<cd$,
having at least one $a\in P(m)$ with $acd>X$. Each split counts once.
A B member gives one such candidate split before requiring the hit.
An F member gives three, since each prime is below $X^{2/5}$ and
each pair is above it, and one pair in each complementary pairing is
smaller. No other member has such a split.

The exact finite inequalities are

$$
\boxed{U\le 9(B+F),\qquad U-E\le 4B+2Q.}
$$

To see the contribution to $U$ oriented toward a B member $t=cde$,
count, for each $a\in P(m)$, how many of $c,d,e$ are below $at/X$.
Call this rank $r_a$. Multiply the sum of ranks by two for the orders.

* **B opposite P or S.** There is at most one trial on the other
  member. The maximum is six orders. More than four requires
  $eX<at$, which gives a hit for $Q$.
* **B opposite D.** The two trials on D have product below
  $\sqrt m$. A rank of three requires $a>eX/t\ge X^{1/3}$,
  and multiplying by the other trial would already exceed $\sqrt X$.
  If one rank is at least two and the other positive, the product
  exceeds $cd(X/t)^2>\sqrt X$ since $cd>\sqrt t$. Thus the sum
  of ranks is at most two.
* **B opposite B.** The tests $fX<at$ and $aX<fm$ exclude one
  another since $m,t\le X$. Each of the nine cross pairs of primes
  supplies at most two orders across both orientations together.
  The loss $E$ on this cell is 12, leaving at most six.
* **F as the member supplying two trials.** A long complement is
  a smaller pair of primes $f>X^{2/5}$. All single primes of F are
  smaller than $f$, so the other two primes and $f$ form a split
  counted by $Q$. At most one trial on the opposite member can
  exceed $X^{2/5}$. A semiprime has only one trial, and two such
  trials plus a third prime would exceed $X$. Hence exactly two
  orders are paid per successful split, at most six in all.
* **B opposite F.** For the direction toward B the four ranks sum
  to at most six. If one is three then no other can be at least
  two. Otherwise the two trials would have product greater than
  $de(X/t)^2\ge X^{2/3}$, impossible with two more factors above
  $X^{1/5}$. When all ranks are at most two, a sum of at least
  seven forces ranks at least $2,2,1,1$. Their product would
  exceed $(cd)^2(X/t)^4\ge X$. Thus this direction costs at most
  12 orders. The reverse costs at most six, entirely covered
  together by the loss of 18.

These cases exhaust the possibilities. The Lean lemmas `exclusion`,
`reflected` and `both_orders` prove the reflection inequality with both
composite-divisor costs retained. The classification and numerical
bounds in this section are mathematical arguments outside Lean.

## 4. Absolute estimates at growing cutoffs

Use $\mathcal N=\mathfrak S X/\log^2 X$ with
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ over primes.
Write $J_B$ and $J_F$ for the unsieved masses of B and F respectively.
[The split calculation](HIT_SPLITS.md#6-the-signed-constant)
gives $J=J_B+3J_F$ and $J_F=F_0$. Explicitly,

$$
\begin{aligned}
J_B&=\int_{1/3}^{2/5}\frac{\log(z/(1-2z))}{z(1-z)}\,dz+
     \int_{2/5}^{1/2}\frac{\log(4-5z)}{z(1-z)}\,dz,\\
J_F&=\frac13\int_{2/5}^{1/2}
     \frac{\log(4-5z)\log(5z-1)}{z(1-z)}\,dz .
\end{aligned}
$$

Apply [the earlier upper sieve, equation (3)](HIT_SPLITS.md#2-why-the-short-factor-matters)
separately for prime and composite largest parts. In the composite
case divide the count by three. Including both signs gives
$\limsup B/\mathcal N\le (20/3)J_B$ and
$\limsup F/\mathcal N\le (20/3)J_F$.

For $Q$, take the same band $0<\log(cd)/\log X-1/2\le0.00196$
as in [the proof of (10)](HIT_SPLITS.md#the-two-orientations).
Outside the band count all candidate splits. Inside it, every
successful prime is a divisor counted by the earlier interval bound
because $a>X/(cd)\ge X^{0.49804}$. The hit bound with multiplicities
therefore covers $Q$ there. Using $b,h$ for the earlier band mass
and hit integral avoids conflict with $B,U$ here. Put
$\sigma=(10/3)b-h$. Then

$$
\limsup Q/\mathcal N\le (20/3)(J_B+3J_F)-2\sigma .
$$

Combining only upper bounds with nonnegative coefficients now gives

$$
\begin{aligned}
\limsup U/\mathcal N &\le 60(J_B+J_F)<20.030,\\
\limsup (U-E)/\mathcal N
   &\le 40(J_B+J_F)-4\sigma<13.323.
\end{aligned}
$$

The [rational check](checks/test_ordered_trials.py) gives
$J_B+J_F<0.333824$ and $\sigma>0.00755$. It uses 8,000 cells
per integral, the larger numerator factors and the smaller denominator
in each cell, and the previous outward logarithm and band bounds.

These estimates concern $U$ and $U-E$. The short majorant $H$
can exceed both. The asymptotic argument uses the distribution and
sieve inputs of the earlier notes, outside the formal proof. It yields
$3N\ge C_{\rm loc}-(13.323+o(1))\mathcal N$. There is no matching
lower estimate for $C_{\rm loc}$ here.

## 5. What costs the most in the short test?

Each row uses the same $X=x+2$ and $u$ for the whole and lower-half
samples. In the lower half only the starts change, to
$n\le\lfloor x/2\rfloor$. The last column is the nonnegative integer
lower bound from the short counts. $U$ is recorded for comparison.
To compute $C_{\rm loc}$ directly, subtract twice the number of short
mixed triples from the sum of the terms of $K$ through
$2(Aj+A'i)$.

| $x$ | Starts | $U$ | $C_{\rm loc}$ | $H$ | $C_{\rm loc}-H$ | Lower bound |
|---:|:---|---:|---:|---:|---:|---:|
| $10^6$ | All | 11,886 | 31,590 | 22,542 | 9,048 | 3,016 |
| $10^7$ | All | 103,002 | 238,934 | 190,532 | 48,402 | 16,134 |
| $10^8$ | All | 988,460 | 1,861,193 | 1,800,737 | 60,456 | 20,152 |
| $10^8$ | Lower half | 311,572 | 852,018 | 501,337 | 350,681 | 116,894 |
| $10^9$ | All | 8,262,780 | 14,925,789 | 15,125,912 | −200,123 | 0 |
| $10^9$ | Lower half | 2,759,436 | 6,817,479 | 4,551,680 | 2,265,799 | 755,267 |

At $10^9$ in the full sample, 5,834,577 of the 6,863,132 excess units
$H-U$ come from marks on **semiprimes**. They have only one trial
and hence no long pair. A mark requires
$\sqrt{X/a}< f < at/X$. Decreasing $t$ at fixed $X$ narrows this
interval, which motivates the separate lower-half calculation.
The upper bound only needs **two** marks when all three comparisons
hold. A useful next estimate would distinguish isolated marks from
pairs of marks without testing $af_1f_2>X$ directly. Simply removing
all semiprime marks by asking if $t/f$ is prime would add another
primality condition to the short sum.

[The companion-count estimate](COMPANION_COUNTS.md) subsequently
separates the two short counts on cofactor intervals. At $10^9$ and
width 21 it removes at least 91% of the semiprime mark weight and
gives a positive full-window score.

### Reproducing the checks

From the Lean directory run `lake build` for the project audit.
From `checks` run `python3 -B test_ordered_trials.py`. It checks the
rational constants, reads the [finite data](checks/ordered_trials.csv)
and independently enumerates the first three endpoints.

To regenerate the data, the [C++ scan](checks/ordered_trials.cpp)
uses about 1 GB at the largest endpoint. It compares the ordered
complements with the direct count, checks the short majorant for
each $a$ and tests both inequalities of Section 3 on every eligible
start. The final column counts units of mark weight on semiprimes.
An optional single endpoint argument restricts the scan.

```sh
g++ -std=c++17 -O3 ordered_trials.cpp -o ordered_trials
./ordered_trials > ordered_trials.csv
python3 -B test_ordered_trials.py
```
