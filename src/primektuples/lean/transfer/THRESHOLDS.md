# Exceptional primes at fixed thresholds

For a fixed admissible pattern $H$ of $k\ge1$ offsets put $X=x+1$ and
$r_v=\rho_H(v)$. As in [the earlier lower bounds](LOWER.md), $R(v)$ counts
$0\le n\le x$ for which no $n+h$ has a prime divisor through $v$. Define
$D_p=R(p-1)-R(p)$ and write $\pi_H(x)$ for the actual prime-tuple count.
Let $\nu_p$ be the number of forbidden residues. Above the width of the
fixed pattern, $\nu_p=k$. Use the reciprocal sum

$$
 E_x(j;u,y)=\sum_{\substack{u<p\le y\\pD_p>j\nu_p R(p)}}\frac1p
$$

over primes. The comparison uses the count **after** the deletion and
continues to work if the last survivor is removed.

## A criterion with only fixed powers and fixed integer thresholds

For pairs take $a=10/49$. In any positive dimension one may instead take
$a=1/(2(6k+1))$. For each integer $j\ge3$ define

$$
 b_j=\frac12\exp\left(-\frac1{4kj\log(j-1)}\right),\qquad
 I_x(j)= E_x(j;\lfloor x^a\rfloor,\lfloor x^{b_j}\rfloor).
$$

[InteriorTest.lean](TupleTransfer/InteriorTest.lean) proves both directions
of the following statement for every admissible pattern.

$$
\boxed{\displaystyle
 \liminf_{x\to\infty}\frac{\pi_H(x)(\log x)^k}{x}>0
 \quad\Longleftrightarrow\quad
 \forall j\text{ sufficiently large},\ \forall x\text{ sufficiently large depending on }j,
 \quad kj I_x(j)\le 1-\frac1{\log(j-1)} .}
$$

The quantifiers allow a different lower threshold for $x$ for every
fixed $j$. Neither endpoint uses an exponent varying with $x$.
This tests a positive lower bound of the predicted order. The exact
Hardy–Littlewood constant is a further question.

**The right side remains unproved** for twins and for general $k\ge2$.
The theorem gives a concrete obstruction. If the normalized count has
lower limit zero, then for arbitrarily large **fixed** $j$ the displayed
bound must fail for arbitrarily large $x$. Merely knowing that exceptional
primes have reciprocal sum tending to zero as $j$ grows would not give the
rate in the test.

## Unconditional estimates

For the rest of the note set
$y=\lfloor\sqrt{x}\exp(-\sqrt{\log x})\rfloor$, $u=\lfloor x^\alpha\rfloor$
and $M=Xr_u$. Use the following combinations, with the starting fraction
$d$ and class bound $K$ from [LOWER.md](LOWER.md).

| Application | $\alpha$ | $d$ | $K$ |
| --- | --- | --- | --- |
| Pairs | $1/5$ | $3/25$ | $45$ |
| Pairs, later start | $10/49$ | $9/1000$ | $45$ |
| Any $k\ge1$ | $1/(2(6k+1))$ | $1/2$ | $1+4(2(6k+1))^k$ |

For all sufficiently large $x$ the proof has $R(u)\ge dM$ and, for
$u<p\le y$, $D_p\le C k/p$ where $C=KM$. Write $m=k/(u+1)$.
[Segment](TupleTransfer/Segment.lean) and
[StartingDepth](TupleTransfer/StartingDepth.lean) verify these inputs.

### What can actually be lost at exceptional primes

For **every** $A>0$, summing only over primes in the definition of
$E_x(A;u,y)$, [TailWeight.lean](TupleTransfer/TailWeight.lean) gives

$$
 \sum_{\rm exc}D_p \le C(1/A+m),\qquad
 k\sum_{\rm exc}\frac{R(p)}p\le \frac{C(1+Am)}{A^2}.
$$

Indeed $R(p)<C/A$ at any such prime. The pre-deletion count there is
at most $C(1/A+m)$. Clipping the count from above at that height and
telescoping proves the first inequality. The second follows by summing
the defining strict inequality. Thus the reciprocal sum **weighted by
the actual survivors** has quadratic decay when $Am$ stays bounded.
Dividing by an assumed lower bound on $R(p)$ would beg the question.

The [weighted transfer](WEIGHTED.md) derives a lower bound before
removing the weights. It also shows how much decay would suffice
and constructs real-valued examples explaining the gap.

### Two portions of the prime range

For every admissible pair at all sufficiently large $x$, there are no
exceptional primes at any $A\ge5300$ between $x^{1/5}$ and $x^{10/49}$.
The starting lower bound at the second cutoff covers the class bound at
the first since $5300(9/1000)(49/50)^2>45$.
See [`pair_initial_empty`](TupleTransfer/Interior.lean).

At the opposite end, for every sufficiently large fixed $j$, the **entire**
interval $x^{b_j}<p\le y$ costs at most $1/(2\log(j-1))$ in $kjE$,
even if every prime there is exceptional. In fact

$$
 k\sum_{x^{b_j}<p\le y}\frac1p
 \le \log r_{\lfloor x^{b_j}\rfloor}-\log r_y
 \longrightarrow k\log(1/(2b_j))=\frac1{4j\log(j-1)} .
$$

This follows from the [Mertens limit](TupleTransfer/Cutoffs.lean) and is
used by [`Start.interior_bounds`](TupleTransfer/InteriorTest.lean).
It leaves half of the proposed saving for the argument below.

## Counting thresholds at one prime

For an integer $T>0$ put $B=C/T$ and $V(p)=\max(R(p),B)$. Let
$E_x^B(j)$ denote the same sum on $(u,y]$ with the test

$$
 V(p-1)>(1+jk/p)V(p).
$$

Each counted prime is exceptional for the original test. Once the
pre-deletion count falls below $B$, subsequent primes cost nothing.
Put $t_p=V(p-1)/V(p)-1$. We have $0\le t_p\le Tk/p$. Counting the
integer levels $j=0,\ldots,T-1$ with $jk/p<t_p$ recovers $t_p$ rounded
up in units of $k/p$, with zero contributing exactly zero. Define
$P_T=k\sum_{j<T} E_x^B(j)$ and $D=\log(V(u)/V(y))$. Then

$$
 D\le P_T\le(1+Tm)D+\log(r_u/r_y).
$$

The proof uses $\log(1+t)\le t\le (1+t)\log(1+t)$ and telescoping.
See [Clipped](TupleTransfer/Clipped.lean) and
[Profile](TupleTransfer/Profile.lean). In particular

$$
 P_T<\log(Td/K)\quad\Longrightarrow\quad R(y)>KM/T.
$$

This follows since $R(y)\le B$ would imply
$D\ge \log(dM/B)=\log(Td/K)$.

### The highest three fifths need no hypothesis

For $0<A\le T$, [HighLevels.lean](TupleTransfer/HighLevels.lean) proves

$$
 A k E_x^B(A)\le (1+Am)\log\big(T(1/A+m)\big).
$$

At every charged step $V(p-1)\le C(1/A+m)$. The logarithmic loss,
clipped also at that upper endpoint, pays at least $(Ak/p)/(1+Am)$
for the step. In particular $jk E_x^B(j)\le19/20$ throughout
$2T/5\le j\le T$ once $Tm\le1/100$.
The clipping is essential to this conclusion.

### A finite test for infinitude

Fix $N\ge2$ and $19/20\le c<1$. Define

$$
 D_0(\alpha)=S_H(e^{-\gamma}/\alpha)^k,\qquad
 L_N=N\big(1+\log(D_0(\alpha)/D_0(1/2))\big)+\log(K/d).
$$

At the fifth-root start for pairs or the general start for all $k$,
it suffices that for arbitrarily large $x$ one can find an integer $T$
satisfying

$$
 N\le T\le\sqrt{\log x},\quad L_N<(1-c)\log T,\qquad
 jkE_x^B(j)\le c\quad\text{for every } N\le j<2T/5.
$$

The first $N$ levels each cost at most $\log(r_u/r_y)$ in $P_T$.
The rest cost at most $c\log T$ together by summing $c/j$. This
forces $R(y)>KM/T$. For these two starting choices
$D_0(\alpha)>2kD_0(1/2)$, enough for the
[earlier near-root comparison](TupleTransfer/LastPrimes.lean).
The required $T$ can be very large. If one admissible **fixed** $T$
works infinitely often, the normalized tuple count even has positive
upper limit. See [MiddleLevels](TupleTransfer/MiddleLevels.lean),
[ProfileTest](TupleTransfer/ProfileTest.lean),
[ProfileDensity](TupleTransfer/ProfileDensity.lean) and
[ThresholdLaw](TupleTransfer/ThresholdLaw.lean).

## Why a vanishing saving suffices

For fixed $N,T$ the bound
$k\sum_{N\le j<T} E_x(j;u,y)+L_N<\log T$ also clears the floor.
If this happens for all large $x$ at one fixed $T$, the normalized
tuple count has positive lower limit. It is enough to have

$$
 kE_x(j;u,y)\le q(j+1)-q(j),\qquad
 \log T-q(T)\to\infty
$$

for all large $j$, each at sufficiently large $x$ depending on $j$.
Choose $T$ first, then take the maximum of the finitely many $x$
thresholds. See [CriticalSum.lean](TupleTransfer/CriticalSum.lean).

For $q(j)=\log(j-1)-c\log\log(j-1)$ with any fixed $c>0$, its
increment is eventually at least $(1-c/\log(j-1))/j$.
[CriticalThreshold.lean](TupleTransfer/CriticalThreshold.lean)
therefore allows this saving, including $c=1/2$ after discarding the
upper prime band. Conversely, if $\pi_H(x)(\log x)^k/x$ is bounded
below by a positive constant, then the [near-root error](TupleTransfer/RoughTransfer.lean)
gives $R(y)\gg M$. Since $R(p)\ge R(y)$ and $D_p\le C k/p$, **all**
sufficiently high thresholds are empty for all sufficiently large $x$.
This proves the reverse implication as well.

## Finite check for twins

For $H=\{0,2\}$ I checked every integer $10^4\le x<10^{10}$ and every
prime $x^{1/5}<p\le\sqrt{x}$. The largest observed value of
$p D_p/(2R(p))$ was $38684/23270\approx1.662397937$ at $x=1221089$,
$p=509$, with $D_p=76$ and $R(p)=11635$. No threshold $j\ge2$ was
crossed in this finite range.

| Range of $x$ | Maximum, rounded | $x$ at peak | $p$ |
| --- | ---: | ---: | ---: |
| $[10^4,10^5)$ | 1.661184 | 26,561 | 101 |
| $[10^5,10^6)$ | 1.640903 | 305,531 | 277 |
| $[10^6,10^7)$ | 1.662398 | 1,221,089 | 509 |
| $[10^7,10^8)$ | 1.599949 | 17,420,339 | 1,567 |
| $[10^8,10^9)$ | 1.546794 | 446,434,949 | 6,563 |
| $[10^9,10^{10})$ | 1.549247 | 1,163,512,967 | 13,171 |

The [counter](../checks/exceptional_twins.cpp) starts with the survivors
through 3, precisely $n=6m-1$, $m\ge1$. It records the smallest prime
factor of $(6m-1)(6m+1)$ up to the largest trial prime. It includes
divisors equal to a member itself. A prefix sum of deletion counts
gives the survivor count at each prime. The maximum for a given prime
can rise only at a new deletion, at entry into the range at $x=p^2$,
or at the start of the reporting interval. The fifth-root constraint
can only remove that prime as $x$ increases. Comparing fractions by
integer cross products avoids rounding in the search.

The [CSV](../checks/exceptional_twins.csv) also gives the maxima when
all primes $5\le p\le\sqrt{x}$ are included.
[Independent checks](../checks/test_exceptional_twins.py) use direct
trial division at every $x$ in the first decade and a separate sieve
of ordinary start intervals at each fifth-root peak. To reproduce the
experiment from the parent Lean directory, use GCC with 128-bit integer
support and Python 3.

```sh
g++ -std=c++17 -O3 checks/exceptional_twins.cpp -o /tmp/exceptional_twins
/tmp/exceptional_twins 10 | diff -u checks/exceptional_twins.csv -
python3 checks/test_exceptional_twins.py --witnesses
```

These are computational checks outside Lean. They cannot establish
the asymptotic threshold estimate or any statement about infinitely
many prime pairs.
