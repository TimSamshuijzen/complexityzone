# A local large sieve for prime-pair averages

Put $N=2x$, $M=N+1$, $L=(\log N)^2$, and write $e(t)=\exp(2\pi i t)$.
For $P_x(h)=\#\{p\le x:p,\ p+h\text{ prime}\}$ the conclusion is

$$
 \frac1H\sum_{1\le h\le H}
 \left(\frac{P_x(h)\log^2 x}{x}-\mathfrak S(\{0,h\})\right)^2
 \longrightarrow 0
 \qquad \left(\sqrt N\log^{26}N\le H\le x\right).
$$

The [Lean statement](PowerRange/RootTransfer.lean) allows $H$ to depend
on $x$. It also gives the uniform bound $C(\log\log x/\log x)^2$ for the
mean square of the relative error over the positive even gaps.
The [assembly](PowerRange.lean) obtains the needed progression estimate
from the [external Dirichlet GRH proof](SOURCES.md#dirichlet-l-functions).
The transfer theorem takes only `RootBound` as its hypothesis.

## 1. The two logarithmic losses

Write $w(n)=1_{\mathbb P}(n)\log n$ and let $F_L$ be the
[periodic model](../chen/MEAN_SQUARE.md) of radius $\lfloor L^{16}\rfloor$.
Use $\widehat f(\alpha)=\sum_{n\le N} f(n)e(\alpha n)$ with $n\ge1$.
For every starting index $j$ the desired test is

$$
 \sum_{0\le i<J}|\widehat{w-F_L}(\alpha_i)|^2
 \le \frac{N^2}{4L^4},
 \qquad \alpha_i=\frac{j+i}{M},\quad
 J=\left\lfloor\frac{M}{16H}\right\rfloor+1.
$$

The [earlier proof](../chen/POWER_WINDOWS.md) separated rationals
of denominator up to $P$ across the full band. It used $3P^3<N$
and $L^{16}J\le P$. Even sharper progression estimates would still
leave this cubic restriction in place.

The first local large sieve removed the cubic restriction. It still
used the full model radius $L^{16}$ for Dirichlet approximation, charged
the same number of residue classes at every rational, and set the
second Vaughan cutoff at $\sqrt N$. Its sufficient gap length was
$\sqrt N\log^{80}N$.

Write $G=1+\log N$. We now use

$$
 Q=G^{17},\qquad P=\sqrt N/G^9,\qquad
 Y_q=\lfloor q\sqrt N G^8\rfloor,\qquad 8JG^{26}\le\sqrt N.
$$

These choices give $QJ\le P$ and $32(P/q)Y_q\le N$ eventually.
The small-denominator test asks whether some $i<J$ and reduced $a/q$
with $q\le Q$ satisfy

$$
 q|\alpha_i-a/q|\le P/N.
$$

The factor $q$ is available directly from Dirichlet approximation.
Keeping it makes the admissible sliding length grow with the number
of residue classes. The model still uses its full radius
$\lfloor L^{16}\rfloor$, which exceeds $Q$ eventually.

## 2. A nearby small denominator

For $q\le L^{16}$ and $t\le N$ write

$$
 \Delta(t;q,a)=\sum_{\substack{p\le t\\p\equiv a\bmod q}}\log p
 - \frac{t\,1_{(a,q)=1}}{\varphi(q)}.
$$

[BandScale](PowerRange/BandScale.lean) proves uniformly for all classes,
eventually in $N$,

$$
 |\Delta(t;q,a)|\le \sqrt N(\log N)^3.
$$

For reduced classes and $t>\sqrt N$ this follows from the existing
$C\sqrt N\log^2 N$ estimate once $\log N\ge C$. For $t\le\sqrt N$
we use the trivial bound. In a non-reduced class every contributing
prime divides $q$, so all such primes are at most $\sqrt N$.

Suppose the test succeeds at $r=a/q$. Since $qJ\le P$, every point
of the band lies within $2P/(qN)$ of $r$. For $Y=Y_q$ we get
$16|\alpha_i-r|Y\le1$ throughout the band. The
[sliding block](../chen/MeanSquare/ShortProgressions.lean) of $w-F_L$
twisted by $r$ differs from a sum of $q$ twisted endpoint differences
by at most $8L^{48}$. Each difference is bounded by $2\sqrt N G^3$.
Consequently every block, including one meeting a boundary, satisfies

$$
 |B_t|\le 4q\sqrt N G^3\le \frac{Y}{16L^2}.
$$

The second inequality uses $64q\sqrt N G^3 L^2\le Y_q$, including
the floor. Applying [Gallagher's inequality](../chen/MeanSquare/WindowTransform.lean)
directly gives a band energy at most

$$
 \frac{(2M)^2}{(Y/2)^2}\left(\frac{Y}{16L^2}\right)^2
 \le \frac{N^2}{4L^4}.
$$

This saves two powers of $L$ compared with going through the old
uniform sliding-mean test. It needs no assumption about cancellation
between endpoints.

## 3. Away from the small denominators

The key change is to sum over the band *inside* the bilinear estimate.
Take a dyadic block $S\subseteq(R/2,R]$ with
$Q\le R\le G^9\sqrt N$, and put $K=N/R$. For $m\in S$, $i<J$ set

$$
 \beta_{m,i}=m\alpha_i,\qquad
 v_{m,i}(k)=1_{V_0<k\le N/m}\,e(k\beta_{m,i}).
$$

Here $V_0$ is zero for Type I and $V$ for Type II.
All rows have support in $k\le\min(N,\lfloor2K\rfloor)$. The overlap
of two supports is still an interval. A geometric sum therefore bounds
the absolute inner product by $D_{2K}(\beta_{m,i}-\beta_{n,l})$, where

$$
 D_A(z)=\min(A,1/(2\|z\|_{\mathbb R/\mathbb Z})),\qquad D_A(0)=A.
$$

### Sum over frequencies first

[BandRows](PowerRange/BandRows.lean) fixes $(m,i)$ and $n$, then sums
over $l$. With $T=K/(8J)$ the result is

$$
 \sum_{l<J} D_{2K}(\beta_{m,i}-\beta_{n,l})
 \le \frac{32KG}{T}\,D_T(\alpha_i(m-n)).
$$

Indeed the step $n/M$ lies between $1/(4K)$ and $1/K$, and the segment
has length at most $1/2$. Choose the index $c$ closest on the circle
to $\beta_{m,i}$. The triangle inequality gives
$|l-c|\le8K\|\beta_{m,i}-\beta_{n,l}\|$. Summing the resulting harmonic
bound costs at most $20KG$. To retain decay away from the segment,
multiply each term by $\|\alpha_i(m-n)\|$. The triangle inequality
bounds the new sum by $J+(J/K)20KG$. These two estimates give the
displayed truncated kernel bound, including exact coincidences.

### Sum over multipliers

For this fixed $i$, Dirichlet approximation at scale $QJ$ gives
a reduced $a/q$ with

$$
 |\alpha_i-a/q|\le q^{-2},\qquad Q<q\le N/(QJ)=8RT/Q.
$$

The lower bound follows because an approximation with $q\le Q$
would satisfy $q|\alpha_i-a/q|\le QJ/N\le P/N$. We have $R\ge Q$
by construction and $T=N/(8RJ)\ge Q$ by $R\le G^9\sqrt N$ and
$8JG^{26}\le\sqrt N$. Applying the existing
[Vaughan spacing lemma](../chen/MeanSquare/Vaughan/ExponentialSums.lean)
to positive and negative differences, retaining the diagonal, gives

$$
 \sum_{n\in S}D_T(\alpha_i(m-n))
 \le T+8(\lfloor R/q\rfloor+1)(T+q(1+\log q))
 \le \frac{100RTG}{Q}.
$$

Combining the two sums bounds every absolute row sum by
$3200N/G^{15}$. This calculation replaces the cube restriction.

## 4. From the rows to the primes

[BandDual](PowerRange/BandDual.lean) proves the finite Schur estimate
and its dual. In particular,

$$
 \sum_{m\in S,\,i<J}\left|\sum_k b_k v_{m,i}(k)\right|^2
 \le \frac{3200N}{G^{15}}\sum_k |b_k|^2 .
$$

Use separate second moments for the two coefficient sequences.
Suppose $\sum_{m\in S}|a_m|^2\le RA$ and
$\sum_{k\le D}|b_k|^2\le DB$ for $D\le N$. Cauchy–Schwarz in $m$
and the row bound cost $3200R A N D B/G^{15}$ per block with
$D\le2K$. We use $AB\le8G^4$ in all three sums.

| Sum | $A$ | $B$ |
| --- | --- | --- |
| Linear Type I | $G^2$ | $G^2$ |
| Logarithmic Type I | $G^2$ | $G^2$ |
| Type II | $8G$ | $G^3$ |

In Type II the outer coefficient is $\Lambda(m)$. The
[Chebyshev second moment](../chen/MeanSquare/Vaughan/DivisorMoments.lean)
saves one logarithm here, since
$\sum_{m\le R}\Lambda(m)^2\le(\log 4+4)R\log R$.
In Type I the inner coefficient is either $1$ or $\log k$, so its
second moment already saves this logarithm.
This is what allows $Q=G^{17}$ while keeping the final energy budget.

One block costs at most $51200 N^2/G^{11}$. Summing at most $2G$ blocks
by Cauchy–Schwarz costs at most $204800 N^2/G^9$ in total.

[BandVaughan](PowerRange/BandVaughan.lean) uses Vaughan's identity
with $U=\lfloor Q\rfloor$, $V=\lfloor\sqrt N/G^9\rfloor$.

| Sum | Upper bound on the multiplier | Inner coefficient |
| --- | --- | --- |
| Linear Type I | $UV$ | $1$ |
| Logarithmic Type I | $V$ | $\log k$ |
| Type II | $\lfloor N/(V+1)\rfloor$ | Vaughan's truncated Möbius divisor sum for $k>V$ |

The cutoffs keep the largest multipliers close. We have
$UV\le G^8\sqrt N$ and $N/(V+1)\le G^9\sqrt N$. This is where the proof gains room for
crowded frequencies, since every block has $K\ge\sqrt N/G^9$. In Type I
the smaller multipliers satisfy $\|m\alpha_i\|>P/N$ by rounding
$m\alpha_i$ to the nearest integer. Geometric sums and partial
summation suffice there. Including the initial segment gives

$$
 \sum_{i<J}|\widehat\Lambda(\alpha_i)|^2 \le 10^7N^2/G^9.
$$

## 5. The remaining model terms

Separating the model radius from $Q$ introduces a new issue. A product
$D_s=\prod_{p\in s}p$ between $Q$ and $L^{16}$ can still be resonant
on a band that failed the small-denominator test.
[BandIsolation](PowerRange/BandIsolation.lean) proves that at most
one squarefree product in the entire model can have

$$
 |\widehat{\mathrm{term}_s}(\alpha_i)|>\sqrt N G^{70}
$$

anywhere in the band. Indeed, a transform this large forces
$\|D_s\alpha_i\|\le P/N$ by periodicity. This implies $D_s>Q$,
since the reduced denominator after rounding is at most $D_s$.
If two products $D_s,D_t$ both gave large transforms, every frequency
of the band would be within $2P/N$ of a rational with denominator
$D_t$. Unless $s\subseteq t$, the
[periodic cancellation lemma](../chen/MeanSquare/Resonance.lean)
bounds each prefix of the $s$ term at that rational by $4D_sD_t$.
Partial summation then bounds its transform by
$4G^{64}+64PG^{64}\le\sqrt N G^{70}$, a contradiction. Swapping the
two products gives $t\subseteq s$ as well.

For the exceptional term, $D_s>G^{17}\ge(4G)^{16}$ eventually.
Its [total energy](../chen/MeanSquare/TermEnergy.lean) and Parseval
bound its contribution to the band by $8N^2/(4G)^8$. All the other
model terms combined contribute at most $\sqrt N G^{102}$ in norm
per frequency. Together with the prime-power error this costs at most
$16N^2/G^9$ in squared norm over the band. Combining these estimates
with Section 4 gives the test in Section 1.

## 6. The gap length and the next obstruction

[BandScale](PowerRange/BandScale.lean) checks that the integer width
satisfies $8JG^{26}\le\sqrt N$ for $H\ge\sqrt N\log^{26}N$ eventually.
The spare factor in $16H(J-1)\le N+1$ pays for rounding and the shift
from $\log N$ to $G$. The [adaptive transfer](../chen/MeanSquare/Adaptive.lean)
then yields the two prime-pair statements. The proof gives no numerical
starting value for $x$.

Two constraints meet at exponent 26. The product-frequency estimate
needs $T\ge Q$, costing $9+17$ powers of $G$. The progression argument
needs $QJ\le P$, also costing $17+9$. Reducing just one of these losses
would leave the other constraint in place. A natural next target is
the shared cutoff $Q$. For example, the block estimate currently uses
the unrestricted divisor second moment even close to the Type II
cutoff, where the complementary divisors are short. A saving there
would be useful if it also survives the sum over blocks.

The theorem concerns a mean square. A fixed exceptional gap, including
two, can persist throughout these averages.
