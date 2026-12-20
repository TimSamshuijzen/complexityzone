# A local large sieve for prime-pair averages

Put $N=2x$, $M=N+1$, $L=(\log N)^2$, and write $e(t)=\exp(2\pi i t)$.
Let $P_x(h)=\#\{p\le x:p,\ p+h\text{ prime}\}$. There is a fixed $c\ge16$ such that

$$
 \frac1H\sum_{1\le h\le H}
 \left(\frac{P_x(h)\log^2 x}{x}-\mathfrak S(\{0,h\})\right)^2
 \longrightarrow 0
 \qquad \left(\sqrt N(c\log N)^{19}\le H\le x\right).
$$

The [Lean statement](PowerRange/RootTransfer.lean) allows $H$ to depend
on $x$. It also gives the uniform bound $C(\log\log x/\log x)^2$ for the
mean square of the relative error over the positive even gaps.
The [assembly](PowerRange.lean) obtains the needed progression estimate
from the [external Dirichlet GRH proof](SOURCES.md#dirichlet-l-functions).
The transfer theorem takes only `RootBound` as its hypothesis.

## 1. The frequency test and its parameters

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

The next version reduced the exponent to 26. It used the cutoff
$(1+\log N)^{17}$ for the rational approximation and the short
Type I terms. The complementary-divisor and spacing estimates in
Sections 3 and 4 lowered that shared exponent to 13 and the gap
exponent to 20. The new estimate in Section 6 keeps the denominator
cutoff and transfers a signed group of dyadic blocks to a different
range of multipliers. This lowers the gap exponent to 19.

Put $G=c\log N$. The parameters are

$$
 Q=G^{13},\qquad P=\sqrt N/G^6,\qquad
 Y_q=\lfloor q\sqrt N G^6/32\rfloor,\qquad 8JG^{19}\le\sqrt N.
$$

These choices give $QJ\le P$ and $32(P/q)Y_q\le N$.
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
 |\Delta(t;q,a)|\le \sqrt N G^2.
$$

For reduced classes and $t>\sqrt N$ this follows from the existing
$C\sqrt N\log^2 N$ estimate with $c=\max(16,C)$. Keeping this
constant saves the logarithm previously used to absorb $C$.
For $t\le\sqrt N$
we use the trivial bound. In a non-reduced class every contributing
prime divides $q$, so all such primes are at most $\sqrt N$.

Suppose the test succeeds at $r=a/q$. Since $qJ\le P$, every point
of the band lies within $2P/(qN)$ of $r$. For $Y=Y_q$ we get
$16|\alpha_i-r|Y\le1$ throughout the band. The
[sliding block](../chen/MeanSquare/ShortProgressions.lean) of $w-F_L$
twisted by $r$ differs from a sum of $q$ twisted endpoint differences
by at most $8L^{48}$. Each difference is bounded by $2\sqrt N G^2$.
Consequently every block, including one meeting a boundary, satisfies

$$
 |B_t|\le 4q\sqrt N G^2\le \frac{Y}{16L^2}.
$$

The second inequality uses $64q\sqrt N G^2 L^2\le Y_q$, including
the floor. Indeed $G^2\ge256L$ and the unrounded length is at least
twice the required bound eventually. Applying [Gallagher's inequality](../chen/MeanSquare/WindowTransform.lean)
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
$Q\le R\le G^6\sqrt N$, and put $K=N/R$. For $m\in S$, $i<J$ set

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
over $l$. With $T=K/(8J)$ and $z_n=\alpha_i(m-n)$ the result is

$$
 \sum_{l<J} D_{2K}(\beta_{m,i}-\beta_{n,l})
 \le 20KG\,1_{\|z_n\|\le 1/T}+4J D_T(z_n).
$$

The step $n/M$ lies between $1/(4K)$ and $1/K$, and the segment
has length at most $1/2$. Choose the index $c$ closest on the circle
to $\beta_{m,i}$. The triangle inequality gives
$|l-c|\le8K\|\beta_{m,i}-\beta_{n,l}\|$. Summing the resulting harmonic
bound costs at most $20KG$. We charge that cost only
to $n$ with $\|z_n\|\le1/T$. Otherwise moving along the progression
changes the point by at most $J/K=1/(8T)$, so each distance stays
above $\|z_n\|/2$. This gives the second term with no harmonic sum
over $l$.

### Sum over multipliers

For this fixed $i$, Dirichlet approximation at scale $QJ$ gives
a reduced $a/q$ with

$$
 |\alpha_i-a/q|\le q^{-2},\qquad Q<q\le N/(QJ)=8RT/Q.
$$

The lower bound follows because an approximation with $q\le Q$
would satisfy $q|\alpha_i-a/q|\le QJ/N\le P/N$. We have $R\ge Q$
by construction and $T=N/(8RJ)\ge Q$ by $R\le G^6\sqrt N$ and
$8JG^{19}\le\sqrt N$. Applying the existing
[Vaughan spacing lemma](../chen/MeanSquare/Vaughan/ExponentialSums.lean)
to positive and negative differences, retaining the diagonal, gives

$$
 \sum_{n\in S}D_T(\alpha_i(m-n))
 \le T+8(\lfloor R/q\rfloor+1)(T+q(1+\log q))
 \le \frac{100RTG}{Q}.
$$

For the indicator term, [Crowding](PowerRange/Crowding.lean) counts
nearby multipliers directly. In the block $b=\lfloor n/q\rfloor$
put $n_0=qb$ and assign $n$ the integer

$$
 q\,\mathrm{round}(z_n)+an-
 \mathrm{round}\big(q\alpha_i m+(a-q\alpha_i)n_0\big).
$$

This differs from zero by at most $q/T+2$. Rounding $z_n$ costs
at most $q/T$ after scaling. The drift over the block is at most
$|a-q\alpha_i||n-n_0|\le1$, and the final rounding costs at most
$1/2$. Within this block the label determines $an\bmod q$, hence
$n\bmod q$, hence $n$. Therefore

$$
 \#\{n\in S:\|z_n\|\le1/T\}
 \le(\lfloor R/q\rfloor+1)(5+2q/T)\le32R/Q.
$$

The two terms in the row bound now cost at most
$20KG\cdot32R/Q+4J\cdot100RTG/Q\le3200N/G^{12}$.
The two harmonic sums enter additively. This saves one power of $G$
in the shared cutoff.

## 4. A single logarithm in the Type II moment

[Complement](PowerRange/Complement.lean) proves a bound independent
of both the other Vaughan cutoff and the Fourier parameters. For
all integers $V\ge1$ and $D\ge1$,

$$
 \beta_V(n)=\sum_{\substack{d\mid n\\d>V}}\mu(d), \qquad
 \sum_{n\le D}\beta_V(n)^2\le16D(1+\log D).
$$

Bounding each coefficient by the divisor count gave three powers of
$1+\log D$. The improvement comes from cancelling terms before
squaring. Here are the three steps in the Lean proof.

### Pair at the least prime

For $n>1$ let $p$ be its least prime factor. The full Möbius divisor sum
vanishes, so we can take the negative of the sum over $d\le V$.
Each $p$-free divisor $d$ pairs with $pd$ when $pd\le V$. Divisors
containing $p^2$ have zero weight. This gives the identity

$$
 \beta_V(n)=-\sum_{\substack{d\mid n,\ p\nmid d\\ V<pd,\ d\le V}}\mu(d).
$$

The complementary divisors $n/(pd)$ lie in $[n/(pV),n/V)$.
The identity also handles repeated prime factors of $n$.
The case $n=1$ contributes zero because $V\ge1$.

### Count two surviving divisors together

For an ordered pair $d,e$ in that sum put
$g=\gcd(d,e)$, $w=pg$, $u=d/g$, $v=e/g$. Then $wuv$ divides $n$,
so writing $n=wuvt$ gives complementary divisors $vt,ut$.
The triple $(w,u,v)$ determines $(d,e)$ for fixed $n$, since
$wu=pd$ and $wv=pe$.

We know $p$ from $w$ alone. It is the least prime factor of $w$.
Both $u$ and $v$ belong to

$$
 B_w=\{1\le u\le D: V<wu\le pV,\ (u,k)=1\text{ for }1\le k<p\}.
$$

Indeed every prime factor of $u$ or $v$ divides $n$.
For $w=1$ take $B_1$ empty. Dropping the Möbius signs after pairing,
and allowing every multiple of $wuv$, gives

$$
 \sum_{n\le D}\beta_V(n)^2
 \le \sum_{w\le D}\sum_{u,v\in B_w}
       \left\lfloor\frac{D}{wuv}\right\rfloor
 \le D\sum_{w\le D}\frac1w
             \left(\sum_{u\in B_w}\frac1u\right)^2 .
$$

### Bound the reciprocal sum uniformly in $p$

When $B_w$ is nonempty let $a=\min B_w$. Then $a\le u\le pa$.
The products $uk$ with $u\in B_w$ and $1\le k<p$ are all distinct.
For if $uk=vj$, then $(u,j)=(v,k)=1$ forces $u\mid v$ and $v\mid u$.
All the products lie in $[a,p^2a]$. Consequently

$$
 \left(\sum_{u\in B_w}\frac1u\right)\log p
 \le \sum_{u\in B_w}\sum_{k<p,\ k\ge1}\frac1{uk}
 \le \sum_{a\le i\le p^2a}\frac1i
 \le 1+2\log p\le4\log p.
$$

This proves the bound $4$ for the inner reciprocal sum. Only the sum
over $w$ costs a logarithm. The uniformity in $D$ lets us apply the
result even when the upper limit on the inner variable changes from
one dyadic block to the next.

## 5. From the rows to the primes

[BandDual](PowerRange/BandDual.lean) proves the finite Schur estimate
and its dual. In particular,

$$
 \sum_{m\in S,\,i<J}\left|\sum_k b_k v_{m,i}(k)\right|^2
 \le \frac{3200N}{G^{12}}\sum_k |b_k|^2 .
$$

Use separate second moments for the two coefficient sequences.
Suppose $\sum_{m\in S}|a_m|^2\le RA$ and
$\sum_{k\le D}|b_k|^2\le DB$ for $D\le N$. Cauchy–Schwarz in $m$
and the row bound cost $3200R A N D B/G^{12}$ per block with
$D\le2K$. We use $AB\le128G^2$ in all three sums.

| Sum | $A$ | $B$ |
| --- | --- | --- |
| Linear Type I | $G^2$ | $1$ |
| Logarithmic Type I | $1$ | $G^2$ |
| Type II | $8G$ | $16G$ |

In Type II the outer coefficient is $\Lambda(m)$. The
[Chebyshev second moment](../chen/MeanSquare/Vaughan/DivisorMoments.lean)
gives $\sum_{m\le R}\Lambda(m)^2\le(\log 4+4)R\log R$.
Section 4 controls the inner coefficient. In each Type I sum one
coefficient is bounded by one, and only the other costs a logarithm
in absolute value.

One block costs at most $819200 N^2/G^{10}$. Summing at most $2G$ blocks
by Cauchy–Schwarz costs at most $3276800 N^2/G^8$ in total.
For the short transition in Section 6 we use a version of this estimate
that keeps the lower multiplier threshold $Z$ and the coefficient
moments explicit. With $1\le Z\le Q$, $Z\le R\le G^6\sqrt N$, the
last row bound in Section 3 becomes $3200NG/Z$. The same proof works
since $q,T\ge Q\ge Z$ and $qZ\le8RT$. The resulting energy bound
for $Z<m\le D$ is

$$
 4(1+\log D)^2 AB\cdot6400N^2G/Z. \tag{1}
$$

The block count here depends on $D$, which can be much smaller than $N$.

## 6. Signed cancellation between dyadic blocks

The three integer cutoffs are

$$
 U=\lfloor G^{13}\rfloor,\quad W=\lfloor G^{12}\rfloor,\quad
 V=\lfloor\sqrt N/G^6\rfloor.
$$

Raising $V$ makes $N/(V+1)$ small enough for Section 3. It also
makes the upper limit $UV$ on the linear Type I multiplier as large
as $G^7\sqrt N$. The row estimate only reaches $G^6\sqrt N$.
[BandSwitch](PowerRange/BandSwitch.lean) treats the part of Type I
that changes when $U$ is lowered to $W$. This part involves
multipliers throughout the range, including the ones beyond the
reach of the row estimate.

### The exact identity

Write $a_b(m)=-\sum_{rd=m,\,r\le b,\,d\le V}\Lambda(r)\mu(d)$.
For any complex test function $f$ let

$$
 A_t(b;f)=\sum_{\substack{2^t\le m<2^{t+1}\\m\le N}}
 \left(1_{m\le b}\Lambda(m) f(m)
 + a_b(m)\sum_{k\le N/m} f(mk)\right),\qquad
 F_t(f)=A_t(U;f)-A_t(W;f).
$$

The initial segment is included. Subtracting Vaughan's identity at
the two cutoffs cancels its common logarithmic Type I term and gives

$$
 \sum_t F_t(f)
   =\sum_{W<r\le U}\Lambda(r)
     \sum_{V<k\le N/r}\beta_V(k)f(rk). \tag{2}
$$

To see where the different scales enter, fix $r$ in this interval.
For $k>1$ the term at $rk$ receives contributions at the multipliers
$rd$ for $d\mid k$, $d\le V$. The multiplier $r$ and each $rd$
with $d\ge2$ belong to different dyadic blocks. For $1<k\le V$
the full Möbius divisor sum vanishes. At $k=1$ the initial segment
cancels the divisor $d=1$.

### What cancels in the energy

Let $E(f)=\sum_t|F_t(f)|^2$ and let

$$
 X(f)=\sum_t\sum_{u\ne t}\Re\big(F_t(f)\overline{F_u(f)}\big).
$$

The sum uses ordered pairs. If $f$ vanishes for
$(W+1)(V+1)\le n\le N$, the right side of (2) is zero.
Thus $X(f)=-E(f)$ on this entire initial interval, with the original
frequency grid unchanged. For a strict example take $f=1_{\{2p\}}$
with $p\ge5$ prime, $1\le W<p\le U$, $p\le V$ and $2p\le N$.
The block containing $p$ contributes $-\log p$, so $X(f)\le-(\log p)^2$.
Lean checks this family in `Switch.strict_cancel`.

For the full phases $f_i(n)=e(\alpha_i n)$ there is no assumption
that $X(f_i)$ is negative. Away from the tested small denominators,
[the signed estimate](PowerRange/BandVaughan.lean) is

$$
 \sum_{i<J}\big(X(f_i)+E(f_i)\big)
 \le 409600N^2/G^9. \tag{3}
$$

Indeed (2) has outer multipliers only in $(W,U]$. In (1) take
$Z=G^{12}$, $D=U$, $A=(1+\log U)^2$ from the pointwise bound on
$\Lambda$, and $B=16G$ from Section 4. The resulting bound is
$409600(1+\log U)^4N^2/G^{10}$. Eventually
$(1+\log(G^{13}))^4\le G$, giving (3). Taking absolute values
before the signed sum in (2) would lose this restriction.

### Finishing Vaughan's identity

The remaining multipliers all meet the upper bound in Section 3.

| Sum | Upper bound on the multiplier | Inner coefficient |
| --- | --- | --- |
| Linear Type I at $W$ | $WV\le G^6\sqrt N$ | $1$ |
| Logarithmic Type I | $V$ | $\log k$ |
| Type II above $U$ | $\lfloor N/(V+1)\rfloor\le G^6\sqrt N$ | $\beta_V(k)$ for $k>V$ |
| Transferred terms | $U$ | $\beta_V(k)$ for $k>V$ |

For the first two sums, multipliers $m\le U$ satisfy
$\|m\alpha_i\|>P/N$ by rounding $m\alpha_i$ to the nearest integer.
Geometric sums and partial summation suffice there. Including the
initial segment at $W$ gives

$$
 \sum_{i<J}|\widehat\Lambda(\alpha_i)|^2\le10^8N^2/G^8.
$$

## 7. The remaining model terms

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

For the exceptional term the
[variance over a period](../chen/MeanSquare/TermEnergy.lean) is
$A_s=\prod_{p\in s}(p-1)^{-1}$. The previous bound on $D_sA_s^2$
loses too much once $Q$ is smaller than $G^{16}$. Instead
[BandIsolation](PowerRange/BandIsolation.lean) proves

$$
 D_s^5 A_s^8\le32.
$$

Indeed $p^5\le(p-1)^8$ for $p\ge3$, and the prime 2 costs at most
$32$. Since $D_s>G^{13}$ and $13\cdot5\ge8\cdot8$, this gives
$A_s\le2/G^8$. The incomplete period costs at most $2D_s$, with
$D_s\le G^{32}\le N/G^8$ eventually. Parseval bounds the contribution
to the band by $8N^2/G^8$. All the other model terms combined contribute
at most $\sqrt N G^{102}$ in norm per frequency. Together with the
prime-power error this costs at most $16N^2/G^8$ in squared norm over
the band. Combining the three estimates gives

$$
 (4(16+10^8)+16)\frac{N^2}{G^8}\le\frac{N^2}{4L^4}.
$$

The condition $c\ge16$ absorbs the numerical constants here and in
the sliding length without spending an extra logarithm.

## 8. The gap length and the next obstruction

[BandScale](PowerRange/BandScale.lean) checks that the integer width
satisfies $8JG^{19}\le\sqrt N$ for $H\ge\sqrt N(c\log N)^{19}$
eventually. The spare factor in $16H(J-1)\le N+1$ pays for rounding.
The [adaptive transfer](../chen/MeanSquare/Adaptive.lean) then yields
both prime-pair statements. Neither $c$ nor a numerical starting
value for $x$ is supplied. For $\log\log N\ge c^{19}$ the explicit
threshold $\sqrt N\log^{19}N\log\log N$ also suffices.

The table gives the powers of $G$ used in each version. The old
scale was $16\log N$, and the new one is $c\log N$.

| Quantity | Earlier bound | Current bound |
| --- | --- | --- |
| Denominator limit $Q$ | $G^{13}$ | $G^{13}$ |
| Progression error divided by $\sqrt N$ | $G^3$ | $G^2$ |
| Maximum long multiplier divided by $\sqrt N$ | $G^7$ | $G^6$ |
| Sufficient gap length divided by $\sqrt N$ | $G^{20}$ | $G^{19}$ |

Two constraints meet at exponent 19. The product-frequency estimate
needs $T\ge Q$, costing $6+13$ powers of $G$. The progression argument
needs $QJ\le P$, also costing $13+6$. Both improvements were necessary.
Keeping the progression constant alone would still leave $UV$ too
large. The cancellation in (2) allows the larger $V$ without paying
for all the newly exposed large multipliers.

The cancellation applies to the cutoff difference. The long
bilinear sums still use Cauchy–Schwarz over the remaining blocks.
One next question is whether the close multipliers in Section 3
can be treated as a group using the phases along each progression
before summing absolute values. That could reduce the harmonic loss
in the denominator cutoff. The distant multipliers would need a
matching estimate.

The theorem concerns a mean square. A fixed exceptional gap, including
two, can persist throughout these averages.
