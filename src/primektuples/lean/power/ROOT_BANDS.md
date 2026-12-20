# A local large sieve for prime-pair averages

Put $N=2x$, $M=N+1$, $L=(\log N)^2$, and write $e(t)=\exp(2\pi i t)$.
Let $P_x(h)=\#\{p\le x:p,\ p+h\text{ prime}\}$. There is a fixed $c\ge64$ such that

$$
 \frac1H\sum_{1\le h\le H}
 \left(\frac{P_x(h)\log^2 x}{x}-\mathfrak S(\{0,h\})\right)^2
 \longrightarrow 0
 \qquad \left(\sqrt N(c\log N)^{18}\le H\le x\right).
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
Type I terms. Complementary divisors and spacing then lowered the shared
exponent to 13 and the gap exponent to 20. The signed transfer in
Section 6 and the progression estimate with its constant retained
brought the gap exponent to 19. The phase estimate in Section 3
lowers the shared exponent to 12 and the gap exponent to 18.

Put $G=c\log N$. The parameters are

$$
 Q=G^{12},\qquad P=\sqrt N/G^6,\qquad
 Y_q=\lfloor q\sqrt N G^6/32\rfloor,\qquad 8JG^{18}\le\sqrt N.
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
$C\sqrt N\log^2 N$ estimate with $c=\max(64,C)$. Keeping this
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
the floor. Indeed $G^2\ge4096L$ and the unrounded length is at least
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

The pointwise geometric sum estimate has a harmonic tail. The new
argument keeps each progression of product frequencies together
and averages over translations **before** taking absolute values.
The average gives a product of two geometric sums. The gain survives
the different upper endpoints in Vaughan's identity.

Take $1\le Z\le Q$, $Z\le R\le G^6\sqrt N$, $K=N/R$, and a set
$S$ of positive integers in $[R/2,R]$. Usually $Z=Q$. Put

$$
 \beta_{m,i}=m\alpha_i,\qquad U_m=\lfloor N/m\rfloor,\qquad
 D=\min(N,\lfloor 2K\rfloor),\qquad
 v_{m,i}(k)=1_{V_0<k\le U_m}\,e(k\beta_{m,i}).
$$

Here $V_0$ is zero for Type I and $V$ for Type II.
For arbitrary complex coefficients write

$$
 P_m(k)=\sum_{i<J}w_{m,i}e(k\beta_{m,i}),\qquad
 b_m=\sum_{i<J}|w_{m,i}|^2 .
$$

We prove the following dual estimate with the original upper endpoints.

$$
 \sum_{1\le k\le D}\left|\sum_{m\in S,\ k\le U_m}P_m(k)\right|^2
 \le 10^6\frac{N}{Z}\sum_{m\in S} b_m .
$$

Discarding $k\le V_0$ can only decrease this sum. The previous
absolute row estimate cost $3200NG/Z$. The Lean lemmas below apply
directly to finite sums. None takes a progression estimate as input.

| Lean result | Purpose |
| --- | --- |
| [`rectangle`](PowerRange/PhaseSieve.lean) | Bound the product of two geometric sums |
| [`progression`](PowerRange/PhaseSieve.lean) | Control a full progression of frequencies |
| [`BlockData.averaged`](PowerRange/PhaseBlocks.lean) | Sum the translated rectangles over all multipliers |
| [`BlockData.sharp`](PowerRange/PhaseEndpoints.lean) | Recover the exact endpoints |
| [`inner_bound`](PowerRange/BandDual.lean) | Apply the estimate to the original bilinear form |

### A single progression

Let $D_A(z)=\min(A,1/(2\|z\|_{\mathbb R/\mathbb Z}))$ with $D_A(0)=A$.
The identity behind [PhaseSieve](PowerRange/PhaseSieve.lean) is

$$
 \sum_{h=1}^B\sum_{k=1}^F e((h+k)z)
 =\left(\sum_{h=1}^B e(hz)\right)\left(\sum_{k=1}^F e(kz)\right).
$$

Its absolute value is at most $D_B(z)D_F(z)$. To bound the energy of
$P_m$ on $1\le k\le d\le4K$, use $B=\lceil K\rceil$, $F=d+B$
and replace $w_{m,i}$ by $w_{m,i}e(-B\beta_{m,i})$. For every $h$
the new rectangle includes the original interval, at indices $k+B-h$.

Take $z=\beta_{m,i}-\beta_{m,l}$. The step $m/M$ is in
$[1/(4K),1/K]$ and $2J\le K$, so $\|z\|\ge |i-l|/(4K)$.
Each geometric sum is bounded by $10K/(1+|i-l|)$, including on the
diagonal. The sum of $(1+|i-l|)^{-2}$ over $l$ is at most 4 by
telescoping. The finite Schur estimate and division by $B$ give

$$
 \sum_{k=1}^d |P_m(k)|^2 \le 800K b_m.
$$

This is where the earlier harmonic sum over $l$ disappears.

### Count nearby progressions

[BandRows](PowerRange/BandRows.lean) sets
$J'=\max(J,G^{24})$ and $T=K/(8J')$. Only the approximation and
the separation test use $J'$. The sums still contain exactly $J$
frequencies. Eventually $QJ'\le P$ and $T\ge Q$.
Dirichlet approximation at $\alpha_0$ gives a reduced $a/q$ with

$$
 q|\alpha_0-a/q|\le QJ'/N,\qquad
 |\alpha_0-a/q|\le q^{-2},\qquad Q<q\le N/(QJ')=8RT/Q .
$$

The lower bound follows because the small-denominator test failed.
For fixed $m$ let $z_n=\alpha_0(m-n)$. Call $n$ nearby when
$\|z_n\|\le1/T$. [Crowding](PowerRange/Crowding.lean) counts these
multipliers in blocks $b=\lfloor n/q\rfloor$. With $n_0=qb$, the label

$$
 q\,\mathrm{round}(z_n)+an-
 \mathrm{round}\big(q\alpha_0 m+(a-q\alpha_0)n_0\big)
$$

has absolute value at most $q/T+2$. Within each block the label
determines $an\bmod q$ and hence $n$. Since $q,T,R\ge Z$
and $qZ\le8RT$, the count is at most

$$
 (\lfloor R/q\rfloor+1)(5+2q/T)\le32R/Z.
$$

### Average the upper endpoint

Now set $B=\lfloor K/Z\rfloor$, so $K/(2Z)\le B\le K/Z$.
[PhaseBlocks](PowerRange/PhaseBlocks.lean) estimates

$$
 \sum_{h=1}^B\sum_{k=1}^{D+B}
 \left|\sum_{m\in S,\ k\le U_m+B}P_m(h+k)\right|^2.
$$

For a pair $m,n$ the common length is $\min(U_m,U_n)+B$,
independent of $h$. For nearby pairs apply the single-progression
estimate to the two whole sums. Since $D+2B\le4K$, the absolute
inner product costs at most $800KB(b_m+b_n)$.

For the other pairs both frequencies are within $J/K\le1/(8T)$
of their own centres. Thus $\|\beta_{m,i}-\beta_{n,l}\|\ge1/(2T)$.
Each rectangular kernel is bounded by $4T^2$. Expanding and using
$|w_{m,i}w_{n,l}|\le |w_{m,i}|^2+|w_{n,l}|^2$ gives the cost
$4JT^2(b_m+b_n)$. The extra width in the approximation ensures
$8Z^2T\le K$, so $4JT^2 Z\le BK$. Even counting all $R$ possible
multipliers now suffices. The sum of the coefficients of $b_m+b_n$
in one row is at most

$$
 800KB\cdot32R/Z+4JT^2R\le26000BN/Z .
$$

Symmetry gives the total bound $52000BN\sum_m b_m/Z$.

### Restore the exact cutoff

[PhaseEndpoints](PowerRange/PhaseEndpoints.lean) applies this bound
with $w_{m,i}e(-B\beta_{m,i})$ and restricts to indices $k+B-h$ for
$1\le k\le D$. The resulting upper cutoff is $k\le U_m+h$.
The excess consists precisely of $U_m<k\le U_m+h$.

For fixed $k,h$, let $n$ and $m$ be the smallest and largest
multipliers in this excess, if any. Then $N<kn$ and $km\le N+BR$.
In particular $k\ge K$ and $m-n\le BR/K\le R/Z$.
There are at most $2R/Z$ such multipliers since $R\ge Z$.
Cauchy–Schwarz over just these multipliers and the single-progression
bound give an error energy of at most $1600N\sum_m b_m/Z$ per shift.
Using $|u-v|^2\le2|u|^2+2|v|^2$ and averaging over $h$ proves the
claimed sharp cutoff estimate.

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

[BandDual](PowerRange/BandDual.lean) applies duality to the sharp cutoff estimate
from Section 3. At $Z=Q$ this gives

$$
 \sum_{m\in S,\,i<J}\left|\sum_k b_k v_{m,i}(k)\right|^2
 \le \frac{10^6N}{G^{12}}\sum_k |b_k|^2 .
$$

Use separate second moments for the two coefficient sequences.
Suppose $\sum_{m\in S}|a_m|^2\le RA$ and
$\sum_{k\le D}|b_k|^2\le DB$ for $D\le N$. Cauchy–Schwarz in $m$
and the dual bound cost $10^6R A N D B/G^{12}$ per block with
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

One block costs at most $256\cdot10^6 N^2/G^{10}$. Summing at most
$2G$ blocks by Cauchy–Schwarz costs at most $1024\cdot10^6 N^2/G^8$
in total.
For the short transition in Section 6 we use a version of this estimate
that keeps the lower multiplier threshold $Z$ and the coefficient
moments explicit. With $1\le Z\le Q$, $Z\le R\le G^6\sqrt N$, the
dual bound in Section 3 costs $10^6N/Z$. The resulting energy bound
for $Z<m\le D$ is

$$
 4(1+\log D)^2 AB\cdot2\cdot10^6N^2/Z. \tag{1}
$$

The block count here depends on $D$, which can be much smaller than $N$.

## 6. Signed cancellation between dyadic blocks

The three integer cutoffs are

$$
 U=\lfloor G^{12}\rfloor,\quad W=\lfloor G^{11}\rfloor,\quad
 V=\lfloor\sqrt N/G^6\rfloor.
$$

At these parameters both $N/(V+1)$ and $UV$ are at most
$G^6\sqrt N$. The previous cutoff $U=\lfloor G^{13}\rfloor$ required
a signed transfer to meet this bound. We retain the
[transfer](PowerRange/BandSwitch.lean) for the transition from $U$
to $W$, which places the remaining linear Type I terms below
$G^5\sqrt N$ and saves a further factor of $G$ on the transition.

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
 \le 128\cdot10^6N^2/G^9. \tag{3}
$$

Indeed (2) has outer multipliers only in $(W,U]$. In (1) take
$Z=G^{11}$, $D=U$, $A=(1+\log U)^2$ from the pointwise bound on
$\Lambda$, and $B=16G$ from Section 4. The resulting bound is
$128\cdot10^6(1+\log U)^4N^2/G^{10}$. Eventually
$(1+\log(G^{12}))^4\le G$, giving (3). Taking absolute values
before the signed sum in (2) would lose this restriction.

### Finishing Vaughan's identity

The remaining multipliers all meet the upper bound in Section 3.

| Sum | Upper bound on the multiplier | Inner coefficient |
| --- | --- | --- |
| Linear Type I at $W$ | $WV\le G^5\sqrt N$ | $1$ |
| Logarithmic Type I | $V$ | $\log k$ |
| Type II above $U$ | $\lfloor N/(V+1)\rfloor\le G^6\sqrt N$ | $\beta_V(k)$ for $k>V$ |
| Transferred terms | $U$ | $\beta_V(k)$ for $k>V$ |

For the first two sums, multipliers $m\le U$ satisfy
$\|m\alpha_i\|>P/N$ by rounding $m\alpha_i$ to the nearest integer.
Geometric sums and partial summation suffice there. Including the
initial segment at $W$ gives

$$
 \sum_{i<J}|\widehat\Lambda(\alpha_i)|^2\le10^{11}N^2/G^8.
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
$A_s=\prod_{p\in s}(p-1)^{-1}$. The previous bound $D_s^5 A_s^8\le32$
would give only $O(G^{-15/2})$ at $Q=G^{12}$.
[BandIsolation](PowerRange/BandIsolation.lean) now proves

$
 D_s^2 A_s^3\le8.
$

Indeed $p^2\le(p-1)^3$ for $p\ge4$. The factors for 2 and 3
cost at most 4 and 2 respectively, each occurring at most once.
Since $D_s>G^{12}$ this gives $A_s\le2/G^8$. The incomplete period
costs at most $2D_s$, with
$D_s\le G^{32}\le N/G^8$ eventually. Parseval bounds the contribution
to the band by $8N^2/G^8$. All the other model terms combined contribute
at most $\sqrt N G^{102}$ in norm per frequency. Together with the
prime-power error this costs at most $16N^2/G^8$ in squared norm over
the band. Combining the three estimates gives

$$
 (4(16+10^{11})+16)\frac{N^2}{G^8}\le\frac{N^2}{4L^4}.
$$

The condition $c\ge64$ absorbs the numerical constants here and in
the sliding length without spending an extra logarithm.

## 8. The gap length and the next obstruction

[BandScale](PowerRange/BandScale.lean) checks that the integer width
satisfies $8JG^{18}\le\sqrt N$ for $H\ge\sqrt N(c\log N)^{18}$
eventually. The spare factor in $16H(J-1)\le N+1$ pays for rounding.
The [adaptive transfer](../chen/MeanSquare/Adaptive.lean) then yields
both prime-pair statements. Neither $c$ nor a numerical starting
value for $x$ is supplied. For $\log\log N\ge c^{18}$ the explicit
threshold $\sqrt N\log^{18}N\log\log N$ also suffices.

The explicit threshold is eventually smaller than
$\sqrt N\log^{19}N$. The transfer also gives this latter range
directly as `log19_range`.

| Quantity | Previous bound | Current bound |
| --- | --- | --- |
| Denominator limit $Q$ | $G^{13}$ | $G^{12}$ |
| Dual energy per unit coefficient mass | $3200NG/Z$ | $10^6 N/Z$ |
| Progression error divided by $\sqrt N$ | $G^2$ | $G^2$ |
| Maximum long multiplier divided by $\sqrt N$ | $G^6$ | $G^6$ |
| Sufficient gap length divided by $\sqrt N$ | $G^{19}$ | $G^{18}$ |

Two constraints meet at exponent 18. The separation estimate needs
$T\ge Q$ and the progression argument needs $QJ\le P$. Both cost
$12+6$ powers of $G$. The numerical constants in the new bound are
larger, so the improvement is asymptotic.

The remaining $G^{12}$ comes from $G^8$ for the band target, $G^2$
for the coefficient moments and $G^2$ for summing the long dyadic
blocks. The single-progression estimate no longer costs a logarithm.
A next question is whether one can sum the long blocks with a smaller
loss while controlling the isolated model term for the resulting
smaller $Q$. The latter issue matters because $D_s^2 A_s^3\le8$
is just sufficient at the present exponent.

The theorem concerns a mean square. A fixed exceptional gap, including
two, can persist throughout these averages.
