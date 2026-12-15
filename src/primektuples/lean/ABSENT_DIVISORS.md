# A positive proportion of ternary splits have no neighboring divisor

The [switched semiprime bound, Sections 7–8](SWITCHED_SEMIPRIMES.md)
charged every balanced ternary split once for the possible presence
of a large divisor on the other member. Here we prove that a positive
proportion of those charges can be removed at the **fixed gap two**.
The argument applies separately to either orientation.

Use $X=x+2$, $L=\log X$, $u=\lfloor X^{1/5}\rfloor$ and put

$$
 \mathfrak S=2\prod_{p>2}(1-1/(p-1)^2),\qquad
 \mathcal N=\mathfrak S X/L^2 .
$$

An eligible member is squarefree, in $[2,X]$, and has no prime divisor
through $u$. For $\epsilon=2,-2$ count eligible $m,t$ with

$$
 t=m+\epsilon=cde,\qquad 1<c<d<e<cd,\qquad k=cd.
$$

Count each split once. Different splits of the same integer can count.
The question concerns the interval and divisor count

$$
 I(m,k)=\big(\max(X^{2/5},X/k),\sqrt m\big),\qquad
 \nu(m,k)=\#\{a\in I(m,k)\cap\mathbb N : a\mid m\}.
$$

Here the set consists of positive divisors of $m$ in the open interval.
Write $T_\epsilon$ for the number of splits and $D_\epsilon$ for the
number with $\nu=0$.

## 1. Results

For all sufficiently large $X$,

$$
 \boxed{D_2+D_{-2}>0.00362\,\mathcal N,\qquad
 D_\epsilon>0.001244\,T_\epsilon.}
 \tag{1}
$$

The first bound still holds if we count only intervals whose upper
endpoint is at least $L^A$ times their lower endpoint, for any fixed
$A>0$. Thus the result holds even after removing intervals too short
to contain an integer. The constants are deliberately rounded down.

The following stronger percentages apply **within** the indicated
bands. Each band has $\gg\mathcal N$ eligible splits per sign.

| Range of $k$ | Eventual fraction with $\nu=0$ |
| --- | ---: |
| $\sqrt X<k\le X^{0.50097}$ | $>50.3\%$ |
| $\sqrt X<k\le X^{0.5001}$ | $>94.9\%$ |

On an individual range $K<k\le2K$ with $K\ge\sqrt X$ and
$K=X^{1/2+o(1)}$, the fraction tends to one. In particular this works
for $2\sqrt X<k\le4\sqrt X$, even on restricting to $X/2<t\le X-2$.

For the whole long term of [the divisor test](SWITCHED_SEMIPRIMES.md#1-which-term-needs-an-upper-bound)
pairing the two orientations gives

$$
 S_2+S_{-2}\le (2.934+o(1))\mathcal N .
 \tag{2}
$$

The preceding bound was $3.504$. The signed prime-pair test needs
only a cost allowance of $2.887$ on the same scale. Section 7
separates the savings from the linear sieve, the missing divisors
and the pairing argument. The [subsequent estimate](HIT_SPLITS.md#6-the-signed-constant)
reduces these two constants to $2.453$ and $2.409$, respectively.
The sign required for infinitely many
twins remains open.

[Lean](BitstringSieve/AbsentDivisors.lean) checks the finite interval
and counting arguments, the orthogonal local functions and a finite
sieve inequality. The distribution estimates and asymptotic deductions
below are mathematical proofs outside Lean.
The [constant checks](checks/test_absent_divisors.py) use exact rational
arithmetic.

## 2. Why a narrow band works

For either sign restrict to $\sqrt X<k\le X^{1/2+\eta}$ with fixed
$0<\eta\le1/100$. Suppress the sign. Use $T(\eta),D(\eta)$ for the
restricted totals and $H(\eta)=\sum\nu$. Exactly

$$
 D(\eta)=T(\eta)-H(\eta)+\sum(\nu-1)_+ .
 \tag{3}
$$

For a successful divisor $a$ write $m=ab$. Then

$$
 X/k<a<\sqrt X,\qquad a<b<k,\qquad ab\equiv-\epsilon\bmod k .
 \tag{4}
$$

Indeed $a^2<m\le X$ and $ab\le X<ak$. The cutoff $X^{2/5}$
is automatic since $k^5\le X^3$. For $k\le\sqrt X$ no such $a$
is possible. The [small-parts lemma](BitstringSieve/SwitchedSemiprimes.lean)
makes $c,d$ primes. A fixed $k$ gives at most one $c<d$.

The two estimates we need have different dependence on $\eta$.
Put

$$
 \begin{aligned}
 P(y)&=\frac{\log(3/2+5y)}{1/2+y},&
 \rho(z)&=\frac{1+\log(5z-1)}z\quad (2/5\le z\le1/2),\\
 B(\eta)&=\int_0^\eta P(y)\rho(1/2-y)\,dy,&
 U(\eta)&=\int_0^\eta\frac{9yP(y)}{(1/8-3y/4)^3}\,dy,\\
 c_-&=4\log(3/2),& c_+&=4 .
 \end{aligned}
$$

We prove

$$
 \begin{aligned}
 (c_-B(\eta)+o(1))\mathcal N &\le T(\eta)
       \le(c_+B(\eta)+o(1))\mathcal N,\\
 H(\eta)&\le (U(\eta)+o(1))\mathcal N .
 \end{aligned}
 \tag{5}
$$

Here $B(\eta)$ is of order $\eta$ and $U(\eta)$ is of order
$\eta^2$ as $\eta\downarrow0$. One factor of $\eta$ comes from
the range of $k$. The additional factor comes from the harmonic
length $\log(k/\sqrt X)$ of the possible $a$ in (4). A bound
uniform in the factors must retain that length.

## 3. Supply of eligible splits

First leave the neighbor $m=t-\epsilon$ unsieved. Write
$y=\log k/L-1/2$. In the band, the number of ternary splits before
sieving $m$ is

$$
 (B(\eta)+o(1)) X/L .
 \tag{6}
$$

To see this, discard $t<X/L^{20}$ at cost $O(X/L^{20})$ by bounded
multiplicity. We then have $d\le k/(u+1)\le X^{0.31}$ and
$e\ge X^{0.49}/L^{20}$, so $d<e$ automatically. Also $e<k$
since $k>\sqrt X$. For each $k$ the count of rough squarefree $e$
up to $X/k$ is $(\rho(1/2-y)+o(1))X/(kL)$.
There are only primes and products of two primes in this count
apart from 1. The prime number theorem and summation over the
smaller prime give the second term of $\rho$, as in
[the preceding integral calculation](SWITCHED_SEMIPRIMES.md#6-the-asymptotic-before-the-last-filter-and-the-explicit-bound-after-it).
Removing products with a repeated factor costs $O(X/u)$ in total.

For $k=cd$ the reciprocal prime sums have measure
$dr\,ds/(rs)$ with $r=\log c/L$, $s=\log d/L$. Holding
$r+s=1/2+y$ gives

$$
 \int_{1/5}^{(1/2+y)/2}\frac{dr}{r(1/2+y-r)}=P(y).
$$

This proves (6). The same count without the band is
$(J(1/2)+o(1))X/L$ with $J(1/2)<0.364$ from
[the earlier equation (15)](SWITCHED_SEMIPRIMES.md#7-a-numerical-upper-bound-even-at-the-square-root).

Now apply the [dimension-one linear sieve, Theorem 2 and (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
On the sequence of triples the test $h\mid m$ is
$cde\equiv\epsilon\bmod h$. For odd squarefree $h$ the density is
$1/\varphi(h)$. At 2 there is no loss. The error estimates needed
here are precisely [the mean absolute errors in (8)](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior).
Apply them on boxes in $c,d,e$ before imposing curved boundaries.
For fixed mesh ratio $1+\delta$, take an inner cover for the lower
bound and an outer cover for the upper bound. There are $O_\delta(L^3)$
boxes, so the errors sum to $o(X/L^j)$ for any required fixed $j$
by choosing the logarithmic saving in (8) large enough.
The unsieved box masses approach (6) by the same prime sums as
$\delta\downarrow0$. The endpoint conditions on $m$ remove only
boundedly many products. These arguments also apply to differences
of bands and to the full ordered region with $e<cd$.

The local product through $u$ is
$(1+o(1))\mathfrak S e^{-\gamma}/\log u$ by Mertens' theorem,
and the dimension-one product condition follows from the same
estimate with the usual $O(1/\log u)$ relative error. Take level
$X^{1/2-\xi}$, with $\xi>0$ small and fixed, then let $\xi\downarrow0$.
The sifting parameter tends to $5/2$ in these limits.
The lower and upper sieve functions are $2e^\gamma\log(s-1)/s$
and $2e^\gamma/s$ in this range. They yield $c_-,c_+$ in (5).
One may fix $s<5/2$ and take level $(u+1)^s$ to keep $s$ exactly
constant. Discarding squareful surviving neighbors costs $O(X/u)$
since each $t$ has bounded multiplicity. This proves the first line
of (5).

## 4. Counting hits by a modular hyperbola

This is the step that preserves the extra factor of $\eta$.
Fix $k=cd$ as above. For each rectangle in (4), with $A$ and $B'$
integer points in its two coordinate intervals, count the solutions of

$$
 ab\equiv-\epsilon\bmod k,\qquad e=(ab+\epsilon)/k .
$$

We only need an upper bound, so relax the ordering and endpoint
conditions inside a covering rectangle, retaining $1\le a,b<k$
and $a>X/k$. Every hit gives such a point. Conversely a point fixes
$e$, and $k$ fixes $c,d$, so distinct hits give distinct points.
Use the base mass $Y=AB'\varphi(k)/k^2$.

### Two disjoint tests at each prime

Use small primes $p<u$, all coprime to $k$. The first event is
$p\mid ab$. The second is $p\mid e$ for odd $p$.
They are disjoint by the gap equation. At 2 restrict to the first
event since $e$ and $ab$ have the same parity. The local probabilities
are

$$
 \alpha_p=2/p-1/p^2,\qquad
 \beta_p=\begin{cases}(1-1/p)/p &p>2,\\0&p=2,\end{cases}
 \qquad g_p=1-\alpha_p-\beta_p .
$$

Thus $g_2=1/4$ and $g_p=(1-1/p)(1-2/p)$ at odd primes.

For coprime squarefree $r,s$ supported on the small primes, with
$s$ odd, the count for $r\mid ab$, $s\mid e$ is

$$
 Y\prod_{p\mid r}\alpha_p\prod_{p\mid s}\beta_p
 +O\big(3^{\omega(r)}(ks)^{1/2+o(1)}\big).
 \tag{7}
$$

Indeed $s\mid e$ replaces the modulus by $ks$. For each $p\mid r$
expand $[p\mid a]+[p\mid b]-[p\mid a][p\mid b]$. Each term divides
out $r_1\mid a,r_2\mid b$ and leaves a unit class
$-\epsilon(r_1r_2)^{-1}$ modulo $ks$. The two new intervals have
lengths at most $k$. Apply the
[rectangle estimate (10) in Shparlinski, Modular Hyperbolas](https://arxiv.org/pdf/1103.2879#page=14),
which follows from the Weil bound for Kloosterman sums and holds for
composite moduli. Replacing the numbers of multiples by $A/r_1,B'/r_2$
costs $O(1)$ in the main term since both lengths are at most $ks$.
The factor $\varphi(ks)/(ks)^2$ gives the $\beta_p$ for $p\mid s$.
Expanding the three terms for each remaining prime gives $\alpha_p$.

### A square with different costs for the two tests

An $s$ test in (7) costs an extra $\sqrt s$. Keep the two tests
separate. For each prime the following functions are evaluated on three
states of probabilities $g,\alpha,\beta$, with the subscript $p$ omitted.

| Function | Neither | $p\mid ab$ | Second event |
| --- | ---: | ---: | ---: |
| $f_0$ | $1$ | $1$ | $1$ |
| $f_1$ | $\alpha/(1-\alpha)$ | $-1$ | $\alpha/(1-\alpha)$ |
| $f_2$ | $\beta/((1-\alpha)g)$ | $0$ | $-1/(1-\alpha)$ |

Their pairwise inner products vanish, and the squared norm of each
function is its value in the first column. These identities follow
by multiplication of the three entries by their probabilities.
At 2 omit $f_2$, which has norm zero. Put
$h_1(p)=\alpha_p/(1-\alpha_p)$ and
$h_2(p)=\beta_p/((1-\alpha_p)g_p)$ and extend each multiplicatively
on squarefree integers. In particular $1+h_1(p)+h_2(p)=1/g_p$.

Use products $f_{r,s}$ of $f_1$ over $p\mid r$ and $f_2$ over
$p\mid s$, with $r,s$ as in (7). Sum over the support

$$
 r s^{3/2}\le Z,\qquad
 G(Z)=\sum_{r s^{3/2}\le Z} h_1(r)h_2(s)
$$

with the same squarefreeness, coprimality and parity restrictions.
Take $Z<u$. At every surviving point the square
$(\sum f_{r,s})^2$ is $G(Z)^2$. In the independent model it has
expectation $G(Z)$ by orthogonality. We can transfer this latter
calculation to the rectangle with an error bound. No probabilistic
independence of the actual divisibilities is assumed.

In the product $f_{r,s} f_{r',s'}$, write each local function as a
constant plus multiples of the two event indicators. All coefficients
are absolutely bounded. A second event can occur only at a prime in
$ss'$ since $f_1$ has equal entries on the first and third states.
Any term with conflicting events is zero. Consequently (7) gives
an error at most $X^{o(1)}\sqrt{kss'}$ per pair of indices. This
absorbs the number of terms and the factors exponential in
$\omega(rsr's')$. Since

$$
 \sum_{rs^{3/2}\le Z}\sqrt s
 \le Z\sum_{s\le Z^{2/3}}1/s\ll Z(1+\log Z),
$$

summing the square bounds the number of survivors in the rectangle by

$$
 \frac{Y}{G(Z)}+
 O\left(\frac{X^{o(1)}\sqrt k\,Z^2}{G(Z)^2}\right).
 \tag{8}
$$

The [finite proof](BitstringSieve/AbsentDivisors.lean) checks the
local identities, their product over any finite set of primes, the
square estimate with moment errors, and its use for a covering of
the divisor rows.

### Evaluating the normalizing sum

We have

$$
 G(Z)\sim\frac{(\log Z)^3}{9\mathfrak S}.
 \tag{9}
$$

For details, write $W(r,s)$ for the coefficient in $G$, zero outside
the allowed support conditions other than the size bound.
Factor its two-variable divisor convolution as
$W=(\tau(r)/r\cdot 1/s)*V$, with convolution in each coordinate.
The local polynomial for $V$ is

$$
 (1+h_1(p)z+h_2(p)w)(1-z/p)^2(1-w/p).
$$

For odd $p$ the nonconstant coefficients have absolute sum $O(p^{-2})$
since $h_1(p)=2/p+O(p^{-2})$ and $h_2(p)=1/p+O(p^{-2})$.
Thus $V$ is absolutely summable and its sum equals
$\prod_p(1-1/p)^3/g_p=1/\mathfrak S$. The factor at 2 equals $1/2$.
The remaining harmonic sum is

$$
 \sum_{s\le Z^{2/3}}\frac1s\sum_{r\le Z/s^{3/2}}\frac{\tau(r)}r
 =\frac12\int_0^{(2/3)\log Z}(\log Z-3t/2)^2\,dt
   +O((1+\log Z)^2)
 =\frac{(\log Z)^3}9+O((1+\log Z)^2).
$$

This follows by summing $1/(ij)$ over $ij\le Z/s^{3/2}$ and then
partial summation. Convolve back and use dominated convergence after
division by $(\log Z)^3$. This proves (9).

## 5. Summing the rectangles

For $k=X^{1/2+y}$ set

$$
 Z=X^{1/8-3y/4-\xi},\qquad 0<\xi<1/100.
$$

This is less than $u$ for large $X$ and
$\sqrt k Z^2=(X/k)X^{-2\xi}$. Cover $X/k<a<\sqrt X$
by disjoint intervals of ratio at most $1+\delta$, the last
possibly shorter. For an interval starting at $A_0$, take
$1\le b\le\min(k-1,X/A_0)$. Thus the sum of the integer rectangle
areas is at most

$$
 (1+\delta)X \sum_{X/k<a<\sqrt X}1/a
 \le(1+\delta)X\big(\log(k/\sqrt X)+O(k/X)\big).
$$

There are $O_\delta(L)$ rectangles per $k$. The errors of (8) sum
over all $k$ to $o(X/L^2)$ even if every integer in range is used.
The harmonic rounding error is negligible as well. In the main term
$\varphi(k)/k=1+O(1/u)$ and $\log(k/\sqrt X)=yL$.
By (8)–(9) the limsup of $H(\eta)/\mathcal N$ is bounded by

$$
 (1+\delta)\int_0^\eta \frac{9yP(y)}{(1/8-3y/4-\xi)^3}\,dy .
$$

Here we used precisely the reciprocal prime sums for $k$ in Section 3.
Let $\delta,\xi$ tend to zero to get $U(\eta)$ in (5).

## 6. Lower bounds for absences

From (3) and (5),

$$
 \liminf \frac{D(\eta)}{\mathcal N}\ge c_- B(\eta)-U(\eta),
 \qquad
 \liminf \frac{D(\eta)}{T(\eta)}
 \ge 1-\frac{U(\eta)}{c_- B(\eta)} .
 \tag{10}
$$

For $\eta=0.00097$ the [rational computation](checks/test_absent_divisors.py)
gives $c_-B(\eta)>0.0035961$, $U(\eta)<0.0017859$ and a difference
greater than $0.001810$ per sign. The second bound in (10) exceeds
$0.503$. At $\eta=0.0001$ it exceeds $0.949$.
Since $\limsup T_\epsilon/\mathcal N\le4J(1/2)$, the same computation
proves both assertions of (1). In particular $D_\epsilon$ has order
$X/L^2$.

For the interval-length refinement, keep $m\ge X/L^{20}$ and
$k\ge\sqrt X L^{A+10}$. The first restriction loses $o(\mathcal N)$
by bounded multiplicity. For any fixed $\delta>0$ the lost strip in
$k$ eventually lies inside the band of width $\delta$ in the exponent.
By (5) its limsup cost divided by $\mathcal N$ is at most
$4B(\delta)\to0$. On what remains,
$\sqrt m/(X/k)\ge L^A$ and $X/k\ge X^{0.49}$. These intervals have
many integers available.

### One dyadic interval of products

Let $\sqrt X\le K=X^{1/2+o(1)}$, and $K<k\le2K$.
There are still $\gg X/L^3$ eligible splits per sign. For example
keep $X/2<t\le X-2$ and $X^{0.21}<c<X^{0.22}$.
For each such prime $c$, take primes $K/c<d\le 2K/c$.
Their reciprocal sum is $\gg1/L$ by the prime number theorem,
uniformly in $c$, and the reciprocal sum over $c$ is bounded below
by a positive constant. The prime choices of $e$ in the specified
$t$ interval already give $\gg X/L^2$ unsieved triples.
The lower sieve in Section 3 applies on inner boxes here as well.
To see that enough boxes fit, first take $1.2K<k<1.8K$ and
$0.6X<t<0.9X$, then cover these by boxes of sufficiently small
fixed ratio contained in the original ranges.

Conversely $\sum_{K<cd\le2K}1/(cd)\ll1/L$ for the relevant prime
pairs, by summing $d$ in each fixed-ratio interval and $c$
reciprocally in its power range. The rectangle proof bounds the
hits by

$$
 \ll X(1+\log(K/\sqrt X))/L^4=o(X/L^3).
$$

Thus even for $X/2<t\le X-2$ the absent fraction tends to one.
When $K=2\sqrt X$ the interval length on this population is
at least $(1/\sqrt 2-1/2-o(1))\sqrt X$.

## 7. Consequences for the signed prime-pair test

Let $S=S_2+S_{-2}$ count **all** the long factorizations in both
directions, including $a\le X^{2/5}$. Write $N$ for the eligible
prime-pair count and $C_{\le X}$ for the expression in
[the earlier equation (2)](SWITCHED_SEMIPRIMES.md#1-which-term-needs-an-upper-bound).
For each start record the unordered numbers of prime factors of the
two members, with $r_{ij}$ counting type $(i,j)$. The table in that
section gives the exact identity

$$
 N=C_{\le X}-S+E,\qquad
 E=r_{13}+6r_{34}+36r_{44}.
 \tag{11}
$$

There are three separate improvements.

### Applying (5) to the earlier upper bound

Write $J=J(1/2)$, let $F_0$ be the four-prime integral from
[the preceding Section 7](SWITCHED_SEMIPRIMES.md#7-a-numerical-upper-bound-even-at-the-square-root),
$C_1=2\log(3/2)$, and $I_0$ the integral from the preceding (11) at
$2/5$. The upper linear sieve in Section 3 applies both to balanced
ternary splits and to four-prime members, using their three
representations with composite $e$. Thus we can replace the earlier
$C_0$ by 4, giving

$$
 \limsup S/\mathcal N\le 2(I_0+4J+2F_0(4+2C_1))<3.428 .
$$

In the band all hits have $a>X^{2/5}$. On it use the direct upper
bound $U(\eta)$ for hits, and outside it apply the linear sieve to
the remaining splits. Keep the whole former allowance for multiple
hits as an upper bound outside the band. This saves at least
$2(4B(\eta)-U(\eta))$ in the upper constant. At $\eta=0.00233$ it
gives $3.406$. This is a replacement of the estimate on a subset.
Subtracting the full population of a band and then also subtracting
its absences would count the saving twice.

### Pairing the two orientations

We can do better before taking any upper bounds. Set $T=T_2+T_{-2}$.
A split is called balanced here when $e<cd$. Consider the two counts

* $D^+$ counts balanced splits with $e>X^{7/15}$ and $\nu=0$.
* $D^+_3$ imposes in addition that the ternary member has three prime
  factors, so that $e$ is prime.

There can be no smaller long divisor on these splits because
$X/k\ge e>X^{2/5}$. The following inequalities are **pointwise**
before summation over the starts.

$$
 \boxed{S\le T-D^+_3+3r_{44},\qquad S-E\le T-D^+.}
 \tag{12}
$$

Here is the arithmetic behind them. In any long configuration $a>e$
and $a>X^{1/3}$. A member with three primes $p<q<r$ is balanced if
$r<pq$. It then has just one balanced split, largest part $r$,
and its smaller binary divisors are $p,q,r$. The smallest $p$ is
below $X^{1/3}$ and $q<X^{2/5}$ since $pq^2<X$.
A four-prime member has three balanced splits. Each pairs two primes
as the largest part and leaves the other two as singletons.
In each complementary pairing only the smaller product is below
the member's square root. Every individual prime is below $X^{2/5}$,
every pair above it, and at most one individual prime exceeds $X^{1/3}$.

1. **One member has no balanced split.** It supplies at most one
   smaller binary divisor above $X^{1/3}$. This is immediate for
   primes and semiprimes. For an unbalanced triple $r>pq$ the
   smaller divisors are $p,q,pq$ and $q\le X^{1/3}$, since otherwise
   $pq>X^{1/5+1/3}>\sqrt X$. Only the other member can be the
   ternary side of a long hit. Each of its splits pays at most once.
   A split counted by $D^+$ pays nothing.
2. **Two balanced triples.** The direction with the larger largest
   prime as ternary part is impossible, because the binary divisor
   must be larger still. In the other direction at most two divisors
   work. If two work they are $q,r$ on the binary side with
   $q>X^{1/3}$. Then $r\le X/(pq)<X^{7/15}$ and the opposite
   largest part is even smaller. Neither split can be in $D^+$.
   If just one works its own ternary split is outside $D^+$.
3. **One balanced triple and one four-prime member.** Compare each
   of the three smaller pair products on the four-prime member with
   the largest prime of the triple. Each comparison can give a hit
   in at most one direction. Indeed a ternary pair product exceeds
   $X^{2/5}$, so only the largest prime of the triple can beat it.
   In the other direction at most one additional individual prime of
   the four-prime member can beat the largest part of the triple.
   This gives at most four hits. If the triple split belongs to
   $D^+_3$, only the three comparisons in the reverse direction
   remain. For the second inequality the slack of six already
   exceeds the entire possible cost.
4. **Two four-prime members.** The only possible binary divisors
   are smaller pair products. Compare the three on each side in
   nine pairs, each allowing at most one direction. This gives
   nine hits for six splits, hence the extra three in the first
   inequality. The slack of 36 suffices for the second.

This proves (12), including starts with no long hits.

### Final constants

All band splits with $t\ge X/L^{20}$ satisfy $e>X^{7/15}$ for
large $X$, since $k\le X^{0.51}$. Thus the lower bound (1) holds
already for $D^+$. More efficiently, bound $T-D^+$ by using the
linear sieve outside the band and $H(\eta)$ inside. This gives
$2(4J-4B(\eta)+U(\eta))$ as upper constant. For $T-D^+_3$ replace
$B(\eta)$ by

$$
 B_3(\eta)=\int_0^\eta\frac{P(y)}{1/2-y}\,dy ,
$$

the mass with $e$ prime. The complementary region is handled
directly by (8) of the previous note with $e$ restricted to composites
in the band. The full hit bound $U(\eta)$ remains valid. Finally,
$r_{44}\le(C_1 F_0+o(1))\mathcal N$ by applying the
[earlier four-prime estimate (14)](SWITCHED_SEMIPRIMES.md#7-a-numerical-upper-bound-even-at-the-square-root)
in **one** orientation with the four-prime indicator as weight.
Each start with two four-prime members is then counted once.

Taking $\eta_3=0.00168$ and $\eta=0.00233$ respectively gives

$$
 \begin{aligned}
 \limsup S/\mathcal N
   &\le 8J+3C_1F_0-2(4B_3(\eta_3)-U(\eta_3))<2.934,\\
 \limsup(S-E)/\mathcal N
   &\le 8J-2(4B(\eta)-U(\eta))<2.887.
 \end{aligned}
 \tag{13}
$$

In particular
$$
 \boxed{N\ge C_{\le X}-(2.887+o(1))\mathcal N.}
$$

The second constant is for the signed cost only. Neither estimate
proves that $C_{\le X}$ exceeds the corresponding cost.
The [next estimate](WIDE_DIVISORS.md) treats $X^{2/5}<e\le X^{7/15}$.
Here two primes of a balanced triple still cannot both beat $e$.
The opposite direction needs care. A missing split can have its
own two larger primes hit in reverse. The new estimate identifies
these exceptions and gives a lower bound for the remaining misses.

## 8. Reproducible checks and scope

The [constant certificate](checks/test_absent_divisors.py) takes 400
equal subintervals for each band. It bounds $P$ below by using the
left numerator and right denominator, and above with the other
endpoints. For $\rho(1/2-y)$ the lower bound uses the right numerator
and left denominator. For $U$ integrate $y$ exactly on each cell and
use the right endpoint for the factor $(1/8-3y/4)^{-3}$.
For the older integrals the [shared routine](checks/test_switched_semiprimes.py)
uses 24,000 subintervals in each of the two regions for this
certificate. All logarithms use the positive series for
$2\operatorname{atanh}((x-1)/(x+1))$ with the explicit geometric
tail from the preceding note. Arithmetic and outward rounding
use rational numbers. The resulting upper bounds for the two lines
of (13) are $2.9337683705$ and $2.886954562699$.

The [finite scan](checks/scan_absent_divisors.py) enumerates $c,d$
and possible $e$. In the opposite direction it enumerates $a$ and
uses the unique possible $b<k$ in (4), checking by direct division
through $10^6$. The [data](checks/absent_divisors.csv) combine signs.
The column `room` requires the open interval to contain at least one
integer. `room_absent` counts such intervals containing no divisor.

| $x$ | Upper endpoint for $k$ | Eligible | Absent | With room | With room and absent |
| ---: | --- | ---: | ---: | ---: | ---: |
| $10^6$ | $X^{0.50097}$ | 168 | 168 | 3 | 3 |
| $10^6$ | $2\sqrt X$ | 3,138 | 3,083 | 1,599 | 1,544 |
| $10^8$ | $X^{0.50097}$ | 3,860 | 3,860 | 59 | 59 |
| $10^8$ | $2\sqrt X$ | 165,959 | 163,065 | 80,495 | 77,601 |

The narrow band at these endpoints has many geometrically empty
intervals. The argument after (10) is needed to tell what survives
that effect asymptotically. The numbers here are finite checks only.

From the `checks` directory run

```sh
python3 -B test_absent_divisors.py
python3 -B test_switched_semiprimes.py
python3 -B scan_absent_divisors.py > reproduced.csv
diff absent_divisors.csv reproduced.csv
```

The first script also checks (11) and both inequalities in (12)
start by start at $x=10^4,10^5,10^6$, with the largest allowed
set of zero-hit removals. The Lean module proves the finite steps
described in Section 1. The pairing argument in Section 7 and all
uses of analytic distribution theorems are on paper.
