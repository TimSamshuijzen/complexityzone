# Cancellation on the same composite cofactor

Use [the marked count and the loss in equation (8)](SEMIPRIME_PAIRING.md#3-a-sufficient-condition-using-only-composite-neighbors).
The requested $\liminf(E-L_0)\le75.591$ remains open. The
following bounds require no assumption on parity equidistribution.

* In the intersection of the two counts, at least **0.7818** units
  of weight cancel in the limit. The calculation charges a loss only
  once, including when several primes on its neighbor are marked.
* Regrouping the remaining terms using both orientations gives
  $E-L_0+\tau_X+N_{AT}\le78.3127+o(1)$. Here $\tau_X$ is the
  normalized twin count and $N_{AT}$ counts a marked semiprime
  next to a three-prime product in one orientation on average.
  Bounding the original rows separately gives 79.2725 instead.
* A sufficient estimate is $\liminf V\le1.2862$ in (12) below.
  Its joint count compares primes with products of **three**
  primes next to the same population of semiprimes. Both have
  odd factor count. The other two terms of $V$ are weighted
  counts with just a roughness condition on the neighbor.

## 1. Count the overlap before estimating it

Use $L=\log X$, $T_X=2C_2X/L^2$, $Y=X^{1/14}$,
$Y_6=X^{1/6}$ and $Z=X^{1/5}$. Take ordered pairs
$(m,n)$ with $n=m\pm2$, $\sqrt X<m,n\le X$, and divide sums
by $2T_X$. Write $\langle\cdot\rangle$ for that normalized sum.
Use $\Omega$ with multiplicities and $P^-$ for the least prime.
A roughness condition through $z$ means $P^->z$.

In $E,L_0$ the anchor $m$ is rough through $Z$, with
$i=\Omega(m)\in\{2,3\}$. With the [original finite weights](SIMULTANEOUS_FACTORS.md)
set
$$
 g_m=2w_{P^-(m)}-1,\qquad c_m=1-g_m,\qquad d_2=1,\quad d_3=2.
$$
Writing $u=L/\log P^-(m)$ gives $g_m=g(u)+o(1)$ uniformly,
$g(u)=u/3-1$. Put $B=99/200$ and
$$
 k(n)=\#\{p\mid n:\ p\text{ prime},\ Z<p\le X^B,\quad
 r=n/p\text{ composite},\quad P^-(r)>(\sqrt X/p)^{1/7}\}.
$$
At a single pair the two summands are
$$
 e=d_i k(n),\qquad l=c_m\,1_{Y<P^-(n)\le Z}.
$$
Thus the amount that actually cancels is
$\mathcal D=\langle\min(e,l)\rangle$. In particular
$$
 E=\mathcal D+\langle(e-l)_+\rangle,\qquad
 L_0=\mathcal D+\langle(l-e)_+\rangle.                         \tag{1}
$$
This common amount is already removed in $E-L_0$. Subtracting
a lower bound on it again from an upper bound on the difference
would count the same saving twice.

If $Y<q=P^-(n)\le Z$, then removing a marked $p>Z$ preserves
the factor $q$ as the least prime of $n/p$. Also
$(\sqrt X/p)^{1/7}\le X^{3/70}<Y$. The only other test is
compositeness of $n/p$. The exceptional case $n=pq$ costs
$o(1)$ since $n\le X^{B+1/5}$. Thus throughout this band, up to
that error, **every** prime divisor in $(Z,X^B]$ is a mark.
There can be at most four. In all calculations on the loss
band, repeated prime factors can be discarded for
$O(X\sum_{d>Y}d^{-2})=o(T_X)$.

## 2. A lower bound using two specified primes

Write $b=\log q/L$, $t=\log p/L$ and
$\theta(t)=\min((1+t)/2,1-3t/2)$. Select marks in the region
$$
 \frac1{14}<b<\frac3{25},\qquad
 \frac15<t<T(b),\qquad
 T(b)=\min\left(\frac27,1-\frac{20b}3,\frac25-\frac{4b}3\right).
                                                                    \tag{2}
$$
Write $j$ for the number of these marks at a pair, zero outside
this band. They have $q<Y_6$. The choice in (2) ensures that
$2t<\theta(t)$ and $s=(\theta(t)-t)/b-1>7/3$.

Use $\omega$ for Buchstab's function and $f$ for the lower
linear sieve function. For a nonnegative piecewise continuous
weight on the anchor, of mass $h$ in units $X/L$, we have
$$
 \langle \text{weight}\cdot j\rangle
 \ge h I-o(1),\qquad
 I=\iint_{(2)} e^{-\gamma}f(s)\frac{dt\,db}{t b^2}>0.8045 .
                                                                    \tag{3}
$$
To prove it prescribe $pq\mid n$ and sieve below $q$. The
progressions are $m\equiv\mp2\bmod pqd$ with $P^+(d)<q$,
so the largest two primes of the modulus recover $p,q$.
Use total level just below $\theta(t)$. The square tests on the
two leading primes follow from $2t<\theta(t)$ and
$t+2b<\theta(t)$. The lower Rosser support for the residual
level has all the remaining square tests. This uses
[Pascadi, Proposition 5.5(a)](https://arxiv.org/pdf/2505.00653#page=28)
and [Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20),
with the [modulus grouping and anchor separation](LARGEST_PRIME.md#2-cancellation-on-larger-families)
of the earlier calculation. Part (a) is relevant even
where $t>1/4$. For an anchor with least prime at most
$X^{1/3}$ use this prime as the intermediate variable.
Otherwise use the [two-large-prime decomposition](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors).
As in [the fifth-root estimate (3)](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root)
the exact factor count is retained. The upper endpoint of the
residual sieve is $q$ with $q$ excluded.

In the principal term only $p$ can divide the anchor.
Dropping its coprimality restriction costs
$O(L^{O(1)}X^{-1/5})$ per anchor, by summing the remaining
reciprocal totients. For $p,q$ the reciprocal masses give
$dt/t,db/b$ and the residual product gives
$2C_2 e^{-\gamma}/(bL)$. This proves (3) by first using
interior cells with a fixed level loss, then shrinking the
cells and the loss. All estimates are for averages over
the prescribed primes.

### Two marks on one neighbor

Reversing the orientation gives
$$
 \left\langle\binom j2\right\rangle
 \le 3.26721\,K+o(1),\qquad
 K=\frac{0.57}{2}\int_{1/14}^{3/25}
              \log^2(5T(b))\,\frac{db}{b^2}<0.15891.           \tag{4}
$$
In this direction first count $n=q p_1p_2 a$ with $p_1,p_2$
distinct and selected, and $P^-(a)\ge q$. Write
$v=1-b-t_1-t_2$. The measure before the shifted test, in
units $X/L$, is
$$
 \frac12\frac{db}{b}\frac{dt_1}{t_1}\frac{dt_2}{t_2}
                          \frac{\omega(v/b)}{b}.
$$
This follows by counting the rough residual $a$ and summing
the three reciprocal prime weights. We have
$v/b\ge(1/5)/b+5/3>3$ by the last bound in (2).
For $2\le x\le3$ the inequality $1+\log(x-1)\le0.57 x$
follows by maximizing the difference, since
$\log(1/0.57)<0.57$. The Buchstab delay equation then
propagates $\omega(x)\le0.57$ to all $x\ge3$.

Upper-sieve $m=n\mp2$ through $Z$, forgetting its length.
The upper multiplier 3.26721 used here and in Section 3
applies also to these reversed anchors. To detail the extension,
their least prime $q$ lies between $X^{1/14}$ and $Y_6$.
In the distribution proof just cited, take $q$ as the
Siegel–Walfisz slot, with the fixed small parameter chosen
so that $2\delta<1/14$. The cofactor coefficient counts a
bounded number of choices of the two other primes. All its
prime divisors exceed $Y$, giving at most thirteen slots.
Freeze the $q$-dependent restrictions on the cofactor on
interior boxes and use outer approximations for upper bounds.
The mass of the difference tends to zero by the same prime
integrals. For upper bounds one can sum the box sieve estimates
before passing to this limit. A reversed anchor need not be a
unit at every sieve prime. Keep the corresponding indicator
in the progression main term before removing it with cost
$O(L^{O(1)}/Y)$ per anchor as in
[the four-factor reversal](FIFTH_ROOT.md#positive-weight-with-at-least-one-small-least-prime).
This gives (4).

### Sharing a loss across marks

Put $\eta=\min(c_m,1)$. Pointwise,
$$
             \min(e,l)\ge \eta j-\binom j2 .                    \tag{5}
$$
For $j=1$ the anchor has at least one mark and $d_i\ge1$.
For $j=2$ use $2\eta-1\le\eta$. The right side is nonpositive
for larger $j$. With $s_2,s_3$ as in
[the factor-list measures](FIFTH_ROOT.md#1-the-factor-lists-and-their-measures)
the mass of $\eta$ is bounded below by
$\int_2^5\min(2-u/3,1)(s_2+s_3)\,du>1.42658$.
Consequently
$$
 \mathcal D\ge 1.42658(0.8045)-3.26721(0.15891)-o(1)
                                  \ge0.6284-o(1).               \tag{6}
$$
Applying the same argument with unit weight gives at least
$0.9227-o(1)$ normalized oriented pairs with a selected mark.

## 3. Count the neighbors with no mark

Let $D$ indicate $Y<P^-(n)\le Y_6$ and let $J$ indicate
$D=1,\ k(n)>0$. We now use the entire marking interval, including
the part above $2/7$. We have
$$
 \boxed{\quad\langle J\rangle\ge1.3400-o(1).\quad}             \tag{7}
$$
Indeed, the lower multiplier through $Y$ is 7.86035 by the
linear sieve with parameter 7. The [sixth-root multipliers](SIMULTANEOUS_FACTORS.md#3-improved-sieve-constants-for-the-anchor-populations)
are 3.20989 and 3.51065, with the exact factor counts on
the anchor as above. Subtraction gives
$\langle D\rangle\ge(7.86035-3.51065)(1.79237)-o(1)$.

For the complementary upper bound on $\langle D-J\rangle$
reverse the orientation. With $D=1$ the absence of a mark
forces every prime factor of $n$ to have exponent in
$I=[1/14,1/5]$ or above $B$, apart from the negligible two-factor
exception in Section 1. Two factors above $B$ are impossible
since $2B+1/14>1$. The density is thus computed from the
following integrals. Put $s=x_1+\cdots+x_r$ and
$d\mu_r=\prod dx_i/x_i$ on $I^r$. First require only
$Y<P^-(n)\le Z$. An upper bound for the mass in units $X/L$ is
$$
 \sum_{r=1}^{13}\left(
   \frac1{r!}\int_{1-s\ge B}\frac{d\mu_r}{1-s}
  +\frac1{(r+1)!}\int_{1-s\in I}\frac{d\mu_r}{1-s}
                  \right).
$$
Use the prime number theorem for the last factor and sum
the reciprocal weights for the others. In the first integral
the large prime is unique, and in the second any of the
$r+1$ small primes can be last. As usual truncate $n$ below
$X/L^K$ for a large fixed $K$ when identifying the last
exponent, then take boundary limits.

Now remove at least the following mass with $P^-(n)>Y_6$,
$$
             \log(5/4)+\tfrac34\log^2(6/5).
$$
The first term uses one small prime in $(1/6,1/5]$ and a
large prime, integrating $dx/(x(1-x))$. The second uses two
such small primes and a large one. There $1/(1-s)\ge3/2$.
The resulting mass is less than 1.97605. With the reversed
upper estimate of Section 2, this proves (7) since
$$
 (7.86035-3.51065)1.79237-3.26721(1.97605)>1.3400 .
$$

### Combine the two estimates on the same starts

Take $\rho=2/5$. For a marked loss $\min(e,l)\ge\eta$.
The following decomposition uses the smaller interval (2)
for the part of the weight above $\rho$,
$$
 \min(e,l)\ge \rho J + (\eta-\rho)_+\,j
        -(1-\rho)\binom j2-(\rho-\eta)_+ D .                    \tag{8}
$$
To check it, first use $\eta J$. Since $1_{j>0}\le J$ and
$j-\binom j2\le1_{j>0}$, the positive difference is
bounded below as displayed. The negative difference can
be charged to all of $D$ because $J\le D$.

The masses of $(\eta-\rho)_+$ and $(\rho-\eta)_+$ are above
0.713159 and below 0.003520 respectively. The upper multiplier
for $D$ is $7.86051-3.20989$. Thus (3), (4), (7) and (8) give
$$
 \begin{split}
 \mathcal D&\ge0.4(1.3400)+0.713159(0.8045)
      -0.6(3.26721)(0.15891)\\
 &\hspace{12mm}-(7.86051-3.20989)(0.003520)-o(1)\\
 &\ge\boxed{0.7818-o(1)} .
 \end{split}                                                   \tag{9}
$$
This strengthens (6). Neither (6) nor (9) is a second credit
against the net score in the next section.

## 4. Upper bound on the signed difference

Return to the [marked and initial counts](SEMIPRIME_PAIRING.md#3-a-sufficient-condition-using-only-composite-neighbors).
Let $F=F_{1/5}(2)+2F_{1/5}(3)$ include prime cofactors
$r\ge p$, and let $C_0$ use the weight $c_m$ through $Y$.
Write $h=\int_2^5(2-u/3)(s_2+s_3)\,du$ and $w=M_2+2M_3$.
With $l_7=14e^{-\gamma}f(7)$, $H_7=14e^{-\gamma}F(7)$
and $K_0=\log(297/2)$, the earlier level-seven calculation
in **both** directions gives
$$
 \begin{aligned}
 l_7 K_0 w-H_7h-o(1)&\le F-C_0\le H_7 K_0 w-l_7 h+o(1),\\
 74.1877-o(1)&\le F-C_0\le74.1907+o(1).
 \end{aligned}                                                 \tag{10}
$$
For the remaining terms restrict both members to be rough
through $Z$. Use the following disjoint populations.

| Symbol | Population |
|---|---|
| $P$ | primes |
| $A$ | semiprimes with least prime at most $X^B$ |
| $U$ | semiprimes with least prime above $X^B$ |
| $T$ | products of three primes |
| $Q$ | products of four primes |

Write $N_{ij}$ for oriented counts in these populations, $N_i$
for their row sums, $G_i$ for row sums weighted by $g_m$,
and $C_i=N_i-G_i$. Write 2 for $A\cup U$ in a subscript.
By construction
$$
 F-E=N_{AA}+N_{UA}+2N_{TA},\qquad C_0-L_0=C_A+C_U+C_T.
$$
Every eligible semiprime has exactly one qualifying least
prime, including a prime square. Expanding $C_A$ and using
$N_{ij}=N_{ji}$ cancels $N_{AA},N_{AU}$ and one copy of
$N_{AT}$. It follows that
$$
 \boxed{\begin{aligned}
 E-L_0&=F-C_0+W,\\
 W&=N_{AP}+N_{AQ}-G_A+C_U+C_T-N_{AT}.
 \end{aligned}}                                                \tag{11}
$$
The disappearance of $N_{AA}$ is exact. Merely forcing more
pairs of two marked semiprimes would not bound (11) without
controlling the entries that change along with them.

Put $H=3.26721$ and $l=2.34734$ from the
[fifth-root bounds](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root).
Write $\tau_X$ for $N_{PP}$ up to the negligible endpoint change.
The following upper bounds hold up to $o(1)$,
$$
 \begin{aligned}
 N_{AP}+\tau_X&\le H,&
 N_{AQ}&\le H(0.014892),\\
 -G_A+C_U=N_U-G_2&\le H(0.02001+0.128767)-l(0.20456),\\
 C_T&\le H(0.40610-0.16120).
 \end{aligned}
$$
The first line reverses the orientation. In the second line the
mass of $U$ is $\log(101/99)<0.02001$. The two parts of the
$g$ moment on **all** semiprimes are bounded separately at the
cube root. The last line uses $1-g\ge0$ on $T$ with the
[earlier integral bounds](SEMIPRIME_PAIRING.md#4-which-signed-correlation-carries-the-change).
Adding gives
$$
 W+\tau_X+N_{AT}\le4.122+o(1),\qquad
 \boxed{E-L_0+\tau_X+N_{AT}\le78.3127+o(1)} .
$$
For comparison dropping $F-E$ by positivity in the original
expression gives only $74.1907+Hh<79.2725$ for the upper
constant. The new estimate still allows $E-L_0>75.591$.

### A smaller sufficient comparison

In (11) the endpoint and four-factor charges are both small.
Define
$$
 \boxed{ V=N_{AP}-N_{AT}-G_2+C_T. }                            \tag{12}
$$
Then $W=V+N_U+N_{AQ}$, and
$0\le W-V\le H(0.02001+0.014892)+o(1)$. Consequently
$$
 \begin{array}{ll}
 \liminf W\le1.4003 &\text{is sufficient for the target},\\
 \liminf W\le1.4033 &\text{is necessary for the target},\\
 \liminf V\le1.2862 &\text{is sufficient for the target}.
 \end{array}
$$
For the last implication,
$74.1907+1.2862+3.26721(0.02001+0.014892)<75.591$.
All three comparisons remain open. The first two show how
little room is left to improve the bound by estimating the
large initial counts alone.

Under the independent product model only, write $M$ for the
total composite mass. The predicted value of $V$ is
$$
 \log(396/101)(1-M_3)+(1+M)(h-M_2)
                      \in(1.28602,1.28614).
$$
Thus the last comparison has very little margin even in the
model. To retain more of the margin, one can work with $W$
and estimate $N_U+N_{AQ}$ jointly with the difference
$N_{AP}-N_{AT}$. The change of pairing in
[Section 6 of the fifth-root note](FIFTH_ROOT.md#a-model-and-a-change-of-pairing)
changes $N_{AP}$ by $1-\log(101/99)$ while fixing $N_{AT},G_2,C_T$.
The endpoint row sum and $N_{AQ}$ are also unchanged. This
explains why the local overlap lower bound has not eliminated
the original obstruction.

The [prime and three-prime comparison](PRIME_TRIPLE.md)
combines $N_{PT}$ and $N_{AT}$ by expanding the prime row.
It gives $V+\tau_X\le 3.68398+o(1)$ and isolates the
contribution of larger divisors on the same $A$ row.

## 5. Verification

[The Lean file](BitstringSieve/CofactorOverlap.lean) checks the
four-mark bound, preservation of the least prime, the local
cancellation identity, the sharing inequality (5), the numerical
implication (6), the row cancellation (11) and the upper bound.
It also states a sufficient test by adding the differences from
the four row bounds. The analytic estimates, the improvement
(9) and the integral enclosures are outside Lean.

[The bounds script](checks/cofactor_overlap_bound.py) uses the
earlier delayed tables at scale $10^{11}$ and spacing $10^{-5}$.
The following details specify the rounding.

* In (3) take complete cells of side $1/28000$. The upper-right
  corner minimizes $s$ and $1/(tb^2)$. Round $s$ down in the
  lower table. This gives $I>0.8045106$. In (4) use the
  lower-left corner and include partial cells in the inner
  reciprocal sum. Round upwards before squaring, giving
  $K<0.158905$.
* For the missing marks in Section 3 partition $I=[1/14,1/5]$
  into cells of width $1/7000$. Upper-bound the reciprocal
  mass of cell $i$ by $1/i$, and round upwards at scale
  $10^8$. Convolution of these arrays bounds the product
  measure for each sum $j$ of left indices. The last exponent
  lies between $(7000-j-r)/7000$ and $(7000-j)/7000$ for
  $r$ small slots. Keep every interval meeting the required
  range and use the smallest allowed denominator. Discarding
  indices above 7000 is safe because subsequent indices are
  nonnegative. Before each convolution the sum of each scaled
  array is checked to be at most $2\cdot10^8$, so even their
  product fits a signed 64-bit integer.
* The same outward rectangle sums as for the
  [previous score](checks/semiprime_pairing_bound.py) give all
  single-row masses. For example $1.5553544<h<1.5553744$ and
  $2.1984650<w<2.1984903$. Bound $\log(297/2)$ and
  $\log(396/101)$ by the positive series for twice the inverse
  hyperbolic tangent after range reduction, including a geometric
  bound on the omitted tail for the upper estimate.

[The direct experiment](checks/cofactor_overlap.py) counts the
marked divisors and the lost neighbors separately on each start.
It checks both positive parts in (1), the regrouping (11) and
$W=V+N_U+N_{AQ}$. Small cases also use trial division. The table
uses finite weights and the finite singular series as in the
previous note.

| $X$ | $E$ | $L_0$ | $\mathcal D$ | $E-L_0$ | $F-C_0$ | $W$ | $V$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 13.252751 | 10.027872 | 5.120087 | 3.224879 | 2.117509 | 1.107370 | 1.092048 |
| $10^7$ | 16.068098 | 4.321031 | 2.171159 | 11.747067 | 10.787351 | 0.959716 | 0.948668 |
| $10^8$ | 21.429942 | 5.598311 | 2.917516 | 15.831631 | 14.869893 | 0.961738 | 0.944214 |

The initial difference is still far from (10) at these sizes.
In fact the smallest cofactor cutoff is $X^{1/1400}$. These
data check the identities and give no evidence that the desired
liminf has been reached.

Run from this directory with Python and NumPy.

~~~sh
python checks/cofactor_overlap_bound.py
python checks/cofactor_overlap.py 1000000 10000000 100000000
~~~
