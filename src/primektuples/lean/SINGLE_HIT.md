# Exactly one prime divisor in the band

In the [original no-hit problem](NO_BAND_HIT.md#1-the-count) the
target $\limsup S_1\le 4.76$ is **open**. After dividing by
the unique hit, the remaining difficulty is a prime or a
semiprime with one factor below the band and one above it.
All other cases together have limsup below $4.442$.
[Section 5](#5-consequences-for-the-original-sample) brings in
some of those semiprimes while keeping the bound below $4.752$.
[Section 6](#6-the-remaining-signed-estimate) isolates the
signed estimate that would suffice for the full count.

The unconditional lower bound on the count with at most one
hit increases from $4.79$ to $5.297$. The counts use the exact
$pqjf$ sample throughout.

## 1. The split

Write $L=\log X$, $b_0=.22/3$ and
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ over primes.
The exponents $A,B,P,Q,J$ of the primes $a,b,p,q,j$ to base $X$
are respectively in

$$
 [.201,.202),\quad [.203,.204),\quad [.205,.206),\quad
 [.230,.240),\quad [.250,.260).
$$

Use the full mesh cells of ratio $1.01$ for $p,q,j$, with left
endpoints $p_0,q_0,j_0$. Let $\mathcal T$ consist of the products
$pqjf$ with $f$ prime in $[.5X,.6X)/(p_0q_0j_0)$. Put

$$
 \begin{aligned}
 Y&=|\mathcal T|\sum_{a,b}\frac1{(a-1)(b-1)},&
 [G]_w&=\frac{L}{\mathfrak S Y}\sum_{a,b,c}
                    \mathbf1_{abc+2\in\mathcal T}G(c),\\
 I(c)&=\mathbf1_{P^-(c)>X^{b_0}},&
 \mathcal B&=\{\ell\text{ prime}: X^{.1929}<\ell\le X^{.2}\}.
 \end{aligned}
$$

Here $P^-$ is the least prime factor. All counts in the table
use $[\,\cdot\,]_w$ and require $I(c)=1$. Set
$n=\#\{\ell\in\mathcal B:\ell\mid c\}$ and $k=\Omega(c)$, counting
multiplicity only in $k$. For $n=1$ write $d=c/\ell$ for the
quotient by the unique hit. Let $S_1=S_1(\mathcal B)$.

| Count | Condition | Bound |
|---|---|---:|
| $Z$ | $n=0$ | full positive lower bound open |
| $S$ | $n=1$, $\Omega(d)\ge3$ | $\limsup S<4.393$ |
| $B_+$ | $n=1$, $d$ a product of two primes above $X^{.2}$ | $\limsup B_+<.049$ |
| $H$ | $n=1$, $d$ prime or a product of two primes with the smaller $\le X^{.1929}$ | $\limsup H\le .318$ would suffice |
| $R_3$ | $n\ge2$, $k=3$ | $\limsup R_3<.763$ |
| $R_4$ | $n\ge2$, $k=4$ | $\limsup R_4<.169$ |

Indeed $c\asymp X^C$, $C=1-A-B\in[.594,.596]$ and $c<X^C$.
Repeated prime factors of a rough $c$ cost $o(1)$ in these
units. The number of $m=abc\le X$ with a prime square divisor
above the roughness cutoff (prime $>X^{b_0}$) is
$O(X^{1-b_0})$, and the multiplicity at each $m$ is $X^{o(1)}$.
Here $Y\asymp X/L$. The same square estimate applies on ordinary
$c$ intervals. We can therefore work with squarefree $c$.

Two hits have product at most $X^{.4}$, so at least one
further factor is required. At most two more factors fit since
$2(.1929)+3b_0>.596$. Three hits exhaust $c$. One hit leaves $d$ of exponent at least $.394+o(1)$.
A semiprime $d$ with no second hit either has both primes above
the band or has one prime below and the other of exponent at least
$.2011+o(1)$. Thus, to within $o(1)$,

$$
 S_1=S+B_++H,\qquad [I]_w=Z+S_1+R_3+R_4. \tag{1}
$$

The main improvement for $S$ comes from combining two observations.

* When $k\ge4$ and $n\ge1$, the least prime of $c$ is at most
  $X^{.135}$ since $.1929+3(.135)>.596$. This gives a stronger
  distribution estimate on switching the roles of $abc$ and $pqjf$.
* On the same set, a second hit forces $k=4$ and $n=2$. Hence
  the following subtraction is nonnegative pointwise,

$$
 \mathbf1_{n=1,\ k\ge4} =
    n\mathbf1_{k\ge4} - 2\binom n2\mathbf1_{k=4}. \tag{2}
$$

Apply the upper sieve once to the indicator on the left. Evaluate
the difference on the right in the resulting ordinary intervals.
Subtracting upper estimates for the two terms separately would
give no such inequality.

## 2. A stronger upper comparison with a short prime

For an interval $\mathcal I$ of location and length comparable
to $X^C$, measure ordinary counts by
$L\sum_{c\in\mathcal I}G(c)/|\mathcal I|$. Suppose this has
a uniform upper bound $M(C)+o(1)$ for a continuous nonnegative
$M$ and $G$ is one of the two indicators for $S,R_4$, including
roughness. Then

$$
 \limsup [G]_w \le 92.7\,\mathbb E_{A,B} M(1-A-B). \tag{3}
$$

The exponents $A,B$ are independent with probability laws
proportional to $dA/A,dB/B$. For $B_+,R_3,H$ we use the
[earlier comparison](FACTOR_CONTRAST.md#5-counting-the-recovered-part-in-the-comparison)
with $276.5$ in place of $92.7$. Its ordinary interval weights
also give these same laws since the $a,b$ dependence is $1/(ab)$.

### The sieve in the reverse direction

As in the [two-prime comparison](BAND_CORRELATION.md#4-a-majorant-keeping-two-primes-on-the-product-side),
subdivide mesh cells for $p,q$ at fixed small relative precision
$\epsilon$. For each pair of subcells use a common interval
$T$ enclosing $[.5X,.606X)pq/(p_0q_0)$. Its length is
$(.106+O(\epsilon))Xpq/(p_0q_0)$ uniformly. On the exact sample
$t=abc+2$ lies in $T$, is divisible by $pq$ and has no prime
factor through $X^{.07}$. We keep $pq\mid t$ and upper sieve
$t$ through this cutoff, summing over the primes in the subcells.
This relaxation is used only for the upper estimate.

With $\bar P,\bar Q$ the upper exponents on the subcells choose
a sufficiently small fixed $\delta>0$ and use level $X^K$ where

$$
 K=.5-\bar P-\bar Q/2-\delta,\qquad .17<K<.18.
$$

Put $m=abc$. For an odd squarefree sieve divisor $s$ the
progression $m\equiv-2\bmod pqs$ has coprime main term with
factor $\mathbf1_{(m,pq)=1}/(\varphi(pq)\varphi(s))$, since
all factors of $m$ exceed $X^{.07}$. At $s=1$ the main mass is

$$
 \sum_{p,q}\sum_{a,b,c:\,m+2\in T}
        G(c)\frac{\mathbf1_{(m,pq)=1}}{\varphi(pq)} .
$$

We justify the replacement in the signed sieve remainder below,
with a harmless enlargement from marking a least prime. Since
$t$ is odd, the sieve density is zero at 2 and $1/(r-1)$ for
odd primes $r$ in range. The product is asymptotic to
$\mathfrak S e^{-\gamma}/(.07L)$. Apply the upper
[Iwaniec linear sieve in Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30)
with $2<K/.07<3$. The multiplier on the main mass is
$2\mathfrak S/(KL)$ up to arbitrary fixed relative precision
as $X$ tends to infinity. We may now drop the coprimality with
$pq$ for an upper bound and use $\varphi(pq)\sim pq$.

### Why the larger level works

Mark a least prime $r$ of $c$ in a dyadic block $[R,2R)$,
intersected with $(X^{b_0},X^{.135}]$. In $c=ry$ require all
primes of $y$ to be at least $R$ and above $X^{b_0}$.
This counts every required $c$ at least once. In both tests,
$r$ lies below the band, so the remaining restrictions are on
$y$ alone. Use $\Omega(c)=1+\Omega(y)$ even on squares.

The possible excess in the ordinary interval main term is
$o(|\mathcal I|/L)$, uniformly. A repeated mark requires two
prime factors of exponents differing by $O(1/L)$. For clarity,
fix $k$ and count ordered prime products with that pair first.
There are at least four factors. Leave a different factor to the
end and count it by the prime number theorem, giving an upper
bound $O(|\mathcal I|/(L\prod_{i<k}r_i))$ when the last factor
can exceed $X^{b_0}$. The reciprocal sums over all earlier
factors are bounded, and restricting the second to within a
factor two of the first gives $O(1/L)$ by the prime number
theorem. The number of factors and choices of the pair are
bounded. The excess is estimated *after* distribution.

For the marked sequence use the convolution $m=r\cdot aby$.
The prime interval on $r$ has the required
[Siegel–Walfisz property](HIT_SPLITS.md#2-why-the-short-factor-matters).
The coefficient at $aby$ is bounded by an absolute constant
since all its factors are rough. Separate the interval $T-2$
by subdivision of the two variables at relative precision
$L^{-D}$ for any sufficiently large fixed $D$. As in the
[earlier boundary estimate](BAND_CORRELATION.md#why-the-distribution-theorem-applies),
the strips have length $O(X/L^D)$, with total weights per
integer bounded by divisor powers of $m,m+2$ and powers of $L$.
Divisor moments and Cauchy–Schwarz give arbitrary logarithmic
saving by taking $D$ large. This leaves independent coefficients.

Take $U=\log_X R$ and $h=U-\delta/2$, so $0<h<K$.
For each well-factorable component split $s=uv$ at levels
$X^h,X^{K-h}$. Use
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20)
with residue $-2$, short variable $r$ and the three modulus factors

$$
 u,\qquad q,\qquad pv.
$$

Indeed $p$ can be recovered uniquely from $pv$ since $v<X^{.18}$
and $p>X^{.20}$. The three required inequalities in exponent
notation have fixed margins,

$$
 \begin{aligned}
 h&<U,\\
 2U+\bar Q+2(\bar P+K-h)&=1-\delta,\\
 2U+5\bar Q+2(\bar P+K-h)&\le1.96-\delta.
 \end{aligned}
$$

Constant factors from dyadic subdivision are absorbed in the
margins. The prime $r$ exceeds the roughness threshold in the
proposition. Divide bounded coefficients by their bounds first.
Restrict $u,v$ separately to squarefree products of odd sieve
primes, then impose $(u,v)=1$ by Möbius inversion as in the
[forward sieve](NO_BAND_HIT.md#2-first-sieve-the-cofactor-with-the-exact-factorization).
For a common divisor $l\le L^{J_0}$ the two restrictions $l\mid u$,
$l\mid v$ are independent. For larger $l$, both the progression
and its main term are bounded by $O(XL^{O(1)}/(pquv))$ per tuple
of modulus factors, since $pquv<X^{.626}$ and the convolution
is bounded. Summing costs $O(XL^{O(1)}\sum_{l>L^{J_0}}l^{-2})$.
Choose $J_0$ sufficiently large. All subdivisions and the small
common divisors cost only powers of $L$, absorbed by the arbitrary
logarithmic saving for fixed sieve precision and fixed $\delta$.
This proves the required signed estimate.

### Normalization

Inserting the ordinary estimate on $(T-2)/(ab)$ gives (3) with
limiting factor at most

$$
 \frac{1.06}{\kappa}
 \frac{\mathbb E[2/(.5-P-Q/2)]}
      {\log(26/25)\mathbb E[1/(1-P-Q-J)]},
 \qquad \kappa=.01/\log(1.01). \tag{4}
$$

Indeed $|T|/(pq)$ contributes $.106X/(p_0q_0)$ in the limit,
while counting $f$ in the denominator contributes
$.1X/((1-P-Q-J)Lp_0q_0j_0)$. There are two mesh factors in
the numerator and three in the denominator. The expectations
use independent reciprocal densities for $P,Q,J$. This is the
[mesh calculation](BAND_CORRELATION.md#5-comparing-the-main-masses)
with the new level. The same calculation gives $\kappa>1.0049$,
$\log(26/25)>2/51$ and a denominator expectation above $1/.30471$.

Replacing the decreasing $P,Q$ densities by uniform densities
increases the numerator. For uniform exponents,
$z=.5-P-Q/2$ has mean $\mu=.177$, minimum $.174$ and variance
$(.001^2+.005^2)/12$. Use
$1/z=1/\mu-(z-\mu)/\mu^2+(z-\mu)^2/(\mu^2 z)$.
The resulting bound on (4) is below $92.619$. We may take
all fixed errors small enough for (3), taking the limsup
before shrinking the margins. No result uniform in $p,q$
individually is used.

## 3. Evaluating the subtraction

Take independent band exponents $E,F$ with probability density
$1/(gE)$ on $(.1929,.2]$, where $g=\log(.2/.1929)$, independent
of $A,B$. Put

$$
 D=C-E\in[.394,.4031],\qquad z=C-E-F\in[.194,.2102].
$$

For ordinary intervals define the densities in units of $1/L$ by

$$
 u(D)=\frac{\omega(D/b_0)}{b_0},\qquad
 v(D)=\frac{1+\log(D/b_0-1)}D,\qquad
 w(z)=\frac{\log(z/b_0-1)}z .
$$

Here $\omega$ is Buchstab's function. The three densities count
rough integers, rough primes or semiprimes, and rough semiprimes,
respectively, in the indicated exponent ranges. For the first use
[the rough count](FACTOR_CONTRAST.md#uniform-rough-counts).
For semiprimes of exponent $x$, sum over the smaller prime
of exponent $t$. The integral from $b_0$ to $x/2$ of
$dt/(t(x-t))$ gives $\log(x/b_0-1)/x$. A prime adds $1/x$.
All the prime sums here follow by partial summation and the prime
number theorem on comparable intervals. Limits at moving exponent
boundaries follow by removing strips of width $\eta$, whose
integrals are $O(\eta)$, then letting $\eta$ decrease to zero.
All denominator exponents are bounded away from zero.

First tag a band prime and require $k\ge4$. Removing it leaves a
rough integer with at least three factors, of density $u-v$.
For a pair of hits with $k=4$ the remaining product is a rough
semiprime. In (2) the 2 cancels the unordered pair factor $1/2$.
Consequently (3) gives

$$
 \begin{aligned}
 \limsup S&\le92.7\left(g\mathbb E[u(D)-v(D)]-g^2\mathbb E w(z)\right),\\
 \limsup R_4&\le92.7\,g^2\mathbb E w(z)/2. \tag{5}
 \end{aligned}
$$

The first line uses the absence of a second hit. In particular
the lower estimate for $\mathbb E w$ is only needed in ordinary
intervals. There is no assumption that two hits have a positive
lower density on the exact sample.

### Numerical bounds

The mean on $[l,r]$ for the reciprocal distribution is
$(r-l)/\log(r/l)$. Thus

$$
 \begin{gathered}
 .03614<g<.03615,\qquad .19642<\mathbb E E<.19645,\\
 .595<\mathbb E C<.59501,\quad
 \mathbb E D<.39859,\quad .2021<\mathbb E z<.20217 .
 \end{gathered}
$$

The function $v$ is decreasing and convex on the indicated
$D$ interval, while $w$ is increasing and concave on the $z$
interval. Indeed for $f(x)=(a+\log(x/b_0-1))/x$ put
$y=x/(x-b_0)$. Then $x^2f'=y-xf$ and $x^3 f''=2xf-2y-y^2$.
The signs follow at the left endpoint for $v$ and right endpoint
for $w$, using that $y$ decreases and $xf$ increases. Hence
by Jensen's inequality and the chord lower bound for $w$,

$$
 \begin{aligned}
 \mathbb E v&\ge v(.39859)>6.246,\\
 \mathbb E w&>2.567+.401\,\frac{.2021-.194}{.2102-.194}>2.767,\\
 \mathbb E w&\le w(.20217)<2.788 .
 \end{aligned}
$$

The chord uses $w(.194)>2.567$ and $w(.2102)>2.968$.

For $5\le x\le6$ we use $\omega(x)<.5615$. Here is an
integer certificate for this bound. Take $N=30000$ and
$T_0=10^{11}$. For $N\le j\le6N$ compute

$$
 U_j=\left\lceil\frac{NT_0+\sum_{i=N}^{j-N-1}U_i}{j}\right\rceil
       +\mathbf1_{j\ge2N}\left\lceil\frac{T_0}{2N}\right\rceil .
$$

The sum is empty up to $2N$. Inductively $U_j/T_0$ bounds
$\omega$ on $[j/N,(j+1)/N]$. Up to 2 use $\omega(x)=1/x$.
Thereafter use $x\omega(x)=1+\int_1^{x-1}\omega(t)\,dt$ at
the left endpoint. Since $0\le\omega\le1$ by the recurrence,
$|\omega'|\le1/2$ for $x>2$, explaining the last term.
The largest bound for $5N\le j\le6N$ is $.56148833848$.
Here $5<D/b_0<6$. Substituting into (5) gives

$$
 \begin{aligned}
 \limsup S&\le92.7\big(.03615(.5615/b_0-6.246)-.03614^2(2.767)\big)
      <4.393,\\
 \limsup R_4&\le92.7(.03615)^2(2.788)/2<.169 .
 \end{aligned} \tag{6}
$$

Before the subtraction, the corresponding numerical upper
estimate for the tagged count is $4.72780$ rounded upwards.

## 4. Two small regions in the three-factor case

For $R_3$ tag an unordered pair of band primes. If the third
prime lies in the band there are three choices of pair, so give
each weight $1/3$. Otherwise give the pair weight one. Its
ordinary density factor is $1/(3z)$ when $z\le.2$ and $1/z$
otherwise, since $z\ge.194>.1929$. The second is bounded by 5,
the first by $1/(3(.194))$. The corner
$E+F\ge C-.2$ is a right triangle of leg $.6-C$ lying within
the band square. Its unordered reciprocal measure is at least
$(.6-C)^2/(4(.2)^2)$. Averaging, Jensen gives a lower bound
of $.00499^2/(4(.2)^2)$. Thus

$$
 \limsup R_3\le276.5\left(\frac{5(.03615)^2}{2}
    -\left(5-\frac1{3(.194)}\right)\frac{.00499^2}{4(.2)^2}\right)<.763 .
 \tag{7}
$$

For $B_+$ write the residual prime exponents as $U\le V$.
Their sum is $C-E$ in the limit. Both exceed $.2$, so
$.1929<E<C-.4$ and $.2<U\le(C-E)/2$. The limiting ordinary
integral of $dE\,dU/(EUV)$ is at most

$$
 \frac{(C-.5929)^2}{4(.1929)(.2)^2}.
$$

Indeed the integrand is bounded by $1/(.1929(.2)^2)$ and the
area is the integral of $(C-E-.4)/2$. A chord upper bound
for the square on $[.594,.596]$ and $\mathbb E C<.59501$ yield

$$
 \limsup B_+ \le 276.5
 \frac{.505(.0031)^2+.495(.0011)^2}{4(.1929)(.2)^2}<.049 .
 \tag{8}
$$

This region is small precisely because a prime in the band
cannot be used for either of the two remaining factors.

## 5. Consequences for the original sample

We first refine the rough count. Use both halves of the
[forward linear sieve](NO_BAND_HIT.md#2-first-sieve-the-cofactor-with-the-exact-factorization)
on fine exponent rectangles for $A,P$. Take the level exponent
just below $.625-\bar A-\bar P$ and let the margins tend to zero
after the limits in $X$. For upper bounds assign full $p$ mesh
cells by their left endpoints and allow the resulting
$O(1/L)$ enlargement within the fixed margins. For lower bounds
one can discard the boundary cells. On refining the rectangles
the lower and upper functions at $d_* = .625-A-P$ are

$$
 2\log(d_*/b_0-1)/d_*,\qquad 2/d_*,
 \qquad .217\le d_*\le .219.
$$

Here $2<d_*/b_0<3$. The lower function is increasing and concave
by the derivative calculation for $w$, and the upper function is
decreasing and convex. The [limiting mass in $A,P$](NO_BAND_HIT.md#4-integrating-the-rectangles-and-exchanging-the-two-primes)
dominates $.92$ times uniform probability. Average the chords
for this part, with equal endpoint weights, and use the worse
endpoint $.217$ for the remaining $.08$. This gives

$$
 \begin{aligned}
 \liminf [I]_w&\ge .54(6.1979)+.46(6.2675)>6.229,\\
 \limsup [I]_w&\le .54(9.2166)+.46(9.1325)<9.178 .
 \end{aligned}
$$

Combining (1), (6), (7) and (8) gives the unconditional estimates

$$
 \boxed{\begin{gathered}
 \limsup S_1<9.178,\qquad \limsup (S_1-H)<4.442,\\
 \liminf(Z+S_1)>5.297,\qquad \liminf(Z+H)>.855 .
 \end{gathered}} \tag{9}
$$

Thus $\limsup H\le.318$ suffices for $\limsup S_1<4.76$,
which in turn would imply $\liminf Z>.537$. Even a bound
$\limsup H\le.854$ would give $\liminf Z>.001$ on its own.

### How much more fits below 4.76?

We can include a further part of $H$ unconditionally. For the
semiprime case let $s$ be its smaller prime and define $H_0$
by the extra restriction

$$
 \log_X s\le t(E)=\max\{.0755,(.42-E)/3\}.
$$

The second entry is the [earlier cutoff depending on the hit](FACTOR_CONTRAST.md#4-a-larger-region-with-a-guaranteed-contribution).
Thus this includes every semiprime residual in $H$ that fails
the earlier roughness test at that cutoff. Now $s$ itself is
the unique short prime, since the other prime has exponent
at least $.394-.0757+o(1)$. The proof of (3) works with $r=s$.
To separate the variable endpoint, partition $E$ into fixed
blocks and use the maximum of $t$ on each block. This leaves an
independent prime interval on $s$ and a condition on the product
of the other two primes. Refine the partition after the limsup.
There is no multiple marking here.

The ordinary integral for this case is bounded above by

$$
 \int_{.1929}^{.2}\frac{dE}{E}
   \int_{b_0}^{t(E)}\frac{du}{u(C-E-u)}
 \ \le\
 \frac{.03615(.0755-b_0)+.0006(.0002)/(2(.1929))}
      {b_0(.394-b_0)}.
$$

Indeed $u(.394-u)$ increases in this range. The excess of
$t(E)$ over $.0755$ is a triangle of height $.0002$ ending
at $E=.1935$. Multiplying by $92.7$ gives a bound below $.310$.
Consequently

$$
 \boxed{\limsup (S+B_++H_0)<4.752.}
$$

The only omitted quotients are primes and semiprimes with
$X^{t(E)}<s\le X^{.1929}$. This estimate has little room left
for them. For the full target it is preferable to bound $H$
as one signed count, without paying the $.310$ separately.

## 6. The remaining signed estimate

Write $G_H$ for the indicator defining $H$ including roughness.
Use the [comparison with $p,q$ retained](FACTOR_CONTRAST.md#1-keeping-the-two-prescribed-primes)
with $\rho=Y_W/Y$, $J_i$ the exact test for the two primes $j,f$
and the original mesh at position $i=(a,b,c,p,q)$. Then

$$
 M_H=\rho^{-1}[G_H]_W,\qquad
 H-M_H=[(J_i-\rho^{-1})G_H]_W=\Delta(G_H).
$$

For this remaining test one can dispense with a separate
exclusion condition entirely. Up to negligible squares, write

$$
 c=\ell s r,\qquad \ell\in\mathcal B,\qquad
 s=1\ \text{or a prime in } (X^{b_0},X^{.1929}],\qquad r\text{ prime}.
$$

The size of $c$ forces $r>X^{.2}$ for sufficiently large $X$.
This representation is unique. The ordinary density for the
quotient by $\ell$ is

$$
 \frac1D+\int_{b_0}^{.1929}\frac{du}{u(D-u)}
 =\frac{1+\log\!\left(\frac{.1929(D-b_0)}{b_0(D-.1929)}\right)}D .
$$

It decreases with $D$, so using $D\ge.394$ and $g<.03615$
gives $\limsup M_H<.224$ by the ordinary interval formula
for $[G_H]_W/\rho$. In particular

$$
 \begin{aligned}
 \limsup\Delta(G_H)\le .094&\quad\Longrightarrow\quad\limsup S_1<4.76,\\
 \limsup\Delta(G_H)\le .630&\quad\Longrightarrow\quad\liminf Z>.001 .
 \end{aligned} \tag{10}
$$

The [forced prime analysis](FORCED_PRIME.md) proves the $.094$
bound for a restricted range of $s$ and evaluates the rational
arcs through denominator $X^{1/3-\eta}$ for the full count.
Neither premise in (10) has been proved for the full count. The comparison mean
alone gives no small upper bound for the signed difference.
For example $s=1$ allows all prime factors of $abc$ to exceed
$X^{.1929}$. The short factor used in Section 2 need not exist.
Even using $\ell$ as the convolution variable with the same
modulus allocation fails, since its exponent exceeds the entire
sieve level $K$ and $2(.1929)+.23+2(.205)>1$.
The remaining estimate concerns how often $t/(pq)$ factors as
the prescribed $jf$ on these particular prime products.

## 7. Verification

[SingleHit.lean](BitstringSieve/SingleHit.lean) proves the finite
factor budget and short-factor criterion, (2), the pair weights,
the subtraction rule, the exponent split and the rational
comparisons. The transfer and contrast theorems make their
numerical hypotheses explicit. The analytic distribution
estimates, prime sums and limits are paper arguments.

[The independent checks](checks/test_single_hit.py) implement
the integer recurrence, bound every logarithm by rational
series bounds and check the numerical inequalities. Run
`lake build` and `python3 -B checks/test_single_hit.py` here.

At $X=10^{20}$, $a=10501$, $b=11617$, the checks also verify
primality, the mesh, $abc+2=pqjf$ and the counts in these
examples. They illustrate the partition only.

| $p$ | $q$ | $j$ | $f$ | Factorization of $c$ | Class |
|---:|---:|---:|---:|---|---|
| 12611 | 40961 | 130201 | 760183 | $31\cdot643\cdot2609\cdot8059$ | $S$ |
| 12619 | 45979 | 111667 | 880027 | $31\cdot8353\cdot1804997$ | $H_0$ |
| 12601 | 41189 | 102679 | 1100381 | $9907\cdot48522611$ | $H$, prime quotient |
| 12601 | 41203 | 115783 | 926851 | $107\cdot7507\cdot568609$ | $H\setminus H_0$, semiprime quotient |
| 12671 | 58043 | 148781 | 478871 | $73\cdot97\cdot7433\cdot8161$ | $R_4$ |

In the last row the two tags are exactly canceled by twice
the one unordered pair in (2).
