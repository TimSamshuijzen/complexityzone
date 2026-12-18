# Odd neighbors in the restricted family

At **gap two** I obtain an unconditional evaluation of part of the
Fourier integral for the exact odd count. Its main term exceeds
$0.26158$ in the normalization below. I cannot bound the negative
contribution of the remaining frequencies sufficiently. In
particular the main term by itself gives **no positive lower
bound** on the count.

For [every integer cutoff from ten thousand through one billion](#6-every-integer-cutoff-through-one-billion)
at gap two the smallest observed fraction is $39/109$.
This is a finite exhaustive calculation.

There is an unconditional [positive proportion result for varying gaps](#5-many-gaps-on-the-logarithmic-scale).
For every fixed $\eta>0$, a positive fraction of the even gaps up
to $\eta\log X$ have a positive proportion of odd neighbors in
the restricted family. Both fractions can depend on $\eta$.
Even for a fixed sufficiently large finite set of initial gaps we
get an infinitude result, with a weaker order of magnitude.
None of these quantifiers singles out the gap two.

## 1. Count the desired parity directly

Keep $L=\log X$, $S=2C_2$, $\mathcal N=SX/L^2$ and the
[restricted family](SAME_PARITY.md#2-one-prime-on-the-left-and-three-on-the-right).
Write $J_X(h)$ for the number of pairs divided by $\mathcal N$,
with $m=n+h$, $\sqrt X\le m\le X$, $n>0$, both squarefree, and

* $m$ a product of three primes above $X^{1/6}$,
* $n=pR$ with $p$ prime, $a=\log p/L\in(3/20,1/5)$, and
  every prime of $R$ above $X^{(1-a)/4}$.

Let $O_X(h)$ be the part with $\Omega(n)$ odd. For $1\le h\le L$
and large $X$, $p$ is unique and $1\le\Omega(R)\le3$. Hence
$O_X(h)$ counts **exactly** the cases $R=qr$ with $q<r$ prime.
In the notation of the earlier note $2O_X(2)=J_X+K_X$.

At gap two the needed scale is fixed unconditionally,
$$
 0.0548 < \liminf J_X(2) \le \limsup J_X(2) < 0.953 .          \tag{1}
$$
The lower bound is [the earlier marked lower sieve](SAME_PARITY.md#2-one-prime-on-the-left-and-three-on-the-right).
For the upper bound sieve $R$ with $p$ prescribed and the whole
triple on $m$. Use total level $v=(1+a)/2$ approached from below.
The residual parameter $(v-a)/((1-a)/4)$ equals two. The first
upper-sieve slot has exponent at most $(v-a)/3<a$, so prefixing
$p$ preserves decreasing order. It gives the lower support at
level $v$ by $2a<v$ and the change of parity in the cubic tests.
This is in the well-factorable support with largest slot $a$.
For a direct check of [Pascadi (5.3)](https://arxiv.org/pdf/2505.00653#page=24),
write $t\le1/3+o(1)$ for the exponent of the smallest slot
of $m$. Put $p$ in the second group. The remaining square
tests allow a greedy allocation into groups one and three
of capacities $t$ and $v-a-t$ in exponents. Each new exponent
is at most half the remaining total capacity, so fits in one
of the two groups. The other tests in (5.3) become
$2v-a=1$ and $2v+3a=1+4a\le1.8$. For strict margins reduce
the total level by $4\epsilon$ and take capacities $t-\epsilon$
and $v-a-t-2\epsilon$ before allocating the small initial
sieve factor of exponent $o_\epsilon(1)$ chosen much smaller
than $\epsilon$. Apply the [labelled progression argument](JOINT_COUNTS.md#from-placement-to-a-signed-prime-estimate)
with this smallest slot as convolution variable. The
restriction to a slightly smaller level and the small initial
sieve factor can be handled on compact cells as in the lower
estimate. For upper bounds cover the whole interval by cells,
enlarging the cutoff range in the favorable direction for an
upper bound. Take the cell widths smaller than the placement margin. This gives
$$
 \limsup J_X(2)\le h_3(6)\int_{3/20}^{1/5}\frac{4\,da}{a(1-a)}
             < 4(0.6838)\log(17/12)<0.953 .
$$
Here $h_3$ denotes the [simplex mass](ROUGH_CHANGES.md#3-which-products-must-be-subtracted).
Thus $\liminf O_X(2)>0$ is equivalent to the requested positive
proportion. This equivalence does not require the exact density
of the unsplit family.

## 2. A positive main term and a signed remainder at two

Let $A$ consist of the products $pqr$ on the left, $B$ of
the triples on the right, with individual product ranges
$[\sqrt X-2,X-2]$ and $[\sqrt X,X]$. Let
$F(\alpha)=\sum_{n\in A} e(n\alpha)$ and
$T(\alpha)=\sum_{m\in B} e(m\alpha)$, where $e(t)=\exp(2\pi i t)$.
For $Q=X^\theta$ use the arcs on the circle
$$
 \mathfrak M(Q)=\bigcup_{\substack{d\le Q\\(v,d)=1}}
 \{\,\alpha:|\alpha-v/d|\le Q/(dX)\,\},\qquad
 E_X(\theta)=\frac1{\mathcal N}
   \int_{\mathfrak M(Q)^c} F(\alpha)\overline{T(\alpha)}
                                     e(2\alpha)\,d\alpha .
$$
The arcs are disjoint for $2Q^2<X$, by spacing $1/(dd')$.
The remainder is real by reflection. For every fixed
$2/5\le\theta<3/7$ I get
$$
 \boxed{O_X(2)=M+E_X(\theta)+o(1),\qquad
 M=\log(17/12)\log 3\,h_3(6)>0.26158 .}                         \tag{2}
$$
The factor $\log 3$ comes from $h_2(4)$ on $R$ with **both**
primes above the moving threshold. Prescribing $p$ costs
$da/a$, and scaling the two remaining exponents by $1-a$
gives $1/(1-a)$. There is no choice of which factor to mark.

There are two more versions of (2). Restrict $a<A_0$ and the
least exponent $c$ of $m$ to $c<C_0$. Use the restricted sums
also in $E_X$. The new main term is
$$
 M(A_0,C_0)=\log\left(\frac{17A_0}{3(1-A_0)}\right)\log 3
   \int_{1/6}^{C_0}\log\left(\frac{1-2c}{c}\right)
                         \frac{dc}{c(1-c)} .                    \tag{3}
$$
For the integral prescribe the least prime and use $h_2$ with
the two others above that prime. For lower bounds one can use
the logarithm at $C_0$ and drop the factor $1/(1-c)$.

| $A_0$ | $C_0$ | $\theta$ | Lower bound for $M(A_0,C_0)$ |
| --- | --- | --- | --- |
| $0.16$ | $0.18$ | $0.45$ | $0.00819$ |
| $0.152$ | $0.167$ | $0.458$ | $0.0000473$ |

In particular if $O_X(2)/J_X(2)\to0$ along a sequence, all three
remainders must tend to **minus their own main terms** there.
For (2) a sufficient estimate is
$$
                       \liminf E_X(\theta)\ge -0.26 .            \tag{4}
$$
It would give $\liminf O_X(2)/J_X(2)>0.0016$ by (1).
The smaller tests need a correspondingly smaller negative error.
Dirichlet approximation with denominator limit $\lceil X/Q\rceil$
places each remaining frequency within $Q/(dX)$ of a reduced
fraction with $Q<d\le\lceil X/Q\rceil$. For the last row this
leaves denominator exponents from $0.458$ to $0.542$ up to
rounding. The approximations here can overlap. No summation
of the residual arcs with multiplicity is implicit in (4).

## 3. Evaluation on the arcs

I use the [common denominator method](JOINT_SPECTRUM.md#2-two-counts-for-the-same-level-of-coefficients).
The changes are that there are just three slots on each side,
their lengths vary, and a marked prime can remove a substantial
part of a triple. The following details give the argument for
these ranges.

### Separation and the small denominators

Omit products below $X/L^{20}$. By Parseval and Cauchy–Schwarz
this changes any of the integrals by $o(\mathcal N)$ before
normalization. Put the three prime slots in increasing order
and divide them into intervals of ratio $1+L^{-30}$. Use complete
boxes inside each region. Tuples near an ordering boundary,
a product endpoint or a moving prime cutoff cost
$O(XL^{-30})$ up to harmless logarithmic powers. For example
with two primes fixed a boundary restricts the third to a
bounded number of relative intervals of width $O(L^{-30})$,
choosing a coordinate with nonzero coefficient in the log
inequality. Summing the interval length bound uses
$\sum_{X^{.14}<p\le X}1/p=O(1)$. The integer endpoint errors
cost $O(X^{.86})$ since the remaining pair must have product
$O(X^{.86})$ and bounded multiplicity. This also handles
repeated factors. Parseval again suffices. The resulting
$L^{O(1)}$ boxes have independent slots and product scale
$X L^{-O(1)}$ to $O(X)$.

For $d\le L^K$ apply [the small denominator calculation](FORCED_PRIME.md#3-small-denominators-and-the-main-term).
On $X|\beta|\le L^B$, $\beta=\alpha-v/d$, use Siegel–Walfisz
on the largest prime with the other two fixed. The factor
is $\mu(d)/\varphi(d)$ on each side. The two densities after
replacing the largest prime by its logarithmic integral are
$$
 V(t)=\sum_{p_1,p_2}
 \frac{\mathbf1_{\{t/(p_1p_2)\ \mathrm{allowed}\}}}
      {p_1p_2\log(t/(p_1p_2))}.
$$
Their values on $[2X/L^{20},X-3]$ are uniformly the respective
simplex masses divided by $L$, up to $o(1/L)$. Indeed
$\log t/L=1+o(1)$ there and the two prime harmonic measures
converge on every fixed rectangle. The sloping edges can be
enclosed between fixed meshes of arbitrarily small area, since
all exponents are separated from zero. The same argument
works after translating $t$ by two in the interior. Elsewhere
use $O(1/L)$ and omit the short endpoint strips. The transforms
decay as $O(X L^{O(1)}/(1+X|\beta|))$ by bounded variation
per box. Take $B$ large after $K$. Fourier inversion gives
$\int V_A(t-2)V_B(t)\,dt$ times the series
$\sum_d\mu^2(d)c_d(2)/\varphi(d)^2=S$ up to $o(\mathcal N)$.

Off the centers still with $d\le L^K$, expand in characters.
Use the [Mellin transfer](FORCED_PRIME.md#the-parts-of-these-arcs-outside-their-centers)
through $X^{.51}$ with the smallest slot extracted. Below
height $L^{B/2}$ the kernel is negligible by integration by
parts. Above this height apply the
[twisted prime bound before (32)](https://www.math.mcgill.ca/radziwill/correlations.pdf#page=19)
to the smallest slot, of length at least $X^{.15+o(1)}$.
The remaining pair has length at least $X^{2/3+o(1)}$, so
the ordinary mean value theorem costs at most its squared
length up to log powers. This gives arbitrary logarithmic
saving with sufficiently large $B$.

### Necessary conditions for a large contribution

For $d\asymp D>L^K$ first take limiting exponents to base $X$
with $u=\log D/L$ tending to a positive number, denoted again
by $u$. On one side mark the slots whose prime divides $d$,
with product $g$. Their product is exactly the gcd with $d$.
Write $d=gkv$ where $k$ is the primitive conductor after
expanding on units modulo $d/g$. Put $G=\log_X g$,
$H=\log_X(gv)$. Thus $0\le G\le H\le u$. Fixing $g,v$ and
the assignment leaves only the unit restrictions modulo $gv$
on the remaining slots, in addition to the primitive character.
An unmarked slot of length $N_i=X^{a_i+o(1)}$ contributes
$$
 A_i(\chi,t)=N_i^{-1}\sum_{p\ \mathrm{in\ slot},\ (p,gv)=1}
                                      \chi(p)p^{it}.
$$
Use dyadic size classes $|A_i|=X^{-x_i/2+o(1)}$ at the same
Mellin height and write $s=\sum x_i$. Count items consisting
of the divisor labels, character, and a unit interval of
height meeting the class. Denote the number per denominator
by $X^{r+o(1)}$. Group denominators by both item counts,
with $X^{z+o(1)}$ shared denominators. Primes, heights and
sizes here are grouped as in [the Mellin argument](JOINT_SPECTRUM.md#simultaneous-values-in-mellin-inversion).
Write $s',r',H'$ for the corresponding exponents on the other side.

For a monomial of fixed nonnegative integral powers of the
unmarked slots let $\ell$ be the sum of the $a_i$ with those
multiplicities and $w$ the corresponding sum of the $x_i$.
The bounds on items are
$$
 r\le w+(\theta-H-\ell)^+,\qquad
 z+r\le H+w+(u+\theta-2H-\ell)^+ .                               \tag{5}
$$
Here $b^+=\max(0,b)$. The normalized coefficient squares sum
to $X^{-\ell+o(1)}$ by bounded multiplicity. The height range
is $X^{\theta-u+o(1)}$ by truncation of the smooth Mellin
kernel. The single-modulus mean square uses orthogonality and
the integral bound for distinct indices $i,j$ of size $N$,
$O(N/|i-j|)$. The [hybrid large sieve](https://arxiv.org/pdf/1302.5018#page=8)
over primitive conductors uses $k^2$ in place of $k$.
Fixed $g,v$ determine $d$ from $k$, and summing those labels
costs $X^{H+o(1)}$ globally. On unit intervals the Sobolev
inequality adds only logarithms from the derivative. This
gives (5), including the empty monomial.

Taking all slots once yields $r\le s$ and $z+r\le H+s$.
As in [the two norm bounds](JOINT_SPECTRUM.md#3-what-a-large-pairing-would-require),
the squared norm over a class in numerator and additive
frequency is at most $X^{1+z+r-s-H+o(1)}$. In detail, the
Gauss coefficient is at most $\sqrt k/\varphi(kv)$, the
product length is $O(X/g)$, and Plancherel in the scaled
additive frequency and log variable gives the squared cost
$X^{1-s-H-u+o(1)}$ per item. For several height pieces of
one character combine them in the Mellin input before taking
this norm. Orthogonality in the numerator costs $O(D)$
and there are only $X^{o(1)}$ divisor assignments per $d$.
If there is no power saving, both norm exponents must be one.
Also, summing the numerator of each pair first costs at most
$\sqrt{2d}$ by the Gauss bound at shift **two**. The resulting
exponent is $1+z+r+r'-(s+s'+H+H'+u)/2$. Thus we must have
$$
        z+r=H+s,\qquad z+r'=H'+s',\qquad r+r'\ge u.               \tag{6}
$$
These are necessary for a sequence of blocks with integral
at least $X^{1-o(1)}$ in magnitude. All exponents may be
taken along a convergent subsequence after the logarithmic
subdivisions. Values of a slot below $X^{-100}$ have negligible
cost by direct summation.

### Uniformity when the denominator exponent tends to zero

For clarity, $u\to0$ needs a quantitative variant since there
are logarithmically many boxes. If no fixed $K$ works for a
desired logarithmic saving, take successively $K\to\infty$ and
violating blocks. Then $\log L=o(\log D)$. With $\log D=o(L)$
there are no marks. Measure the loss exponents $x_i,s,H,r,z$
to base $D$ instead, using $H=\log_D v$. Truncate the height
at $X^{.51}$, which leaves an arbitrary power saving in the
kernel tail. In **every** required mean square the product
length is at least $X^{.6+o(1)}$ when using the fourth power
of the smallest slot, and at least $X^{2/3+o(1)}$ for its
complement. Both exceed $D^2X^{.51}$ by a power. The same
holds for the full product. Thus the positive parts in (5)
are zero for these three monomials, and all losses are
$D^{o(1)}$ by the logarithmic coefficient bounds.

One detail in changing bases is that tiny values could now
have unbounded exponents. To avoid any boundedness assumption,
use dyadic sizes down to $X^{-100}$ as before. In the norm
and phase estimates retain the actual logarithms to base $D$
with errors $o(1)$, **without** taking limits. A violating
block forces $z+r=H+s+o(1)$ on each side and $r+r'\ge1-o(1)$.
Apply the global complement bound $z+r\le H+s-x+o(1)$
for smallest-slot loss $x$. This gives $x\le o(1)$ and the
local fourth power gives $r\le4x+o(1)=o(1)$. The same holds
on the other side, a contradiction. This proves that $K$ can
be chosen large enough, once the positive-$u$ alternatives
are excluded.

## 4. Excluding simultaneous concentration

Return to $0<u\le\theta$. On either side choose the shortest
unmarked slot, with length exponent $a_*$ and size loss $x$.
Deleting just that slot from the full monomial in the global
bound (5) and using (6) gives
$$
 x\le (u+\theta-2H-1+G+a_*)^+,\qquad
 r\le jx+(\theta-H-ja_*)^+\quad (j=1,2,3,4).                  \tag{7}
$$
In particular $x=0$ forces $r=0$ by $4a_*\ge0.6$. Suppose
$x>0$. Use $H\ge G$ in the single-slot bound to get
$$
 r\le u+\theta-1+\max(a_*-G,\theta-2G).
$$

* With no marked slot this gives $r\le u+2\theta-1$ since
  $a_*\le1/3$. On the left $a_*\le1/5$, so the square in (7)
  gives the stronger $r\le 2u+3\theta-2$ as $2a_*\le\theta$.
* With one mark, $G\ge.15$ and $2a_*\le1-G$. Thus $a_*-G\le.275$
  and $r\le u+\theta-.725$ throughout $\theta\le.458$.
* With two marks use the empty monomial, $r\le\theta-H$.
  Here $u\ge H\ge1/3$ since the two smallest slots on the
  left sum to at least $.15+.2$ and those on the right to
  at least $1/3$. Three marks cannot fit.

In the full range the two unmarked positive bounds add to
$3u+5\theta-3<u$ by $7\theta<3$. One mark against the larger
of the unmarked bounds gives at most $2u+3\theta-1.725<u$.
Two marks against that unmarked bound give at most
$u+3\theta-4/3<u$. Two sides each with marks also sum to
less than $u$, using $u\ge1/3$ if either has two marks.
A zero count exponent causes no problem since each individual
bound in its applicable range is less than $u$. This contradicts
(6) in all cases.

For the narrower ranges take
$b=\max(3A_0,\theta)$, $c_*=\max(3C_0,\theta)$.
The local **cube** in (7) now gives unmarked bounds
$3u+3\theta-3+b$ and $3u+3\theta-3+c_*$ when $x>0$.
In the two rows $(b,c_*)=(.48,.54),(.458,.501)$ respectively.
The sufficient tests are
$$
 11\theta+b+c_*<6,\qquad
 7\theta+\max(b,c_*)<3.725 .                                   \tag{8}
$$
The first controls two positive unmarked bounds, the second
a single one paired with the one-mark bound. It also gives
$6\theta+\max(b,c_*)<10/3$ since $\theta\ge.4$, enough against
two marks. This exhausts (6) and proves (2) and its two variants.

### How spread out a loss at gap two must be

One further unconditional bound applies **inside** the remainder
in (2). For any $\epsilon>0$ one may discard an arbitrary
measurable subset of the remaining frequencies of measure at
most $X^{-313/480-\epsilon}$ at a normalized cost $o(1)$.
For example one may erase any $X^{167/480-\epsilon}$ intervals
of length $1/X$ after seeing both polynomials. This applies also
to both narrower tests.

Indeed, use the same boxes as in Section 3, with $o(1)$ cost
on any measurable set. Split off the **largest** prime in each
triple, leaving a pair with bounded multiplicity. On the left
the largest exponent is between $(1-a)/2$ and $3(1-a)/4$
up to $o(1)$, hence between $.4$ and $.6375$ in the limit.
The two block lengths are both at least $X^{29/80-o(1)}$.
On the right both are at least $X^{1/3-o(1)}$.

For a box with block lengths $M_1,N_1$, write the bilinear
sum as $U(\alpha)=\sum_{j,l}b_j c_l e(\alpha jl)$ with
bounded coefficients. Cauchy–Schwarz in $j$, extension of
that outer sum to the whole interval and geometric summation
give
$$
 |U|^2\ll M_1 N_1\left(M_1+
     \sum_{1\le r\le 2N_1}\min(M_1,\|r\alpha\|^{-1})\right)
 \ll X^{2+o(1)}\left(\frac1{M_1}+\frac1{N_1}+\frac1d+\frac dX\right).
$$
Here $\|\cdot\|$ denotes distance to the nearest integer and
$d$ is the Dirichlet denominator after (4). In consecutive
blocks of at most $\lfloor d/2\rfloor$ indices the points are
separated by $1/(2d)$ since $|\alpha-v/d|\le1/d^2$. The
reciprocal sum thus costs $O((1+N_1/d)(M_1+d\log d))$.
Since $\theta\ge.4$, the product of the two box bounds is
$X^{2-29/160-1/6+o(1)}=X^{2-167/480+o(1)}$. This proves
the asserted deletion bound after summing boxes and dividing
by $\mathcal N$. The argument puts no sign constraint on the
integral over the frequencies that remain.

## 5. Many gaps on the logarithmic scale

Here is a different result, using no Fourier estimate on
the target count. There are absolute constants $c_1,c_2>0$,
$H_0$ and a fixed integer $k>2$ such that for every sufficiently
large $X$ and integer $H_0\le H\le L$, at least $c_1 H$
different positive even gaps $h\le H$ satisfy **both**
$$
 O_X(h)\ge c_2 (H/L)^{k-2},\qquad
 \frac{O_X(h)}{J_X(h)}\ge c_2 (H/L)^{k-2}.                     \tag{9}
$$
In particular take $H=\lfloor\min(\eta,1)L\rfloor$. For a
fixed sufficiently large $H$ we instead obtain at least one
fixed even gap with $\gg_H X/L^k$ odd pairs along an unbounded
sequence by pigeonholing. The estimate decays relative to
the natural scale as $H/L\to0$.

### A common subset and its distribution

Take a set $D_X$ of triples $pqr$ in $[X/2,3X/4]$ with
$$
       .17<\log_X p<.18,\qquad .24<\log_X q<.25
$$
and $r$ prime. The remaining exponent exceeds $.56$ for
large $X$. Every member can serve in **either** position
in the desired odd pair. The slots are disjoint, and the
prime number theorem gives
$$
 |D_X|\sim \alpha X/(4L),\qquad
 \alpha=\int_{.17}^{.18}\int_{.24}^{.25}
                \frac{da\,db}{ab(1-a-b)}>0.
$$
This small fixed constant suffices. Use the
[product progression estimate (8)](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
for $D_X$ up to $X^{1/2-\epsilon}$. The proof there applies
without repeated slots or any moving prime threshold, splitting
off $p$ in the large sieve. There is also arbitrary logarithmic
saving with a fixed divisor power multiplying the errors summed
up to $X^{1/5}$. Indeed the individual error is $O(X\tau(d)/d)$
by counting integers and bounding the principal term. Apply
Cauchy–Schwarz with one copy of the absolute error on each
side, using the unweighted saving and the ordinary logarithmic
bound for $\sum_{d\le X}\tau(d)^C/d$.

### A uniform weighted count

I give the details of the weight calculation because a
bounded-gap existence theorem alone would not give (9).
Use the [Maynard variational bound, Proposition 4.3](https://arxiv.org/pdf/1311.4600#page=6)
with a large fixed $k$. Take $\delta=1/10$ and a real smooth
function $f$ supported in the interior of
$\{t_i\ge0,\ \sum t_i<1\}$ with
$$
 I=\int f^2>0,\quad
 J_i=\int\left(\int f\,dt_i\right)^2\prod_{j\ne i}dt_j,\quad
                 \alpha\delta\sum_i J_i>2I .                  \tag{10}
$$
All integrals are over nonnegative coordinates. The ratios
are unbounded as $k$ grows. Smooth interior approximation is
legitimate in $L^2$ since integration along a coordinate of
length at most one is a contraction.

Let $F_0(t)=\int_{s_i\ge t_i} f(s)\,ds$ on the orthant and
$R_0=X^\delta$. For a set $T=\{h_1<\cdots<h_k\}\subset[1,H]$
define
$$
 w_T(n)=\left(\sum_{d_i\mid n+h_i}
  \left(\prod_i\mu(d_i)\right)
 F_0\left(\frac{\log d_1}{\log R_0},\ldots,
          \frac{\log d_k}{\log R_0}\right)\right)^2 .
$$
Let $n$ run through $[X/2,3X/4]$, and $j_T(n)$ count positions
in $D_X$. Write
$\mathfrak S(T)=\prod_p(1-\nu_p(T)/p)(1-1/p)^{-k}$ where
$\nu_p(T)$ is the number of distinct residues. Uniformly
for admissible $T$,
$$
 \begin{aligned}
 \sum_n w_T(n)&=\frac{X\,\mathfrak S(T)}{4(\log R_0)^k}(I+o(1)),\\
 \sum_n w_T(n)j_T(n)&=\frac{X\,\mathfrak S(T)}{4(\log R_0)^k}
                            \left(\alpha\delta\sum_i J_i+o(1)\right).
 \end{aligned}                                                  \tag{11}
$$
For arbitrary sets $T,U$ of size $k$, $\ell=|T\cup U|$, we also need
$$
 \sum_n w_T(n)w_U(n)\ll_k \frac{X}{L^\ell}
      \prod_{p\mid\Delta(T\cup U)}(1+C_k/p),\qquad
 \Delta(V)=\prod_{\substack{a,b\in V\\a<b}}(b-a).               \tag{12}
$$
The implied constant can depend on the fixed choice of $f$.

### Proof of the weight formulas

Expand the squares. Each copy has $\prod d_i\le R_0$, so
counting the compatible residue classes in (11) and (12)
costs at most $O(R_0^4 L^{O_k(1)})$ in endpoint errors for
the integer sums. For the summand $n+h_i\in D_X$ its own
two divisors must be one since all its primes exceed $R_0$.
Other divisors prescribe either incompatible conditions or
one class modulo a squarefree $d\le R_0^2$. A nonunit class
at $n+h_i$ is empty because every prime of $d$ is at most
$R_0$. Apply the preceding progression estimate with divisor
multiplicity at most $\tau(d)^{2k}$. Shifting the endpoints
by at most $L$ costs $O(L)$ per configuration. The main
probability on this summand is the uniform probability
conditional on $p\nmid n+h_i$ for each local prime. The mass
outside these probabilities is $|D_X|$.

For completeness extend $F_0$ smoothly to compact support on
$\mathbb R^k$, equal to its defining integral on the orthant,
by cutting off below $-1$ in each coordinate. Use Fourier
inversion of $\exp(\sum t_i)F_0(t)$ on each copy. Each divisor
variable then contributes $d^{-s_j}$ with
$s_j=(1+i\xi_j)/\log R_0$ and a rapidly decreasing transform.
The main probability sum extends to all divisors before this
inversion because $F_0$ vanishes outside its support. The
resulting Euler products converge absolutely for these real
parts and their absolute expansions are bounded by $L^{O_k(1)}$.
Thus restrict $|\xi_j|\le\sqrt L$ with arbitrary logarithmic
saving.

At each distinct shift let $B$ be the set of its copies
(two or four, omitting the tested shift in the second line of
(11)). For primes not dividing the differences the local factor
is
$$
 1+\frac1p\sum_B\left(\prod_{j\in B}(1-p^{-s_j})-1\right)
       +O_k(p^{-2}).
$$
This also holds for the conditional probability since $1/(p-1)$
replaces $1/p$ there. Extract for each $B$ the product
$$
 \prod_{\emptyset\ne A\subseteq B}
      \zeta\left(1+\sum_{j\in A}s_j\right)^{(-1)^{|A|}} .        \tag{13}
$$
The remaining factors are $1+O_k(p^{-2})$ outside the
differences and bounded by $1+C_k/p$ everywhere. At zero
the original factor is $1-\nu_p/p$, or
$(1-\nu_p/p)/(1-1/p)$ for the conditional case, by direct
inclusion-exclusion. Each extracted group contributes $1-1/p$
there locally. This gives the same residual product
$\mathfrak S(T)$ in both lines of (11). The convergence relative
to that product is uniform on the truncated heights for
admissible tuples. For primes dividing $\Delta$ use the
derivative bound $O_k(\log p/p)$ on the remaining local factor,
and $\sum_{p\mid\Delta}\log p=O_k(\log(2H))$. The factors at
zero are bounded away from zero in terms of $k$ by admissibility.
For the other primes use the uniformly summable bound and
continuity at each fixed prime.

Each group (13) costs $(\log R_0)^{-1}$ times at most a
polynomial in the heights by the Laurent expansion at one
and $\sum_{\emptyset\ne A\subseteq B}(-1)^{|A|}=-1$.
This proves (12), also for inadmissible unions. With two copies
the limiting multiplier after multiplying by $\log R_0$ is
$$
           \frac{(1+i\xi_1)(1+i\xi_2)}{2+i\xi_1+i\xi_2}.
$$
Integrate the reciprocal denominator as a decaying exponential
on the positive half-line. The numerator differentiates each
copy in the matching coordinate with a minus sign. Thus the
integral of the product is the squared mixed derivative norm,
giving $I$. If one shift has no divisor variables, its two
coordinates are set to zero with no derivative there, giving
$J_i$ by the definition of $F_0$. Rapid decay justifies
integration against the polynomial bounds. This proves (11).

### From weighted tuples to many different gaps

The product on the right of (12) has bounded mean over
ordered distinct $\ell$-tuples in $[1,H]$. Bound it by the
product of the analogous factors over all pairs. By Hölder
it suffices that $b(d)=\prod_{p\mid d}(1+C_k/p)$ has bounded
mean to each fixed power. This follows by expanding over
squarefree divisors and using $\sum_p O_k(1/p^2)<\infty$.
A given positive difference occurs at most $H$ times among
ordered increasing pairs.

There are $\gg_k H^k$ admissible $T$ for $H$ sufficiently
large, by taking multiples of $\prod_{p\le k}p$. Their
singular series are bounded below by a positive constant
depending on $k$, by bounding the factors for $p>k$ below
by $(1-k/p)(1-1/p)^{-k}$. We may forbid **any** sufficiently
small fixed fraction of the $H$ possible differences and
still retain $\gg_k H^k$ such sets. Indeed each forbidden
difference deletes at most $O_k(H^{k-1})$ sets.

Sum (11) over these retained $T$. Since
$j-1\le(k-1)\mathbf1_{j\ge2}$ for $0\le j\le k$, the total
weight on successful tuples is $\gg X(H/L)^k$. By (12)
$$
 \sum_n\left(\sum_T w_T(n)\right)^2
 \ll X\sum_{\ell=k}^{2k}(H/L)^\ell\ll_k X(H/L)^k .
$$
Cauchy–Schwarz therefore gives $\gg X(H/L)^k$ different $n$
with two hits on some retained tuple. A given pair in $D_X$
can occur for at most $H$ different $n$. There are at most
$H$ possible differences. Some unforbidden gap consequently
has $\gg X H^{k-2}/L^k$ pairs. All such gaps are even.

Finally uniformly for $1\le h\le L$,
$J_X(h)\ll\prod_{p\mid h}(1+C/p)$ for an absolute $C$.
For example upper-sieve $n,n+h$ through $X^{1/50}$ with
Selberg divisors up to $X^{1/4}$. The full denominator product
loses at most a constant on truncation by the expected log
divisor bound $2L/50+O(1)$ as in the
[earlier Selberg argument](ROUGH_CHANGES.md#a-fixed-positive-excess-by-averaging-the-marked-starts).
The local survival is $1-2/p$ except at primes dividing $h$
where it is $1-1/p$. Handle 2 separately and discard
$n<X/L^{20}$ if necessary. Thus by the bounded mean just proved
we can forbid all gaps with $J_X(h)$ above a sufficiently
large fixed constant using half the forbidden fraction.
If fewer than a fixed positive fraction of the remaining
gaps met the absolute bound, forbid those as well. The
unforbidden gap obtained above contradicts this, taking the
constant in the absolute bound sufficiently small. Dividing
by the uniform upper bound and decreasing $c_2$ proves (9).

## 6. Every integer cutoff through one billion

For the fixed gap two a separate computation gives
$$
 \min_{10^4\le X\le10^9,\ X\in\mathbb Z}
       \frac{O_X(2)}{J_X(2)}=\frac{39}{109}.
$$
The first attaining cutoff is $115453$. The counts before
division by $\mathcal N$ are as follows.

| $X$ | Odd | Entire family |
| ---: | ---: | ---: |
| 10,000 | 5 | 12 |
| 100,000 | 41 | 101 |
| 115,453 | 39 | 109 |
| 250,000 | 163 | 395 |
| 1,000,000 | 507 | 1,164 |
| 10,000,000 | 6,289 | 13,700 |
| 100,000,000 | 59,450 | 127,485 |
| 1,000,000,000 | 521,202 | 1,104,431 |

The [sweep](checks/odd_neighbors.cpp) uses an odd smallest-prime
factor table. Every eligible $m$ is odd for these cutoffs.
For each squarefree triple $m$ let $u$ be its least prime.
Require $n=m-2$ to be squarefree with at least two primes and
let $p<q$ be its two smallest. The possible integer $X$ are
exactly the intersection of the tested range with
$$
 \max(m,p^5+1)\le X<
       \min(m^2+1,\lceil\sqrt[3]{p^{20}}\rceil,pq^4,u^6).
$$
Indeed $q$ is the least prime of $R$ and $q^4>X/p$.
A possible $p$ is below $64$, so the cube comparison fits in
128 bits. The test on $pq^4$ is automatic for $q>200$.
We found 1,501,765 nonempty intervals. Add at the start,
subtract at the exclusive end, and check the ratio by cross
multiplication after grouping all changes at the same cutoff.
The counts are constant until the next event. The program
checks positivity throughout. It needs about 1 GiB and a
C++17 compiler with unsigned 128-bit integers. The separate
[Python check](checks/test_odd_neighbors.py) factors the two
integers and also generates the odd left products independently
at the first four tabulated cutoffs.

## 7. What remains and verification

The quantifier in (9) permits any one preassigned gap to be
absent. At two, (4) is a signed problem even though both
Fourier polynomials have nonnegative coefficients. For example
the absolute bound by their separate full-circle norms is of
order $L$ after normalization. A useful next estimate would
control the real part of their product with the phase $e(2\alpha)$
on the remaining denominators, even for the last row of (3).
The [recent shifted multiplicative-function argument](https://arxiv.org/pdf/2612.15815#page=7)
uses an amplifier on prime bands of subpower size. Neither
triple here contains any of those primes. Its large saving on
the amplified part cannot be applied directly to this sample.

The [subsequent estimates](ODD_PHASES.md) address (4) by
retaining a region of the two triples and switching to complete
numerator sums at gap two. They remove both principal projections
and restrict the relative orders of the remaining characters.
A sufficient [signed estimate](ODD_PHASES.md#7-remaining-estimate-and-checks)
on denominators above `X^0.465` remains open.

[OddNeighbors.lean](BitstringSieve/OddNeighbors.lean) checks
24 finite statements including the sign, the ratio implication,
the exponent cases (7)–(8), the local indicator product and
the weighted second-moment implications. The
[arithmetic checks](checks/test_odd_neighbors.py) use outward
logarithms and compare two enumerations of the exact odd pairs.
The analytic number theory and asymptotic statements in this
note are paper arguments for review, outside Lean.
