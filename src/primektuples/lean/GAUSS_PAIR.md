# Pairing the two character expansions at shift two

The [forced prime argument](FORCED_PRIME.md#2-a-frequency-reduction-for-the-full-count)
evaluated the rational arcs through $X^{1/3-\eta}$.
Here we extend the cutoff to **$X^{.445}$**, increasing both the
denominators and the widths of the arcs. The shift stays equal
to two. All prime conditions in $ab\ell s r+2=pqjf$ are retained.

The key is to use two different bounds for the same matrix of
Gauss sums. Orthogonality controls the many small coefficients
together. For the large coefficients we keep the shift phase
inside the sum over reduced numerators and use a bound for each
matrix entry. The prime product on the $pqjf$ side gives a
moment of order strictly less than two that makes both estimates
effective.

The new complementary integral still requires a pointwise upper
bound. **The $.094$ target for the full count remains open.**

The [subsequent common-denominator argument](JOINT_SPECTRUM.md)
extends the cutoff to $X^{39/80}$ for all boxes and treats
two ranges of primitive conductors at $d\asymp\sqrt X$.

## 1. Statement

Use the [boxes, transforms and normalization](FORCED_PRIME.md#1-the-count-and-its-comparison-mean)
from the preceding calculation. In brief $F(\alpha)$ counts
products $m=ab\ell s r$ with phase $e(\alpha m)$, and
$T(\alpha)$ counts products $t=pqjf$ with phase $e(\alpha t)$,
where $e(x)=\exp(2\pi i x)$. The variables are prime except for
the extra option $s=1$. The exponents of $a,b,\ell$ lie in
$[.201,.202),[.203,.204),(.1929,.2]$, respectively. For prime
$s$ use $(11/150,.1929]$ and for the forced prime $r$ use
$(.2,.404]$. Use the same retained dyadic boxes on the $m$ side,
so $m\asymp X$. On the other side the exponents of $p,q,j$
lie respectively in $[.205,.206),[.230,.240),[.250,.260)$.
Retain the full $1.01$ mesh cells with left endpoints $p_0,q_0,j_0$
and require

$$
 \frac{.5X}{p_0q_0j_0}\le f<\frac{.6X}{p_0q_0j_0}.
$$

Within any one box the factors vary independently and
$f\gg X^{.294}$. The number of boxes is a fixed power of
$L=\log X$ at most. Each integer has bounded multiplicity.

Put $P=X^\theta$, $\theta=.445$, and let $\mathfrak A(P)$
be the union over reduced fractions $a'/d$ with $1\le d\le P$
of $|\alpha-a'/d|\le P/(dX)$ on the circle. These intervals are
disjoint since $2P^2<X$ for large $X$. Set
$\mathfrak m(P)=(\mathbb R/\mathbb Z)\setminus\mathfrak A(P)$.
With the original $\lambda=L/(\mathfrak S Y)\asymp L^2/X$,
the result is

$$
 \boxed{\Delta(G_H)=
 \lambda\int_{\mathfrak m(P)}
     F(\alpha)\overline{T(\alpha)}e(2\alpha)\,d\alpha+o(1).}
 \tag{1}
$$

Indeed $m-t+2=0$ is the required equation. The full integral
times $\lambda$ is $H_2$, and the integral on $\mathfrak A(P)$
times $\lambda$ will equal $M_H+o(1)$, where $M_H$ is the
original comparison mean. By [the calculation of that mean](FORCED_PRIME.md#1-the-count-and-its-comparison-mean)
its limit is strictly between $.2199$ and $.2201$.

The proof below works also at any even shift $h$ with
$|h|\le X^{1-\epsilon}$ and $(h,d)\le 2$ for all $d\le P$.
No averaging in $h$ is used in (1).

### Small denominators

For $d\le L^K$, with $K$ sufficiently large and fixed, use the
[small-denominator argument](FORCED_PRIME.md#3-small-denominators-and-the-main-term).
On $X|\alpha-a'/d|\le L^B$ the main term is unchanged.
Outside these centers the Mellin cutoff there may be taken to
be $X^{.46}$, which exceeds $P$ by a power of $X$. It is smaller
than the lengths of both remaining products after taking out
$r$ or $f$, at least a constant times $X^{.596}$ in each case.
Thus the same twisted prime estimate and mean square give
arbitrary logarithmic saving. It remains to show that the
other arcs have total signed integral $o(X/L^2)$.

## 2. Two bounds with the phase intact

Take $D\le d<2D$ in $L^K<d\le P$, truncating blocks at
endpoints, with $L^K\le D\le P$. Write
$u=\log_X D$, $V=P/D\ge1$ and $\beta=\alpha-a'/d$.
Use $d^\xi$ losses for divisor counts, for arbitrary fixed
$\xi>0$. Powers of $L$ can change from line to line.

For one box of $T$, fix the prime factors of $t$ dividing $d$.
They are distinct, so their product $g$ is $(t,d)$. The same
procedure will be used for $F$ only when $D\le X^{.1}$, where
the sole possible such factor is $s$. In these applications
a fixed $g$ determines the removed factors from disjoint ranges.
We include $g=1$. The remaining product $n$ has size $\asymp X/g$.
Expand $e(a'n/(d/g))$ in characters on the units. For a character
induced by a primitive character $\chi$ of conductor $k$, put
$d=gkv$. Its dependence on $a'$ is a character $\chi^*(a')$
lifted to the units modulo $d$, with possible conjugation.
Its scalar Gauss coefficient $c_\chi$ satisfies

$$
 |c_\chi|\le\frac{\sqrt k}{\varphi(kv)}
 \ll L^{O(1)}\frac1{v\sqrt k}
 =L^{O(1)}d^{-1/2}\sqrt{g/v}.
$$

This follows from the [induced Gauss sum formula](FORCED_PRIME.md#character-expansion-including-common-factors).
Write the associated sum as
$B_\chi(\beta)=\sum_n b_n\chi(n)e(\beta gn)$, with multiplicity
in $b_n$. Primes in $n$ must be coprime to $gv$ and $\chi$ already
imposes coprimality to $k$. Thus after fixing $g,v$ all prime
intervals and coefficient restrictions are independent of $k$.
Put

$$
 b_\chi=\frac g{\sqrt X}
      \|B_\chi\|_{L^2(|\beta|\le P/(dX))}.
$$

For fixed $d,g,v$ the lifted primitive characters are distinct.
For any subcollection $\mathcal C$ the exact norm identity is

$$
 \sum_{a'\bmod d}^{*}\left|\sum_{\chi\in\mathcal C}
      c_\chi B_\chi(\beta)\chi^*(a')\right|^2
   =\varphi(d)\sum_{\chi\in\mathcal C}|c_\chi B_\chi(\beta)|^2 .
 \tag{2}
$$

To see how this works in the pairing, consider
$K_h(\chi,\psi)=\sum_{a'}^* e(ha'/d)\chi^*(a')\overline{\psi^*(a')}$.
In the full character basis $K_h/\varphi(d)$ is a unitary
matrix, since it represents multiplication by a unit phase in
an orthonormal basis. Its submatrices have norm at most one.
On the other hand each entry of the unnormalized matrix obeys

$$
 |K_h(\chi,\psi)|\le \sqrt{d(d,h)}\le \sqrt{2d}. \tag{3}
$$

Indeed the squared absolute value of this Gauss sum is constant
on the unit orbit of $h$, which has size $\varphi(d/(d,h))$.
Additive Plancherel bounds the sum of its squares over all
frequencies by $d\varphi(d)$. This proves (3) for every pair
of lifted characters. The additional factor $e(h\beta)$ is
also of modulus one.

For a selected part of a box define

$$
 U(d)=\sum_{gkv=d}\sqrt{g/v}
        \sum_{\chi\bmod k}^{*}\|B_\chi\|_2 ,
$$

where the star here denotes the selected primitive characters.
We can include extra divisor labels if the expansion has them.
For two selected parts, (3), integration by Cauchy–Schwarz
and then Cauchy–Schwarz across denominators give the bound

$$
 L^{O(1)}D^{-1/2}
 \left(\sum_{d\sim D}U_F(d)^2\right)^{1/2}
 \left(\sum_{d\sim D}U_T(d)^2\right)^{1/2}. \tag{4}
$$

Applying (4) to every coefficient was the source of the earlier
loss. We will apply (2) to most of the coefficients instead.

## 3. A moment below two for the normalized norms

Here is the estimate that enables the split. For each fixed
$g,v$, let $k$ vary over $D\le gkv<2D$, with the given block
restrictions, and set

$$
 \gamma=24/13,\qquad
 E(u)=\frac4{13}(u+.445-.882)^+ .
$$

Then for any box on the $T$ side,

$$
 \sum_k\sum_{\chi\bmod k}^{*} b_\chi^\gamma
      \ll L^{O(1)}X^{E(u)}. \tag{5}
$$

For $F$ at $D\le X^{.1}$ the same estimate holds with $E=0$.

### Mellin transfer without a power loss

We give details to justify using the exact endpoint $.445$.
For any bounded coefficients $a_m$ on $m\asymp X$, put
$A(t)=\sum a_m m^{it}$. Then

$$
 \int_{|\beta|\le V/X}\left|\sum_m a_m e(\beta m)\right|^2d\beta
 \ll X^{-1}\int_\mathbb R (1+|t|/V)^{-10}|A(t)|^2\,dt. \tag{6}
$$

Insert a smooth cutoff $w(m/X)$ equal to one on the support,
compactly supported away from zero. Mellin inversion gives the
kernel $\int w(y)e(X\beta y)y^{-it}\,dy/y$ multiplying
$X^{-it}A(t)$ up to a constant. For $|t|\le C V$ use Plancherel
first in $X\beta$, then in $\log y$ as in
[the previous transfer](FORCED_PRIME.md#the-parts-of-these-arcs-outside-their-centers).
The weight in (6) is bounded below here. For $|t|>CV$ with
$C$ sufficiently large the kernel is $O_N(|t|^{-N})$ by
integration by parts, uniformly in the integration range of
$\beta$. Apply Cauchy–Schwarz with the weight in (6). The
factor $V\int_{|t|>CV}(1+|t|/V)^{10}|t|^{-2N}dt$ is bounded
for $N\ge7$. This proves (6).

### Moment calculation

Group the remaining factors into polynomials
$A_i(\chi,t)=\sum_{n\asymp H_i}a_i(n)\chi(n)n^{it}$, with
bounded coefficients. Their lengths have product $\asymp X/g$.
Set $K_0=D/(gv)$. For any fixed integer $n_i\ge1$ we have

$$
 \sum_{k\sim K_0}\sum_{\chi\bmod k}^{*}
 \sum_{j'\in\mathbb Z}(1+|j'|/V)^{-5}
 \sup_{j'\le t\le j'+1}
   |A_i(\chi,t)/H_i|^{2n_i}
 \ll L^{O(1)}(1+K_0^2 V/H_i^{n_i}). \tag{7}
$$

Apply the [hybrid large sieve](https://arxiv.org/pdf/1302.5018#page=8)
to $A_i^{n_i}$, whose squared coefficient norm is
$O(H_i^{n_i}L^{O(1)})$ by divisor moments. Its derivative
obeys the same estimate with two further logarithms. The
unit-interval Sobolev inequality bounds the suprema by integrals
of the squared polynomial and squared derivative. Sum in dyadic
ranges of $1+|t|/V$, using the weight to absorb the length factor.
This also covers $k=1$ by the ordinary mean value theorem.

Write $S=\sum_i 1/n_i$. By (6), and
$(\sum_j x_j)^{1/S}\le\sum_j x_j^{1/S}$ for $S\ge1$, the moment
of $b_\chi$ of order $2/S$ is bounded by the sum of products of
unit-interval suprema. Apply Hölder to the joint sum over
$k,\chi,j'$ with weights $1/(S n_i)$. When $1\le S\le2$
the weight from (6) raised to $1/S$ decays at least as fast
as that in (7). Thus the bound is

$$
 \sum_{k,\chi}^{*} b_\chi^{2/S}
 \ll L^{O(1)}
       \prod_i(1+K_0^2 V/H_i^{n_i})^{1/(S n_i)}. \tag{8}
$$

Each $b_\chi\ll1$. Indeed change variables to $g\beta$ first.
The resulting interval has length $\le 2gP/(dX)<1$. There are
$O(X/g)$ terms of bounded multiplicity, so Plancherel gives
$\|B_\chi\|_2^2\ll X/g^2$. Therefore a bound for a moment
$2/S\le\gamma$ also bounds the moment of order $\gamma$.

Here are the groupings that prove (5). In all cases
$K_0^2 V=DP/(gv)^2$. Exponents for box lengths below are
understood up to bounded multiplicative factors.

| Box and removed factors | Remaining groups | Powers $n_i$ | $S$ |
|---|---|---|---:|
| $T$, none | $pj,q,f$ | $2,4,3$ | $13/12$ |
| $T$, one | three individual primes, one of $j,f$ last | $3,3,2$ | $7/6$ |
| $T$, two | two individual primes | $1,1$ | $2$ |
| $F$, $D\le X^{.1}$ | $a,b,\ell,r$ | $3,3,3,3$ | $4/3$ |

In the last row $s$ is either removed, absent, or bounded
trivially by the size of its interval in the product in (6).
The four indicated primes all exceed $2D$ for large $X$.
Their cubes have exponents at least $.5787> .1+.445$.

In the first row the lengths of $(pj)^2,q^4,f^3$ have
exponents at least $.910,.920,.882$. Only the last can fall
short of $u+.445\le.890$. It has Hölder weight $4/13$,
giving exactly $E(u)$. This grouping is useful because $p$
alone would require a fifth power.

In the second row $g\ge X^{.205}$, so $K_0^2 V\ll X^{.480}$.
The two cubes have exponent at least $.615$ and the square
at least $.5$. In the third row $g\ge X^{.435}$, leaving a
required exponent of at most $.020$. Three removed primes
cannot fit in $d$. This proves (5) with no assumption that
the denominator is coprime to either product.

## 4. Where each pairing bound is used

Call a coefficient small if $b_\chi\le D^{-1/27}$ and large
otherwise. This decision uses the norm over the arc, so is
independent of the numerator and of the frequency offset within
that arc. For fixed $g,v$ equation (5) gives

$$
 \begin{aligned}
 \sum_{k,\chi\ {\rm small}} b_\chi^2
   &\ll L^{O(1)}X^{E(u)}D^{-(2-\gamma)/27},\\
 \sum_{k,\chi\ {\rm large}} b_\chi
   &\ll L^{O(1)}X^{E(u)}D^{(\gamma-1)/27}.
 \end{aligned} \tag{9}
$$

The exponents in these two lines satisfy, for $0\le u\le.445$,

$$
 E(u)-(2-\gamma)u/27\le -u/6500,\qquad
 E(u)+(\gamma-1)u/27\le .037u . \tag{10}
$$

Both follow by checking the endpoints and $u=.437$.

### Small coefficients

Use (2) inside each fixed group of lifted characters and
Cauchy–Schwarz across the $O_\xi(D^\xi)$ divisor choices per
denominator. Write $\|\cdot\|_{\rm block}$ for the $L^2$
norm on the union of the arcs in the block. The part from
small coefficients, denoted by $T_s$, satisfies

$$
 \begin{aligned}
 \|T_s\|_{\rm block}^2
 &\ll D^\xi L^{O(1)}
       \sum_{g,v}\sum_{k,\chi\ {\rm small}}
         (g/v)\|B_\chi\|_2^2\\
 &=D^\xi L^{O(1)} X
       \sum_{g,v}\frac1{gv}
          \sum_{k,\chi\ {\rm small}} b_\chi^2
 \ll D^{\xi-1/6500}L^{O(1)}X .
 \end{aligned} \tag{11}
$$

Here $\sum_{gv\le2D}1/(gv)\ll L^2$. The same bound holds
for $F_s$ when $D\le X^{.1}$. On the whole circle the original
two boxes each have norm $\ll\sqrt X$ by Plancherel. Pair
$T_s$ with all of $F$. For $D\le X^{.1}$ next pair $F_s$ with
$T-T_s$, which has block norm $\ll\sqrt X+\|T_s\|_{\rm block}$.
In both steps retain the phase and use Cauchy–Schwarz. This
saves a power of $D$ up to logarithms if $\xi$ is small enough.
This is the cancellation across character pairs that is lost
when (3) is applied separately to every entry.

### Large coefficients

Write $U_{T,\mathrm{large}}$ for the quantity in (4) restricted
to large coefficients. Now an absolute sum over characters is
affordable. Cauchy–Schwarz across divisor choices, then (9), give

$$
 \begin{aligned}
 \sum_{d\sim D} U_{T,\mathrm{large}}(d)^2
 &\ll D^\xi X\sum_{g,v}\frac1{gv}
     \sum_k\left(\sum_{\chi\ {\rm large}}b_\chi\right)^2\\
 &\le D^\xi X\sum_{g,v}\frac1{gv}
     \left(\sum_{k,\chi\ {\rm large}}b_\chi\right)^2
 \ll L^{O(1)} X D^{\xi+2(.037)}.
 \end{aligned} \tag{12}
$$

For $D\le X^{.1}$ the same estimate holds for the large part
of $F$. Thus (4) for the two large parts costs
$O(X L^{O(1)}D^{-1/2+.074+\xi})$ in this range.

## 5. The longer denominators

For $X^{.1}<D\le P$ use the whole $F$ side in (4), grouped
as $(ab)(\ell s r)$ of lengths $M,N$ with $MN\asymp X$,
$X^{.404}\ll M\ll X^{.406}$. The bound we need is

$$
 \sum_{d\sim D} U_F(d)^2
 \ll L^{O(1)} D^\xi X
   \left(\prod_{H=M,N}(1+P/H)(1+DP/H)\right)^{1/2}. \tag{13}
$$

The factors $1+P/H$ account for a possible loss at a single
modulus. In particular $P$ can exceed the length of $ab$.

Here are the changes to the [earlier mean square argument](FORCED_PRIME.md#mean-squares-of-the-character-coefficients).
For $xy$ with $x\asymp M,y\asymp N$ let $g_1=(x,d)$ and
$g_2=(y,d/g_1)$, so $g=g_1g_2$. After the same character
expansion modulo $d/g=kv$, the two residual coprimality
conditions besides $\chi$ are $(x/g_1,g_2v)=(y/g_2,v)=1$.
Open by Möbius inversion with $l_1\mid g_2v,l_2\mid v$.
The reduced lengths are $M'=M/(g_1l_1)$ and $N'=N/(g_2l_2)$.
This split works also when a prime divides both groups.

For fixed divisor labels set
$Z_k=\sum_{\chi\bmod k}^*\|B_\chi\|_2$ for the resulting
two polynomials. By (6), the norm of the product is bounded
using the supremum of one factor and the integrated square
of the other. More explicitly, on dyadic time ranges of length
$O(2^j V)$, $j\ge0$, apply Cauchy–Schwarz across characters
to the product of those two norms. The summed squared supremum
is bounded by the integrated squares of the polynomial and
its derivative over the enlarged range. The weight in (6)
contributes $O(2^{-5j})$ to a norm. This absorbs the growth
of the hybrid estimates on summing the ranges.

For a polynomial of length $H'$ with bounded coefficients the
integrated squares cost $L^{O(1)} H'(H'+2^j k V)$ for one modulus
and $L^{O(1)} H'(H'+2^j K_0^2 V)$ for all $k\sim K_0$.
Both estimates follow by the [short interval proof of the hybrid bounds](FORCED_PRIME.md#mean-squares-of-the-character-coefficients).
As $g_i l_i\le gv$, one has $kV/H'\ll P/H$ and
$K_0^2V/H'\ll DP/H$. Consequently

$$
 \begin{aligned}
 \max_k Z_k &\ll L^{O(1)}\frac{M'N'}{\sqrt X}
                     \prod_{H=M,N}(1+P/H)^{1/2},\\
 \sum_k Z_k &\ll L^{O(1)}\frac{M'N'}{\sqrt X}
                     \prod_{H=M,N}(1+DP/H)^{1/2}.
 \end{aligned}
$$

Multiply these bounds to control $\sum_k Z_k^2$. The square
weight $g/v$ in $U_F$ and $M'N'\ll X/(g l_1 l_2)$ leave
a sum of $1/(g_1g_2v l_1^2 l_2^2)$ bounded by a power of $L$.
There are $O_\xi(D^\xi)$ divisor choices for each $d$. This
proves (13).

### Combining the estimates

With $m_0\in[.404,.406]$ the exponent of $M$ up to constant
factors, the sum of the four losses in (13) is

$$
 \begin{aligned}
 B &= (\theta-m_0)^++(\theta-1+m_0)^+
     +(u+\theta-m_0)^++(u+\theta-1+m_0)^+\\
 &\le \max(u+.082,2u-.069)\le 1.845u
       \qquad(.1\le u\le.445).
 \end{aligned}
$$

In fact the first loss is at most $.041$ and the second is zero.
When the last loss is positive the last two sum to $2u-.110$.
Apply (4) with (12) and (13). Apart from $X L^{O(1)}D^\xi$
the cost has exponent

$$
 -u/2+.037u+B/4\le -u/600 .
$$

Together with (11) and the shorter denominator calculation this
gives a power saving in $D$ throughout. For example take
$\xi=1/26000$ after accounting for the finitely many divisor
losses. The block cost is $O(X L^{O(1)}D^{-1/20000})$.
Choose $K$ sufficiently large, then the center precision $B$
of Section 1 sufficiently large. Summing over the logarithmically
many blocks and boxes gives (1).

## 6. The reduced problem

The requested fixed-shift estimate is equivalent to

$$
 \limsup_{X\to\infty}
 \lambda\,\operatorname{Re}\!\int_{\mathfrak m(X^{.445})}
      F(\alpha)\overline{T(\alpha)}e(2\alpha)\,d\alpha\le.094 .
$$

Every frequency left has a reduced approximant $a'/d$ with

$$
 X^{.445}<d\le\lceil X^{.555}\rceil,\qquad
 |\alpha-a'/d|\le 1/d^2 ,
$$

by Dirichlet approximation at $\lceil X^{.555}\rceil$.
The former denominator window reached from $X^{1/3-\eta}$ to
about $X^{2/3+\eta}$.

There is also a stronger exceptional set estimate. In the
[bilinear minor arc bound](FORCED_PRIME.md#5-what-can-be-proved-on-the-complement)
take the supremum on **$T$**, using $(qj)(pf)$ of lengths at
least a constant times $X^{.48}$. This gives
$\sup_{\mathfrak m(P)}|T|^2\ll X^2 L^{O(1)}/P$.
Using the shorter group $ab$ in this step would lose part of
the improvement. If $E_h$ denotes the normalized complementary
integral with phase $e(h\alpha)$, Bessel and $\int |F|^2\ll X$
give

$$
 \sum_{h\in\mathbb Z}|E_h|^2\ll X^{.555}L^{O(1)} .
$$

For any fixed $.555<\sigma<1$, consider $h=2p'$ for primes
$p'\in[X^\sigma,2X^\sigma]$. These obey the coprimality and
size conditions in Section 1. For each fixed $\delta>0$ the
exact shifted count therefore satisfies $|H_h-M_H|\le\delta$
with at most $O_\delta(X^{.555}L^{O(1)})$ exceptions.
This does not control the individual coefficient $E_2$.

### Why changing the powers alone has a limit

At $D\asymp P\asymp X^{1/2}$ consider the full conductor case
$g=v=1$. The hybrid length $K_0^2 V$ is then comparable to $X$.
Allow even overlapping monomials in the four prime polynomials.
Let $a_i$ be their limiting length exponents with $\sum_i a_i=1$.
For monomial $j$ write $n_{ij}$ for the power of polynomial $i$
and $b_j=\sum_i a_i n_{ij}$ for its length exponent. A Hölder
bound of the type (8) for a moment $\gamma<2$ needs weights
$w_j\ge0$ summing to one with
$2\sum_j w_j n_{ij}=\gamma$ for every $i$. Consequently

$$
 \sum_j w_j(1-b_j)^+\ \ge\ 1-\sum_j w_j b_j
       =1-\gamma/2 .
$$

The left side is the exponent loss in the hybrid large sieve
bound obtained by multiplying the moment estimates. With a
norm threshold $D^{-a}$ the small-coefficient step recovers
only $a(1-\gamma/2)$ in the exponent of $X$. For $0<a\le1$
this cannot give a power saving by that argument, even after
optimizing the monomials. This is a limitation of the estimates
used here. It places no lower bound on the actual correlation.

A concrete next question is whether the operator norm bound
for the Gauss matrix can be improved **on the particular two
coefficient vectors** obtained from these prime products. On
unrestricted vectors the bound is sharp by unitarity, so such
an improvement needs arithmetic information on their relative
phases.

### An additional restriction on the remaining frequencies

We can remove more frequencies when the final prime is larger.
In each original mesh box $\mathcal C$ let $f_0=.5X/(p_0q_0j_0)$,
and put

$$
 \theta_{\mathcal C}
 =\max\{.445,\min(.455,\tfrac32\log_X f_0)\}.
$$

Equation (1) can be tightened to

$$
 \Delta(G_H)=
 \lambda\sum_{\mathcal C}\int_{\mathfrak m(X^{\theta_{\mathcal C}})}
       F(\alpha)\overline{T_{\mathcal C}(\alpha)}
       e(2\alpha)\,d\alpha+o(1).
$$

In particular the cutoff is $X^{.455}$ when $f_0\ge X^{91/300}$.
This removes the part of the denominator window between the
two cutoffs for those boxes, as well as widening the arcs at
smaller denominators.

Here are the changes for boxes with $\theta_{\mathcal C}>.445$.
Use $\theta=\theta_{\mathcal C}$ throughout that box. Now
$DP\le X^{2\theta}\le X^{.910}$ and $f_0^3\ge X^{2\theta}$.
Thus all three lengths in the first row of the moment table
suffice without loss. In the next two rows the required
exponents are at most $.500$ and $.040$ respectively, still
within range. Move the transition for using moments on $F$
to $u=.11$. The cubes still suffice since $.11+.455<.5787$.
Use $D^{-1/80}$ for the split. The small square sum saves
$D^{-(2-\gamma)/80}$ up to logarithms, and the large mass
costs at most $D^{1/80}$. For $u\ge.11$ the last loss test is

$$
 -u/2+u/80+\tfrac14\max(u+.102,2u-.039)\le -u/200
 \qquad(.11\le u\le.455).
$$

This follows by checking both affine functions at the endpoints.
The small denominator Mellin cutoff $X^{.46}$ still suffices.
Compare the two arc integrals box by box, using the same
central intervals for both. The central terms are identical
and the rest save arbitrary logarithms uniformly. This proves
the tightened formula without any assumption about the
proportion of $\mathcal T$ in the improved boxes.

## 7. Verification

[GaussPair.lean](BitstringSieve/GaussPair.lean) contains
17 finite proofs. These include the orthogonal energy identity,
the paired square norm, the two expansions with the phase
$z^{2a'}$, the split of a $24/13$ moment, and the exponent and
loss inequalities for the full $.445$ cutoff. The analytic
estimates, their application to primes and the additional
box-dependent refinement are paper arguments.

[The independent checks](checks/test_gauss_pair.py) use rational
arithmetic for the exponents and enumerate the possible subsets
of the four primes dividing the denominator. They also compare
the lifted expansions with direct sums and check unitarity
on small moduli in floating point. For example, summing the
entries in the row of the principal character at modulus 59
gives magnitude 58 by orthogonality. Summing their absolute
values gives more than seven times as much. This illustrates
the gain from the phase, without predicting its effect on the
remaining prime sums.
