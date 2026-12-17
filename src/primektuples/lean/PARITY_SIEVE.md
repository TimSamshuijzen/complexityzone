# Signed correlations in the fifth-root sieve

The question from the Polymath8 assessment is whether the lower-sieve remainder on
$X^{0.19}<r\le X^{0.42}$ has normalized limsup at most $0.40$.
This note proves two partial results for the specified family.

* There is an **unconditional bound on the full interval**. With the
  normalization below the liminf is at least $-9$ and the limsup is
  less than $2\,410\,000$. The upper bound has the required order in
  $X$. Its constant is much too large to imply a positive lower sieve.
* The original remainder agrees, to arbitrary logarithmic accuracy,
  with a sum of signed correlations of prime divisibility tests.
  In a factorization $r=uv$, all correlations indexed by
  $d\mid u,\ e\mid v$ with $de^2\le X^{0.3858}$ can be discarded
  **in aggregate**. This includes whole blocks with $r$ as large as
  $X^{0.2169}$, depending on how $r$ factors.

The estimate $0.40$ remains open. The arguments below use no
generalized Elliott–Halberstam conjecture. The analytic proofs are
on paper. [ParitySieve.lean](BitstringSieve/ParitySieve.lean) and
[the exact checks](checks/test_parity_sieve.py) cover the finite
parts described in Section 6.

## 1. Counts, normalization and signs

Use the [two-prescribed-prime setup](COFACTOR_SIEVE.md#3-what-transfers-to-the-original-fifth-root)
with the following narrower ranges. Let $X=x+2$, $L=\log X$ and
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ with prime $\ell$.
Write

$$
 t=pqjf,\qquad m=t-2=ab c,
$$

where $a,b,p,q,j,f$ are primes. Capital letters denote logarithms
to base $X$. The exponent intervals are

| Prime | $a$ | $b$ | $p$ | $q$ | $j$ |
|---|---|---|---|---|---|
| Lower | .201 | .203 | .205 | .230 | .250 |
| Upper | .202 | .204 | .206 | .240 | .260 |

Use half-open intervals. For $p,q,j$ retain all full geometric
intervals of ratio $1.01$ starting from the respective left endpoint.
For a product of three such intervals let $U_0$ be the product of
the left endpoints, and require $X/(2U_0)\le f<3X/(5U_0)$.
Let $\mathcal T$ be the set of these products $t$. All factorizations
are unique by the strict ordering of the prime ranges, since
$.294-o(1)\le\log_X f\le.315+o(1)$. Also
$X/2\le t<.62X$.

For all sums over $a,b$ use the indicated intervals. Work with
positions $(a,b,c)$, with weight $w(a,b,c)=\mathbf1_{abc+2\in\mathcal T}$,
and put

$$
 Y=|\mathcal T|\sum_{a,b}\frac1{(a-1)(b-1)},\qquad
 \Delta(k)=\#\{t\in\mathcal T:t\equiv2\bmod k\}
                         -|\mathcal T|/\varphi(k).
$$

For odd squarefree products $r$ of primes $\le X^{1/5}$, including 1,
define

$$
 R(r)=\sum_{a,b,c} w(a,b,c)\mathbf1_{r\mid c}-Y/\varphi(r)
     =\sum_{a,b}\Delta(abr). \tag{1}
$$

The equality uses the disjoint prime ranges. For even moduli take
zero density and zero remainder. The prime number theorem gives
$Y\asymp X/L$. In fact, summing over the full $p,q,j$ intervals,

$$
 \liminf\frac{L|\mathcal T|}{X}
 \ \ge\ \frac{.1}{.315}\log\frac{206}{205}\log\frac{24}{23}
                              \log\frac{26}{25}>\frac1{400000}. \tag{2}
$$

The $f$ interval has length $.1X/U_0\ge .1X/(pqj)$. The omitted
end intervals have reciprocal prime mass $o(1)$. For the last step
use $\log y\ge2(y-1)/(y+1)$ for $y\ge1$ by differentiation, and
`model_ratio`.

### Which weights?

Use the standard sequence-independent lower coefficients of
[Iwaniec's linear sieve](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf)
with a well-factorable error, in the sign convention of
[Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30).
Fix the sieve primes, density, level and precision before applying
the lower inequality. The coefficients from the sieve construction
are held fixed for all nonnegative input sequences with these data.
See also the construction by prime ranges in
[Pascadi, Section 5](https://arxiv.org/pdf/2505.00653v2#page=23).
The bound in Section 4 needs this common choice. A collection of
weights picked separately after seeing each remainder would not
justify the subtraction there.

Let $z=\lfloor X^{.2}\rfloor+1$, $D_0=X^{.42}$. In the following
all $r$ and their factors are odd and squarefree with primes below
$z$, unless stated otherwise. Let $\Lambda^-=\sum_i\lambda_i^-$
be the fixed finite sum of 1-bounded well-factorable coefficients
of level $D_0$ appearing **after the minus sign** in that lemma.
For a sequence $W$ with main mass $Y_W$ and local density
$1/(\ell-1)$ for odd primes, write $S(W)$ for the mass surviving
the sieve, $R_W$ for its discrepancy, and
$T(W)=\sum_{r\le D_0}\Lambda^-(r)R_W(r)$. Thus

$$
 S(W)\ge .45\,\mathfrak S Y_W/L-T(W). \tag{3}
$$

Indeed $s\to2.1$, the dimension-one density product is asymptotic
to $\mathfrak S e^{-\gamma}/(.2L)$, and
$2\log(1.1)/.42=0.45385799\ldots>.45$ (`sieve_margin`).
Choose the fixed precision sufficiently small, then take $X$ large.

We seek a bound on

$$
 \mathcal R_X=\frac L{\mathfrak S Y}
    \sum_{X^{.19}<r\le X^{.42}}\Lambda^-(r)R(r).
$$

The discarded part $r\le X^{.19}$ is $O_C(X/L^C)$ before
normalization for every fixed $C$. Use
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20)
on dyadic ranges with $n=p$, $m'=qjf$, $(q_1,q_2,q_3)=(b,a,r)$.
The exponent tests are $B<P$, $2P+A+2\log_X r\le.994$ and
$2P+5A+2\log_X r\le1.802$. There is no coprimality loss in the
main term. The prime interval indicator satisfies the required
[Siegel–Walfisz condition](HIT_SPLITS.md#2-why-the-short-factor-matters).
The $O(L^3)$ product cells and dyadic subdivisions cost only powers
of $L$. These same observations apply below.

Consequently $\limsup\mathcal R_X\le.40$ would give
$\liminf LS(w)/(\mathfrak S Y)\ge.05$ by (3). Removing nonsquarefree
survivors costs $O(X^{.8})$ by counting prime squares, with bounded
multiplicity of $a,b$ on survivors. This would establish a positive
supply for the original grouped credit, one term of the full
prime-pair score.

## 2. A signed test for the cofactor

For a squarefree $s$ supported on the sieve primes define

$$
 \eta_s(c)=\prod_{\ell\mid s}\big((\ell-1)\mathbf1_{\ell\mid c}-1\big)
  =(-1)^{\omega(s)-\omega((s,c))}
           \prod_{\ell\mid(s,c)}(\ell-2). \tag{4}
$$

Here $\omega$ counts distinct prime factors. The parity is that of
the **misses** among the tested primes. This is a local form of the
sign test suggested by [Polymath8b, Section 8](https://arxiv.org/pdf/1407.4897#page=68).
It differs from multiplying by the Liouville function of the entire
cofactor. In particular two cofactors with no small primes agree on
all tests (4) even if one is prime and the other is semiprime.

For coprime $d,e$ put

$$
 M(d,e)=\sum_{a,b,c}w(a,b,c)
       \big(\eta_d(c)\eta_e(c)-\mathbf1_{de=1}\big).
$$

If the observed mass $\sum w$ differs from $Y$, this centering
matters. In particular $M(1,1)=0$. Write $\widetilde R(r)$ for
the discrepancy using $\sum w$ in place of $Y$. Products of
$1+\eta_\ell$ and Möbius inversion give the two exact identities

$$
 \begin{aligned}
 \varphi(uv)\widetilde R(uv)
    &=\sum_{d\mid u,\ e\mid v} M(d,e),\\
 M(d,e)&=\sum_{h\mid d,\ k\mid e}
     \mu(d/h)\mu(e/k)\varphi(hk)\widetilde R(hk).
 \end{aligned} \tag{5}
$$

In the second line the same formula with $R$ holds whenever $de>1$.
In the first, replacing $\widetilde R$ by $R$ adds $R(1)$ to the
right side. Its contribution to $T$ is negligible by the small
modulus bound and $\sum_{r\le D_0}1/\varphi(r)\ll L$.

For each $i$ use well-factorability once, at levels
$X^{.048}$ and $X^{.372}$, to write $\lambda_i^-=\alpha_i*\beta_i$.
No assertion about a preferred factorization of an individual $r$
is needed. Define

$$
 \mathcal C_X=\frac L{\mathfrak S Y}
 \sum_i\sum_{\substack{u\le X^{.048},\,v\le X^{.372}\\(u,v)=1}}
 \frac{\alpha_i(u)\beta_i(v)}{\varphi(uv)}
 \sum_{\substack{d\mid u,\ e\mid v\\de^2>X^{.3858}}} M(d,e).
$$

The main reduction is

$$
 \boxed{\mathcal R_X=\mathcal C_X+O_C(L^{-C})\quad
                 \text{for every fixed }C.} \tag{6}
$$

All surviving terms have $e>X^{.1689}$ and $de>X^{.1929}$.
In particular $u\le X^{.048},v\le X^{.1689}$ is a whole rectangle
that needs no estimate of the remaining correlations. Its corner
has product $X^{.2169}$. This does **not** give all moduli up to
that exponent. For example $u=1$ with $v$ a prime of exponent $.198$
is outside the rectangle and the mask still keeps $d=1,e=v$.

## 3. Proof of the cancellation in (6)

It suffices by (5) to discard the terms with $de^2\le X^{.3858}$.
The term $d=e=1$ is zero. For the other terms use the inverse
formula with $R(hk)$. The restriction $de>1$ can be imposed by
subtracting the single case $d=e=1$ in the expanded sum, costing a
negligible multiple of $R(1)$.

Open $(u,v)=1$ by $\sum_{l\mid u,\ l\mid v}\mu(l)$. In the expanded
expression keep the denominator $\varphi(u)\varphi(v)$ and numerator
$\varphi(h)\varphi(k)$. Extend $R(hk)$ off the coprime locus by
$\sum_{a,b}\Delta(abhk)$ even if $hk$ has repeated prime factors.
For $l>L^J$ the estimate $|\Delta(s)|\ll XL/s$ for $s<X$ gives
$|R(hk)|\ll XL/(hk)$. This follows by counting integers in a
progression and summing $1/(ab)$. The tail is at most

$$
 \ll XL^3\sum_{l>L^J}
 \left(\sum_{\substack{u\le X\\l\mid u}}
             \frac{\tau_3(u)}u\right)^2
 \ll XL^9\sum_{l>L^J}\frac{\tau_3(l)^2}{l^2}.
$$

Here $\tau_3$ counts ordered triples of factors and bounds the
number of chains $h\mid d\mid u$. Take $J$ sufficiently large.

For fixed smaller $l$ the restrictions on each side are independent
except for $de^2\le X^{.3858}$. Separate this cutoff at a cost
$O(L)$ in absolute coefficient sum. For clarity, take
$N=\lfloor X^{.3858}\rfloor$, $M=\lceil X^3\rceil$ and use the
test

$$
 \lfloor M\log d\rfloor+\lfloor 2M\log e\rfloor
 \le \lfloor M\log(N+1/2)\rfloor .
$$

It is exact for large $X$ by the gap between consecutive integers
at $N$. On a cyclic group of order $\lceil10ML\rceil$ the integers
on the left never wrap. The Fourier series of the initial interval
has coefficient sum in absolute value $O(\log(ML))$ by the finite
geometric series. Each character factors into one function of $d$
and one of $e$.

For each frequency collect coefficients at $h$ and $k$. On the
first side their absolute values are bounded by

$$
 \sum_{h\mid d\mid u,\ u\le X^{.048}}
   \frac{\varphi(h)}{\varphi(u)}
 \le \sum_{s\le X}\frac{\tau(s)}{\varphi(s)}\ll L^3
$$

using squarefreeness of $u$ and $s=u/h$. The same bound holds on
the second side. Before Fourier separation drop the dyadic $(h,k)$
blocks whose lower endpoints already violate $hk^2\le X^{.3858}$.
For those left, letting $H,K$ be the lower endpoint exponents, use
$H\le.048$, $H+2K\le.3858$. Fixed dyadic factors are absorbed
in the following strict margins.

Apply Pascadi as in Section 1 with $q_1=b,\ q_2=ah,\ q_3=k$.
The prime $a$ is recovered uniquely as the only factor above the
sieve range in $q_2$. The new exponent tests are

$$
 \begin{aligned}
 B-P&\le-.001,\\
 2P+A+H+2K&\le .412+.202+.3858=.9998,\\
 2P+5(A+H)+2K&\le .412+1.010+4(.048)+.3858=1.9998 .
 \end{aligned}
$$

There is sufficient slack for the three conditions in that
proposition. The convolution factors are 1-bounded after dividing
out powers of $L$, and all factors of the products $t$ are coprime
to the modulus even before the two prime sets are made disjoint.
Arbitrary logarithmic saving handles those losses, the Fourier
coefficient sum, the dyadic ranges and the small $l$. This proves
(6). It uses the signs before taking absolute values. An estimate
on the sum of absolute values of the individual correlations does
not follow.

The same argument without the inverse expansion proves a second
useful fact. For any well-factorable weight at level $X^{.2169}$,
split it at $.048$ and $.1689$. All products in this rectangle
pass these exponent tests, so its signed sum against $R$ saves
arbitrary logarithms. Applying the upper sieve to $w$ at that
level and cutoff $X^{.1}$ gives

$$
 S(w)\le \left(\frac2{.2169}+o(1)\right)\frac{\mathfrak S Y}L .
$$

Here the upper sieve precision can tend to zero after taking the
limsup. The original cutoff is stronger, and the upper sieve
parameter at the lower cutoff tends to $2.169$. Equation (3)
now implies $\liminf\mathcal R_X\ge .45-2/.2169>-9$.

## 4. An upper bound for the full signed sum

For a nonnegative majorant $W\ge w$, apply the **lower** sieve (3)
to $W-w$ with the same coefficients, and use the **upper** sieve on
$W$. If $Y_W\ge Y$ and the remainders for $W$ are negligible in
absolute sum through $D_0$, linearity gives

$$
 \begin{aligned}
 S(W)-S(w)&\ge .45\,\mathfrak S (Y_W-Y)/L-T(W)+T(w),\\
 S(W)&\le(2/.42+o(1))\mathfrak S Y_W/L,\\
 \mathcal R_X+\frac{LS(w)}{\mathfrak S Y}
    &\le \left(\frac2{.42}-.45+o(1)\right)\frac{Y_W}{Y}+.45+o(1).
 \end{aligned} \tag{7}
$$

The upper and lower sieve precisions here are independent. The
first line explains why bounding the positive sequence $W-w$ helps
with the sign of the desired error. We construct such a $W$ with
$Y_W\ll Y$.

### A majorant that preserves the small-prime densities

Keep $a,b$ and use the interval $X/2\le abc+2<.62X$.
Require $t=abc+2$ odd, so $c$ is odd. Set $y=L^{10}$ and
$R_0=X^{.086}$. The majorant on $t$ is a product of two
nonnegative forms. Both are one on $\mathcal T$.

1. For the odd primes $\le y$ use inclusion–exclusion through
   the even order $2\lceil(\log L)^2\rceil$. Call the result $B(t)$.
   When there are $m$ hits the truncated sum is one for $m=0$
   and $\binom{m-1}{2\lceil(\log L)^2\rceil}$ otherwise.
   Every modulus used is $X^{o(1)}$. In the model with density
   $1/\ell$ the mean $B_0$ equals
   $\prod_{2<\ell\le y}(1-1/\ell)+O_C(L^{-C})$ for all fixed $C$.
   This also holds with any subset of primes deleted, uniformly.
   Indeed the next omitted sum is bounded by the corresponding
   power of $\sum_{\ell\le y}1/\ell$ divided by the factorial of
   the order.
2. On the squarefree $d\le R_0$ with all primes $>y$, including 1,
   use the Selberg square $A(t)=(\sum_{d\mid t}\xi_d)^2$ with

$$
 G=\sum_d\frac1{\varphi(d)},\qquad
 \xi_d=\frac{\mu(d)d}{G}\sum_{d\mid s}\frac1{\varphi(s)}.
$$

All indices of this square are in the indicated set. We have
$\xi_1=1$ and $|\xi_d|\le1$. For the latter, each $s=dk$
in the inner sum contributes $d/(\varphi(d)\varphi(k))$ before
division by $G$. This equals the contribution to $G$ of the
indices $jk$ with $j\mid d$. Those indices are disjoint for
different $k$.

By elementary inversion
$\sum_{h\mid d}\xi_d/d=\mu(h)/(\varphi(h)G)$, summing over $d$.
Thus its model mean satisfies

$$
 A_0=\sum_{d,e}\frac{\xi_d\xi_e}{[d,e]}
  =\sum_h\varphi(h)\left(\sum_{h\mid d}\frac{\xi_d}d\right)^2
  =1/G .
$$

Here $[d,e]$ is the least common multiple. To bound $G$ from
below, include all squarefree $d\le R_0$ temporarily. Their
reciprocal totients sum to at least $\sum_{n\le R_0}1/n\ge\log R_0$,
since the sum of $1/n$ over all $n$ with radical $d$ is
$1/\varphi(d)$. Splitting off the primes $\le y$ bounds that
enlarged sum above by $G/\prod_{\ell\le y}(1-1/\ell)$.

Take $W(a,b,c)=B(t)A(t)$ on the odd positions in the stated
interval and zero elsewhere. Its main mass is

$$
 Y_W=\frac{.12 X}2\sum_{a,b}\frac1{ab}\, B_0 A_0
 \ \le\ \left(\frac{.12}{.086}+o(1)\right)\frac X L
                   \sum_{a,b}\frac1{ab}. \tag{8}
$$

The separate treatment of primes $\le y$ ensures accurate local
densities in (7). Merely squaring a truncated divisor sum over
all primes would require a further local error estimate.

### Uniform errors through the full level

Expand the majorant and impose $r\mid c$. A divisor of $t$ sharing
an odd prime with $r$ is impossible. All others in the expansion
are coprime to $ab$ and odd. The Chinese remainder theorem gives
the stated interval length divided by $2ab r$ times the reciprocal
of the divisor of $t$, up to an error at most one per term.

The sum of these rounding errors, over all $r\le X^{.42}$, is at most

$$
 X^{.202+.204+.42+2(.086)+o(1)}=X^{.998+o(1)}.
$$

For the local main terms let $B_r,A_r$ denote the two model means
with the primes dividing $r$ deleted. Put
$C_r=\prod_{\ell\mid r,\ \ell\le y}(1-1/\ell)^{-1}$.
The truncation estimate gives $B_r=B_0 C_r+O_C(L^{-C})$.
For the square we have

$$
 |A_r-A_0|
 \le\sum_{\ell\mid r,\ \ell>y}
         \sum_{\ell\mid [d,e]}\frac1{[d,e]}
 \ll L^3 \sum_{\ell\mid r,\ \ell>y}\frac1\ell
 \ll L^4/y .
$$

Indeed stripping $\ell$ from $d,e$ leaves three possibilities
and $\sum_{d,e\le R_0}1/[d,e]\ll L^3$ by summing over their
greatest common divisor. Also $r/\varphi(r)=C_r(1+O(L/y))$.
Since $B_r=O(1)$, $B_0 C_r=O(1)$ and $A_0\le1$, we obtain
$B_r A_r=B_0 A_0\,r/\varphi(r)+O(L^4/y)$. Multiplying by the
common interval factor and summing $1/r$ gives

$$
 \sum_{r\le D_0}|R_W(r)|
 \ll X^{.998+o(1)}+XL^5/y=o(X/L^2). \tag{9}
$$

The term $r=1$ and domination give $Y_W\ge Y-o(X/L^2)$.
If necessary increase $Y_W$ to $Y$ before (7). More precisely,
the $r=1$ errors for both sequences save at least four logarithms
by the preceding estimates, so this adjustment still preserves
(9) after the sum of reciprocal totients.

Combining (2), (7) and (8) now yields

$$
 \boxed{\limsup\mathcal R_X\le
 \left(\frac2{.42}-.45\right)\frac{.12}{.086}\,400000+.45
 <2\,410\,000.} \tag{10}
$$

The ratio of main masses is the main loss in this argument.
The majorant accepts numbers with many different large prime
factorizations. The target accepts four primes in narrow prescribed
intervals. Even a ratio near one in (7) would leave the upper
linear sieve constant too large to obtain $.40$ by that inequality
alone.

## 5. What would close the estimate?

Equation (6) makes $\limsup\mathcal C_X\le.40$ equivalent to the
requested estimate. The sign of a term inside $M(d,e)$ depends on
the number of prime factors of $de$ absent from $c$. The sign of
the outer weight $\alpha_i(u)\beta_i(v)$ must also be retained.
In particular, parity alone does not force any balance between
the two weighted collections of positions.

One precise subproblem has just one tested prime. Take
$d=1$, $e=\ell$ prime and $X^{.1929}<\ell\le X^{.2}$.
Its entire contribution is

$$
 \frac L{\mathfrak S Y}
 \sum_{X^{.1929}<\ell\le X^{.2}}
 (\ell-1)\widetilde R(\ell)
 \sum_i\sum_{\substack{u,v\\(u,v)=1,\ \ell\mid v}}
 \frac{\alpha_i(u)\beta_i(v)}{\varphi(uv)}.
$$

Here $\ell$ ranges over primes and the inner sum has the same
supports as (6). In these ranges $\ell$ cannot divide $u$.
Consequently the inner coefficient is

$$
 \gamma_\ell=\sum_{\ell\mid r}\Lambda^-(r)/\varphi(r)
$$

with the original sieve support. There are two additional
unconditional restrictions on this expression.

### No pair of large tested primes

Write $\mathcal B$ for the primes in $(X^{.1929},X^{.2}]$.
A modulus in the support of a well-factorable weight of level
$X^{.42}$ cannot have two primes above $X^{.14}$. Indeed split
at $X^{.14}$ and $X^{.28}$. Both primes would have to be in the
second factor and their product is too large.

More precisely, if the two largest primes of $r$ are $p_1>p_2$,
then $p_1p_2^2\le X^{.42}$. Otherwise take a first level just
below $p_2$ with the complementary level strictly below $p_1p_2$.
There is no admissible factorization and every convolution term
vanishes. Thus alongside any $\ell\in\mathcal B$ the other tested
primes are all below $X^{.11355}$. For terms involving
$\ell\in\mathcal B$ this restriction also applies to the subsets $de$ in (6) after collecting identical
moduli. A zero coefficient can have canceling representations. In fact for
the chosen split $u\le X^{.048}$ every prime above $X^{.11355}$
must go into $v$. To see why cancellation of representations still
suffices, note that **all** subsets containing $\ell\in\mathcal B$
pass the high mask, regardless of the split. Consequently their
coefficient is the full sum over factorizations of $r$.

### A sign and mass bound

For the common sieve coefficients of (3) one has, for large $X$,

$$
 (\ell-2)\gamma_\ell\ge .45\,\mathfrak S/L,\qquad
 \limsup\frac L{\mathfrak S}\sum_{\ell\in\mathcal B}\gamma_\ell
 \ \le\ \frac{e^{-\gamma}}{.1929}-.45. \tag{11}
$$

To prove this, use a finite model of independent hits at odd sieve
primes $p$ with probabilities $1/(p-1)$. It is a nonnegative sieve
sequence of mass one, realized by putting the product probability
on the squarefree integer whose prime set is exactly the hit set.
The reference densities in (3) stay fixed, and we vary the actual
sequence. Equivalently one can take rational multiplicities and
clear denominators before applying the sieve.

First force a hit at $\ell$ and keep the other primes independent
with their original probabilities. The surviving mass is zero.
The discrepancy is zero away from multiples of $\ell$ and is
$(\ell-2)/\varphi(r)$ on multiples. Substitution in (3) gives
the first assertion. Next forbid every hit in $\mathcal B$, again
leaving the other coordinates unchanged. On the sieve support a
modulus contains at most one such prime. Thus the remainder is
$-\sum_{\ell\in\mathcal B}\gamma_\ell$. The surviving mass is
$\prod_{2<p\le X^{.1929}}(1-1/(p-1))$, asymptotic to
$\mathfrak S e^{-\gamma}/(.1929 L)$. Equation (3) gives the
second assertion.

In particular only **excesses** over the observed-mass model need
be charged for an upper bound on the singleton contribution.
For instance if uniformly on $\mathcal B$ the actual mass of
multiples of $\ell$ is at most $(1+\delta)\sum w/(\ell-1)$,
then the normalized singleton contribution has limsup at most
$\delta(e^{-\gamma}/.1929-.45)$ for $\delta\ge0$. This last
uniform hypothesis is not proved. A weighted average using
$\gamma_\ell$ would suffice. The mixed contributions with at
least two tested primes also remain to be controlled.

This also gives an exact formula for the part of $\mathcal C_X$
containing at least one prime in $\mathcal B$. Put

$$
 F_\ell(c)=\sum_{s\mid c}\Lambda^-(\ell s),
$$

where the coefficient is zero off the odd squarefree sieve
support. Only the primes of $c$ below $X^{.11355}$ enter
$F_\ell$. The part in question, including the singletons, equals

$$
 \frac L{\mathfrak S Y}\sum_{a,b,c}w(a,b,c)
 \sum_{\ell\in\mathcal B}
 \left(\mathbf1_{\ell\mid c}-\frac1{\ell-1}\right) F_\ell(c).
 \tag{12}
$$

Indeed for $r=\ell s$ the sum of the tests containing $\ell$ is
$\eta_\ell(c)\sum_{j\mid s}\eta_j(c)=\eta_\ell(c)\varphi(s)\mathbf1_{s\mid c}$. Divide by
$\varphi(r)$, use uniqueness of the large prime and sum.
The model mean of $F_\ell$ is $(\ell-1)\gamma_\ell$, so
subtracting that constant inside (12) leaves exactly the mixed
part involving the band. Equation (11) controls the model means.
It gives no pointwise sign assertion about $F_\ell(c)$.
Equation (12) leaves a concrete correlation between a large prime
divisor and a function of much smaller divisors. Terms of (6)
using only primes at most $X^{.1929}$ form a separate remainder.

The [large-prime correlation estimate](BAND_CORRELATION.md)
uses this separation to bound the sum of absolute values of
the individual prime contributions to (12) by $91$ in the limit.
It also gives a sharper comparison sequence for the full
remainder, reducing the bound in (10) to $660$.

## 6. Verification

[The Lean module](BitstringSieve/ParitySieve.lean) treats the
prime sets of squarefree divisors as finite sets. The weight $w(c)$
there can include the sum over $a,b$. The proofs include

* `signed_misses`, `disjoint_sign`, `forward` and `inverse` for
  (4) and (5) with the observed mass.
* `decompose`, `high_zero`, `transfer` and `upper_transfer` for
  the finite mask and transfer of the limsup once the errors vanish.
* `distribution`, `sector`, `sieve_margin` and `positive_supply`
  for exponent margins and the sufficient lower bound.
* `residual_sub`, `complement_bound`, `complement_constant`,
  `even_cover` and `diagonalize` for the finite algebra of the
  complementary upper estimate and the two majorant factors.

The distribution theorem, linear sieve, analytic summations,
application to the prescribed family and limiting bounds are on
paper. The project audit concerns the Lean proofs only.

[The Python test](checks/test_parity_sieve.py) verifies the two
transforms, the mask, (12), the sign on subtracting samples, finite
Selberg coefficients and the rational comparisons. It uses exact
integer powers for three actual positions in Section 1 at $X=10^{20}$
with $a=10501$, $b=11617$, $p=12601$.

| $q$ | $j$ | $f$ | $c=(pqjf-2)/(ab)$ | Fifth-root sieve |
|---:|---:|---:|---:|---|
| 40283 | 109619 | 919147 | $243709\cdot1720289$ | retained |
| 40387 | 134341 | 750679 | $389\cdot1081521607$ | excluded |
| 41351 | 142897 | 815819 | $497947214423$ | retained |

The tests use explicit signed sample coefficients to exercise the
algebra. They do not approximate Iwaniec's asymptotic remainder.
Run `lake build` in this directory and
`python3 -B checks/test_parity_sieve.py` for the finite checks.
