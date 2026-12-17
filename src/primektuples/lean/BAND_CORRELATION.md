# Large and small prime divisors in the signed correlation

This continues [equation (12) of the signed sieve calculation](PARITY_SIEVE.md#5-what-would-close-the-estimate).
All limits use the same narrow prime intervals and the same fixed
Iwaniec lower weights as there. Write $L=\log X$ and
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ over primes.

## Results

For $\mathcal B=\{\ell\text{ prime}:X^{.1929}<\ell\le X^{.2}\}$
let $C_X(U)$ denote the contribution to (12) of any $U\subseteq\mathcal B$.
Put $C_\ell=C_X(\{\ell\})$, with the normalization in (4).
The new bound permits an absolute value **after summing over the
cofactors for each prime**.

$$
 \boxed{\limsup_{X\to\infty}\sum_{\ell\in\mathcal B}|C_\ell|<91.} \tag{1}
$$

Thus the bound also holds with any coefficients of modulus at most
one on the different band primes. The subset may depend on $X$.
Section 7 gives a smaller bound of $.394$ for sufficiently sparse
subsets when the lower sieve precision is chosen as specified there.
We also obtain a new upper bound on the **full** normalized
remainder $\mathcal R_X$ from [the previous note](PARITY_SIEVE.md#1-counts-normalization-and-signs),

$$
 -9\le\liminf\mathcal R_X\le\limsup\mathcal R_X<660. \tag{2}
$$

The lower bound is unchanged. The earlier full upper bound was
$2\,410\,000$. The sufficient upper constant $0.40$ remains open.
The contribution in (1) can have either sign, and terms without
a tested prime in $\mathcal B$ also occur in (2).

The [follow-up with the exact quotient condition](FACTOR_CONTRAST.md)
uses signed cancellation to reduce the upper bounds in (1) and (2)
to $27$ and $570$, respectively.

These are paper proofs. [BandCorrelation.lean](BitstringSieve/BandCorrelation.lean)
verifies the finite inequalities and the constant comparisons
specified in Section 8.

## 1. The setup

Use $t=pqjf=abc+2$ with $a,b,p,q,j,f$ prime, and put $P=\log_X p$,
etc. The ranges are half open.

| Prime | $a$ | $b$ | $p$ | $q$ | $j$ |
|---|---|---|---|---|---|
| Lower exponent | .201 | .203 | .205 | .230 | .250 |
| Upper exponent | .202 | .204 | .206 | .240 | .260 |

Use only the full intervals of ratio $1.01$ on $p,q,j$, starting at
the left endpoints. For a cell with left endpoints $p_0,q_0,j_0$
take $f\in[X/(2p_0q_0j_0),.6X/(p_0q_0j_0))$. Let $\mathcal T$ be
the set of $t$ so obtained. The prime intervals on $t$ are disjoint,
and each product has a unique representation. Put

$$
 w(a,b,c)=\mathbf1_{abc+2\in\mathcal T},\qquad
 Y=|\mathcal T|\sum_{a,b}\frac1{(a-1)(b-1)}\asymp X/L.
$$

Write $z=X^{.2}$, $D=X^{.42}$. Sieve primes are odd primes
$\le z$ and all sieve divisors $r$ are squarefree products of
these primes. All weights on $c$ are supported on odd integers.
We absorb the rounding of prime thresholds into the convention
of including the upper endpoint. Let $\Lambda(r)$ be the sum of
the fixed 1-bounded well-factorable coefficients of level $D$
in the lower sieve, with the sign below. It is zero off this support
and is bounded by a fixed constant depending on the precision.

For any nonnegative sequence $V$ of main mass $Y_V$ use

$$
 R_V(r)=\sum_{a,b,c} V(a,b,c)\mathbf1_{r\mid c}-Y_V/\varphi(r),
 \qquad T(V)=\sum_r\Lambda(r)R_V(r).
$$

Write $S(V)$ for the mass with no sieve prime dividing $c$.
We use the same [Iwaniec linear sieve in the form of Matomäki and
Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30) as in
[the preceding calculation](PARITY_SIEVE.md#which-weights),

$$
 S(V)\ge .45\,\mathfrak S Y_V/L-T(V). \tag{3}
$$

This requires the fixed, sequence-independent coefficients from the
sieve construction, with precision sufficiently small. The level,
primes and reference densities are unchanged even on artificial
sequences. The reference densities need not describe the actual
frequencies accurately for the inequality to hold. The discrepancies
then record their difference. We will apply (3) to finite probability
laws on divisibility patterns, realized by putting the probability of
each pattern on the odd integer equal to the product of its primes.

With $g_\ell=1/(\ell-1)$ define

$$
 F_\ell(c)=\sum_{s\mid c}\Lambda(\ell s),\quad
 \gamma_\ell=\sum_{\ell\mid r}\Lambda(r)/\varphi(r),\quad
 \Gamma(U)=\frac{L}{\mathfrak S}\sum_{\ell\in U}\gamma_\ell.
$$

Thus

$$
 C_X(U)=\frac{L}{\mathfrak S Y}
    \sum_{a,b,c} w(a,b,c)\sum_{\ell\in U}
        (\mathbf1_{\ell\mid c}-g_\ell)F_\ell(c). \tag{4}
$$

By the previous small-modulus estimate
$\mathcal R_X=LT(w)/(\mathfrak S Y)+o(1)$.

## 2. Negative terms are negligible on actual hits

This is where separation of the primes is essential.
If the two largest primes of a supported $r$ are $p_1>p_2$,
then $p_1p_2^2\le D$. Otherwise split the level just below $p_2$.
Both primes would have to enter the other factor, which is too
small. This applies to every well-factorable component separately.
Consequently at most one band prime occurs, and in $F_\ell(c)$
all the other primes are below $X^{.11355}$.

Put $s=s(c)=\prod_{p\mid c,\ 2<p<X^{.11355}}p$. Thus
$F_\ell(c)=F_\ell(s)$ for all $\ell\in\mathcal B$. We need no
assumption of pointwise positivity. For a fixed $s$ apply (3) to
the unit mass at $s\prod_{\ell\in H}\ell$ for any subset $H$ of
the band. Its signed error is

$$
 \sum_{r\mid s}\Lambda(r)-\sum_r\Lambda(r)/\varphi(r)
       +\sum_{\ell\in H}F_\ell(s).
$$

The surviving mass is at most one. Since
$\sum_{r\le D}1/\varphi(r)\ll L$, choosing $H$ to consist of
precisely the negative coefficients proves

$$
 \boxed{\sum_{\ell\in\mathcal B} F_\ell(s)^-\ll L+\tau(s),}
 \qquad v^-=\max(-v,0). \tag{5}
$$

The bound has no factor counting band primes. Taking a test at
each $\ell$ separately would lose this feature.

Let $V$ be any weight bounded by $X^{o(1)}$ on $a,b$ in the
stated ranges and $1\le c\le X/(ab)$. For fixed $a,b,s,\ell$ the
conditions $s(c)=s$ and $\ell\mid c$ imply $s\ell\mid c$.
There are at most $X/(ab s\ell)$ possibilities. Therefore

$$
 \sum_{a,b,c}|V|\sum_{\ell\in\mathcal B}
    (\mathbf1_{\ell\mid c}+g_\ell) F_\ell(c)^-
       \ll X^{1-.1929+o(1)}. \tag{6}
$$

For the hit part use (5), $1/\ell<X^{-.1929}$, and sum over
$s$ with weight $1/s$. For the density part use
$\max g_\ell\ll X^{-.1929}$ directly in (5).
The divisor bound $\tau(s)=X^{o(1)}$ is uniform here.
In particular both terms are negligible in units of $Y/L$.

## 3. A parity bound for the model means

Forcing a hit at $\ell$ in the independent model with hit
probabilities $g_p$ gives $(\ell-2)\gamma_\ell\ge.45\mathfrak S/L$
by (3). In particular all $\gamma_\ell$ are positive. We will
sharpen [the earlier upper estimate (11)](PARITY_SIEVE.md#a-sign-and-mass-bound)
from $e^{-\gamma}/.1929-.45$ (about $2.46$) to

$$
 \boxed{\limsup\Gamma(\mathcal B)\le
   \frac{2}{.42}\log\left(\frac{.42}{.1929}-1\right)-.45
   <.328.} \tag{7}
$$

Use the [Selberg parity construction explained by Tao, Section 1](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
Fix $.42<\alpha<.43$ and $N=X^\alpha$. Give odd $n\le N$ mass
proportional to $1+\lambda(n)$, where $\lambda(n)=(-1)^{\Omega(n)}$
is the Liouville function. The total before normalizing is
$N/2+O_A(N/L^A)$. For odd $d\le D$,

$$
 \Pr(d\mid n)=d^{-1}(1+O_A(L^{-A})).
$$

Indeed $N/d\ge X^{\alpha-.42}$, so the prime number theorem for
the Liouville function gives arbitrary logarithmic saving uniformly.
For odd integers only, subtract the even terms using
$\lambda(2m)=-\lambda(m)$.

First delete the hits at every prime in $U\subseteq\mathcal B$.
For each remaining sieve prime independently add a hit with
probability $1/(p-1)^2$, taking the union with its divisibility
event on $n$. The adjusted local probability in the ideal model is

$$
 \frac1p+\left(1-\frac1p\right)\frac1{(p-1)^2}
     =\frac1{p-1}.
$$

For $r$ avoiding $U$, condition on the added hits on primes dividing
$r$ and apply the estimate for the remaining divisor. This is a
positive mixture, so the same relative error holds, uniformly in
$r$. For $r$ meeting $U$ its discrepancy is $-1/\varphi(r)$.
By uniqueness of the band prime the total signed remainder is
$-\sum_{\ell\in U}\gamma_\ell+o(1/L)$. There is no need to change
the sieve weights or estimate a new distribution error at exponent
$.83$.

For $U=\mathcal B$, a surviving $n$ has no prime divisor at most
$X^{.1929}$. Even parity leaves only 1 and semiprimes. More
generally for $U=\{\ell:X^b<\ell\le z\}$ with $.1929\le b\le.2$,
the number of such semiprimes is

$$
 (1+o(1))\,\frac{N}{\alpha L}
     \log\left(\frac{\alpha}{b}-1\right).
$$

Count the smaller prime up to $\sqrt N$ and the larger by the
prime number theorem. The integral is
$\int_b^{\alpha/2}dt/(t(\alpha-t))$ and the lower endpoint
subtraction on the larger prime is $O(N/L^2)$. The even weight
and normalization give a factor $4/N$. The probability of no
extra hit tends to $\mathfrak S/2$. Apply (3) and take
$\alpha\downarrow.42$ to obtain (7), with $.1929$ replaced by
$b$ for the shorter band.

For an arbitrary subset $U$ there is a useful refinement. Semiprimes
with both factors at most $z$ contribute at most $O(z^2)=o(N/L)$
to the count. Every other surviving semiprime either has both primes
above $z$, or its smaller prime $\ell$ is in $U$ and its larger prime
exceeds $z$. In the second case count the larger prime up to $N/\ell$.
Dropping its lower endpoint costs at most another $O(z^2)$ in total. The extra-hit product is unchanged up to
$o(1)$ uniformly in $U$. Hence

$$
 \Gamma(U)\le
 \underbrace{\frac{2\log(1.1)}{.42}-.45}_{<.00386}
 +2\sum_{\ell\in U}\frac1{\ell(.42-\log_X\ell)}+o(1). \tag{8}
$$

The bound is uniform by first keeping $\alpha>.42$ fixed, then
using uniform convergence of the summands after weighting by
$1/\ell$. This estimates the concentration of the coefficients
even if one selects primes where the observed discrepancies are
largest.

## 4. A majorant keeping two primes on the product side

We construct a nonnegative $W\ge w$, bounded by $X^{o(1)}$,
with main mass $Y_W$ and

$$
 \frac{Y_W}{Y}\le276.5,\qquad
 \sum_{r\le D}|R_W(r)|=o(X/L^2),\qquad
 S(W)\le(2.834+o(1))\frac{\mathfrak S Y_W}{L}. \tag{9}
$$

The first inequality holds for all sufficiently large $X$.
The earlier majorant forgot all four primes of $t$. Here we
keep $p,q$. The key is to put the divisibility test on $c$ into
a convolution coefficient, leaving the modulus free for $p,q$
and a short upper sieve.

### The interval and sieve square

Fix small positive constants $\delta,\epsilon$. In a $p,q$ cell
of the original mesh, $t$ must satisfy

$$
 .5X\frac{pq}{p_0q_0}\le t<.606X\frac{pq}{p_0q_0}.
$$

Indeed $1\le j/j_0<1.01$. Subdivide the $p,q$ intervals into
a bounded number of intervals of relative width $\le\epsilon$.
For each pair of subintervals use the enclosing interval $I$ in
this display, taking the minimum left endpoint and maximum right
endpoint. Its length for any $p,q$ in them is

$$
 |I|=(.106+O(\epsilon))X\frac{pq}{p_0q_0}.
$$

Write $\bar P,\bar Q$ for the upper exponents of the subintervals.
In this cell take

$$
 y=L^{10},\qquad R_0=X^h,\qquad
 h=(.5-\bar P-\bar Q-\delta)/2>0.
$$

Use the [two factors of the earlier majorant](PARITY_SIEVE.md#a-majorant-that-preserves-the-small-prime-densities)
with this new $R_0$. To recall the definitions, $B(t)$ is even
inclusion–exclusion through order $2\lceil(\log L)^2\rceil$ on
odd primes up to $y$. For squarefree $d\le R_0$ all of whose
primes exceed $y$, including $d=1$, set

$$
 G=\sum_d\frac1{\varphi(d)},\quad
 \xi_d=\frac{\mu(d)d}{G}\sum_{d\mid s}\frac1{\varphi(s)},\quad
 A(t)=\left(\sum_{d\mid t}\xi_d\right)^2 .
$$

The sum over $s$ uses the same restricted set. We have
$|\xi_d|\le1$, $\xi_1=1$. Both $A,B$ are nonnegative and equal
one on $\mathcal T$. Expand $B(t)A(t)=\sum_{k\mid t} b_k$.
The coefficients are divisor-bounded, on odd squarefree
$k\le X^{2h+o(1)}$. In particular all their prime factors are
smaller than $a,b,p,q$.

Use odd $c$ only and define, with cell-specific $I,A,B$,

$$
 W(a,b,c)=\sum_{p,q}\mathbf1_{abc+2\in I}\,
             \mathbf1_{pq\mid abc+2}\, B(abc+2) A(abc+2).
$$

It dominates $w$, is supported on $c\le X/(ab)$ and is bounded
by a fixed power of the divisor function of $abc+2$.

### Why the distribution theorem applies

We use [Polymath8b, Claim 2.6 and Theorem 2.8](https://arxiv.org/pdf/1407.4897#page=6),
the generalized Bombieri–Vinogradov theorem in its **unconditional**
range below $1/2$. For arbitrary real $\theta_r$ of absolute value
at most one let $H(c)=\sum_{r\mid c,\ r\le D}\theta_r$, with the
sieve support understood. We will also use
$H(c)=\mathbf1_{\text{all primes of }c>z}$.
The sequence on $m=abc$ is a convolution of the prime interval
indicator on $a$ with

$$
 v\longmapsto\sum_{bc=v,\ c\ {\rm odd}}H(c)
$$

where $b$ runs through its prime interval. The latter is bounded
by a fixed divisor power, uniformly in the chosen signs. The
prime interval factor satisfies the required
[Siegel–Walfisz condition](HIT_SPLITS.md#2-why-the-short-factor-matters).
The exponents of the two variables are near $.201$ and $.799$.
The primitive residue is $-2$ at the odd modulus $pqk$, and

$$
 pqk\le X^{\bar P+\bar Q+2h+o(1)}
       =X^{.5-\delta+o(1)}.
$$

The factors $p,q$ are uniquely recovered from $pqk$. In particular
the extra coefficient at this modulus is just $b_k$. We can
therefore make the replacement

$$
 \mathbf1_{abc\equiv-2\bmod pqk}\quad\longrightarrow\quad
          \frac{\mathbf1_{(abc,pqk)=1}}{\varphi(pqk)} \tag{10}
$$

in the sum with the indicated convolution and interval restrictions,
at total signed cost $O_C(X/L^C)$ for any fixed $C$.

Here are details on uniformity in (10).

* There are $O_{\epsilon}(L^2)$ pairs of subintervals. On each,
  cut the two convolution variables into multiplicative intervals
  of ratio $1+L^{-K}$ for sufficiently large fixed $K$. This costs
  only powers of $L$. Cells crossing the endpoints of $I-2$ lie
  in two strips of length $O(X/L^K)$. For the progression side,
  summing the weights at a fixed $m$ costs at most fixed divisor
  powers of $m$ and $m+2$. For the coprime main term it costs a
  divisor power of $m$ times a power of $L$. Cauchy–Schwarz and
  the elementary divisor moment estimates make the strips negligible.
* To absorb the divisor-bounded modulus weight, apply Cauchy–Schwarz
  with measure the absolute discrepancy. The unweighted sum saves
  arbitrary logarithms. The sum weighted by the square of a fixed
  divisor power is $O(XL^{O(1)})$ by counting divisors of $m+2$
  on the progression side and summing reciprocal totients on the
  main term side. The same proof works with arbitrary $\theta_r$.

### Evaluation of the main terms

For the divisor choice of $H$, impose $r\mid c$. In (10) this
requires $(r,pqk)=1$. This is equivalent to $(r,k)=1$, since
$p,q>z$. Both $a,b$ are coprime to $pqk$. Counting odd $c$ in the
interval for fixed $a,b$ gives, after division by $\varphi(pqk)$,

$$
 \frac{|I|}{2ab\,r\,pqk}
 +O\left(\frac{\tau(pqk)}{\varphi(pqk)}\right).
$$

The reciprocal totient in the error is important. The total cost is
$\ll X^{.406+.42}L^{O(1)}$. Let $B_r,A_r$ be the model means of
$B,A$ with all primes dividing $r$ removed, using local density
$1/\ell$. Hence $B_r A_r=\sum_{(k,r)=1} b_k/k$.
Write $B_0,A_0$ for the unrestricted means. Set

$$
 Y_W=\sum_{a,b}\frac1{2ab}\sum_{p,q}\frac{|I|}{pq}B_0 A_0 .
$$

By the [small-prime and Selberg-square estimates](PARITY_SIEVE.md#uniform-errors-through-the-full-level),
uniformly over our cells,

$$
 B_r A_r=B_0 A_0\,\frac r{\varphi(r)}+O(L^4/y),
 \qquad B_0 A_0\le \frac{2+o(1)}{hL}. \tag{11}
$$

In fact $A_0=1/G$ and $G\ge\log R_0\prod_{\ell\le y}(1-1/\ell)$.
Deleting primes $\ell>y$ from the square changes its mean by at most
$O(L^3\sum_{\ell\mid r,\ell>y}1/\ell)$. For $\ell\le y$ the
even truncation has arbitrary logarithmic precision in the model.
The summed error from (11) is $O(XL^5/y)$. Taking $\theta_r$ to
be the signs of $R_W(r)$ gives the absolute remainder assertion of
(9). For $r=1$ the same argument gives arbitrary logarithmic saving
in $R_W(1)$ without the deletion error. Thus $Y_W\ge Y-o(X/L^C)$
for every fixed $C$ by domination and [the estimate for $R(1)$](PARITY_SIEVE.md#which-weights).
If necessary raise $Y_W$ to $Y$ without affecting (9).

## 5. Comparing the main masses

Here and below parameters $\delta,\epsilon$ in Section 4 are
chosen sufficiently small and then fixed. Put
$\kappa=.01/\log(1.01)$, and use independent variables $P,Q,J$
on the indicated exponent intervals with probability densities
proportional to $1/P,1/Q,1/J$, respectively. The ratio from
(11) satisfies, in the limit of arbitrarily fine subdivisions
and $\delta\downarrow0$,

$$
 \limsup\frac{Y_W}{Y}
 \ \le\
 \frac{.106}{.1\kappa}
 \frac{\mathbb E[2/(.5-P-Q)]}
      {\log(26/25)\,\mathbb E[1/(1-P-Q-J)]}. \tag{12}
$$

To see the mesh factors, the sum of $1/p_0$ over primes of a
full $1.01$ cell is asymptotic to $.01/(P L)$. There are
$L/\log(1.01)$ cells per unit of exponent. Thus summing with
$1/p_0$ instead of $1/p$ gives the limiting measure
$\kappa\,dP/P$. Likewise for $q,j$. In $|\mathcal T|$, counting
$f$ gives
$.1X/((1-P-Q-J)L p_0q_0j_0)$ to relative error $o(1)$.
There are three mesh factors. In $Y_W$ there are only two from
$|I|/(pq)$, while the level factor $1/h$ tends to $2/(.5-P-Q)$.
The reciprocal sums over $a,b$ cancel asymptotically. All estimates
are uniform in the full cells since every exponent stays strictly
positive and $.5-P-Q\ge .054$.

For a rational comparison, use
$\kappa>1.0049$, $\log(26/25)>2/51$, and

$$
 \mathbb E[P]>.20549,\quad \mathbb E[Q]>.23490,\quad
 \mathbb E[J]>.25490 .
$$

Indeed the mean on $[l,r]$ is $(r-l)/\log(r/l)$.
Jensen's inequality bounds the denominator expectation below by
$1/.30471$. For the numerator, replacing the decreasing densities
by uniform ones increases the expectation since the function is
increasing in both variables. Under the uniform law put
$z_0=.0595$, $t_0=P+Q-.4405$. Then $\mathbb E[t_0]=0$ and
$\mathbb E[t_0^2]=(.001^2+.01^2)/12$. Use

$$
 \frac1{z_0-t_0}\le\frac1{z_0}+\frac{t_0}{z_0^2}
                   +\frac{t_0^2}{.054 z_0^2}.
$$

The resulting bound on the right of (12) is below $276.223$.
The strict margin up to $276.5$ permits small **fixed** $\delta$
and $\epsilon$ and all sufficiently large $X$. No uniform
distribution estimate as $\delta\to0$ is being assumed.

## 6. The surviving mass of the majorant

Use (10) with the second choice of $H$, so $c$ has no prime
factor at most $z$. Now $(c,k)=1$ automatically. In the model
sum over $k$ replace $1/k$ by $1/\varphi(k)$. This gives the
product $B_* A_*$ with local densities $1/(\ell-1)$ instead of
$1/\ell$ for odd primes. Uniformly,

$$
 \frac{B_*}{B_0}\to\frac{\mathfrak S}{2},
 \qquad A_*=(1+o(1))A_0.
$$

The first assertion follows from the same even truncation and
the Euler product. For the second, primes in the square all
exceed $y$, so for its moduli $k$, $k/\varphi(k)=1+O(L/y)$.
The sum of absolute contributions with density $1/k$ is
$O(L^3)$ and $A_0\gg1/L$. The resulting product $B_* A_*$
is positive. We may therefore drop the remaining restriction
$(c,pq)=1$ for an upper bound **after** summing over $k$.
Also $1/\varphi(pq)=(1+o(1))/(pq)$.

The remaining $c$ interval has endpoints comparable with
$X^{C}$, $C=1-\log_X a-\log_X b\in[.594,.596]$,
and length $|I|/(ab)$. Its rough members are primes and
semiprimes, since $z^3=X^{.6}$. The prime number theorem and the
same semiprime integral as in Section 3 give the uniform count

$$
 \frac{|I|}{abL}\left(
   \frac{1+\log(C/.2-1)}{C}+o(1)\right).
$$

For the semiprime count one can subtract the two cumulative
counts at the interval endpoints. Their exponents differ from
$C$ by $O(1/L)$, and the length is a fixed positive fraction of
their size. Comparing to $Y_W$, the factor $1/2$ for the odd
restriction is now absorbed into $B_*/B_0$. Thus

$$
 S(W)\le\left(\frac{1+\log(1.98)}{.594}+o(1)\right)
                \frac{\mathfrak S Y_W}{L}
       \le (2.834+o(1))\frac{\mathfrak S Y_W}{L}.
$$

This proves the remaining part of (9).

## 7. Putting the bounds together

For $V=w,W$ define $A_V(U)$ and $B_V(U)$ to be the two
**unnormalized** sums in (4), using $\mathbf1_{\ell\mid c}$
and $g_\ell$ respectively, with weight $V$.
The absolute distribution estimate in (9) gives

$$
 A_W(U)=Y_W\sum_{\ell\in U}\gamma_\ell+o(X/L^2),\qquad
 B_W(U)=Y_W\sum_{\ell\in U}\gamma_\ell+o(X/L^2).
$$

For $A_W$ expand $F_\ell$ and use the modulus $\ell s$.
No modulus is repeated since $\ell$ is unique. For $B_W$ use
the modulus $s$ with coefficient
$\sum_{\ell\in U}g_\ell\Lambda(\ell s)=O(1)$ by the reciprocal
prime sum on the band. The two main terms agree because
$\varphi(\ell s)=(\ell-1)\varphi(s)$ on the support.

Apply (6) to $w$ and $W-w$. Each of $A_w(U),B_w(U)$ is between
$-o(X/L^2)$ and $Y_W\sum_{\ell\in U}\gamma_\ell+o(X/L^2)$.
The difference is bounded in absolute value by the length of
that interval. In particular **there is no factor two**. We obtain
uniformly

$$
 |C_X(U)|\le276.5\,\Gamma(U)+o(1).
$$

To obtain (1) split $U$ into the primes with $C_\ell\ge0$ and those
with $C_\ell<0$. Apply the last estimate to each part. Since
$\Gamma$ is additive over disjoint subsets, this gives

$$
 \boxed{\sum_{\ell\in U}|C_\ell|
                 \le276.5\,\Gamma(U)+o(1)} \tag{13}
$$

without a factor two. Use (7) on the full band. This argument
does not allow absolute values inside the sum defining $C_\ell$.

### A consequence for sparse exceptions

For this refinement only, choose the fixed lower weights at the
outset with sufficient precision to use $.4538$ in (3). This is
possible since $2\log(1.1)/.42>.4538$. The preceding results
continue to hold for this choice. In (8) the first term now
becomes less than $.000058$. It follows that for **any** sequence
$U=U_X\subseteq\mathcal B$ with
$\limsup\sum_{\ell\in U}1/\ell\le .00015$,

$$
 \limsup\sum_{\ell\in U}|C_\ell|
 \le276.5\left(.000058+\frac{2\cdot.00015}{.22}\right)<.394 .
$$

For instance all the primes in $(X^{.199971},X^{.2}]$ qualify by
the reciprocal prime sum. The entire band has limiting reciprocal
mass $\log(.2/.1929)>.036$. Applying this small bound separately
on many pieces would accumulate the losses.

### Full signed remainder

For the full signed sum apply (3) to $W-w$, using exactly the
same lower coefficients. As $T(W)=o(X/L^2)$,

$$
 \mathcal R_X+\frac{L S(w)}{\mathfrak S Y}
    \le (2.834-.45)\frac{Y_W}Y+.45+o(1)
    \le659.626+o(1).
$$

This proves (2). The bound on (4) and this bound on the full
remainder overlap, so they cannot be added as independent gains.

### The remaining analytic question

The comparison proves positivity up to negligible errors of the
two weighted sums separately. The next issue is their difference.
In particular, for the full band it would be enough to prove
$A_w(\mathcal B)\le B_w(\mathcal B)+o(X/L^2)$ to dispose of
the positive contribution of (4). The majorant by itself has
equal main terms for these two sums, but separate domination can
lose almost that entire common mass. A signed estimate for the
discarded $j,f$ factorization condition, with $p,q$ retained,
would address this loss. Even perfect cancellation in (4) would
leave correlations involving only primes below the band.

## 8. Verification

[The Lean module](BitstringSieve/BandCorrelation.lean) proves
the following finite steps.

* `two_primes` and `separation` give the size restriction from
  support at every factorization of the level.
* `single_test`, `affine`, `subset_floor`, `negative_budget`,
  `fiber_card` and `count_loss` give the subset and counting
  argument underlying (5) and (6).
* `local_correction`, `parity_range`, `forbid` and `log_band`
  verify the local probability adjustment, exponent range, sign
  and numerical comparison for the parity model.
* `reverse_room`, `reverse_density`, `reciprocal`, `ratio_check`
  and `rough_mass` check the reverse exponents, the cancellation of
  the totient, the reciprocal inequality and constant comparisons.
* `dominate`, `correlation`, `upper_reverse` and `final_bounds`
  prove the finite transfers in Section 7.

The external sieve and distribution results, the prime number
theorem, the estimates of the analytic sums and the limit arguments
remain on paper. In particular the Lean audit does not certify
the asymptotic estimates.

[The independent Python checks](checks/test_band_correlation.py)
use rational arithmetic for the model probabilities, subset
losses, logarithmic bounds, numerical comparisons and complete
residue counts. They include sample coefficients of both signs
and use the [three exact cofactor examples](checks/test_parity_sieve.py).
Run `lake build` here and `python3 -B checks/test_band_correlation.py`.
