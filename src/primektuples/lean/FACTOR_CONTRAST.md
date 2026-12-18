# Signed cancellation with the exact factorization of the quotient

This continues [the large-prime calculation](BAND_CORRELATION.md) for
[the original equation (12)](PARITY_SIEVE.md#5-what-would-close-the-estimate).
Keep the same prime intervals, lower coefficients and normalizations.
The bounds below hold for the original precision giving $.45$ in the
lower sieve. There is no need to change the weights.

| Quantity | Previous upper bound | New upper bound |
|---|---:|---:|
| $\limsup\sum_{\ell\in\mathcal B}|C_\ell|$ | $91$ | **$27$** |
| $\limsup\mathcal R_X$ | $660$ | **$570$** |

Here $\mathcal B$ consists of primes $X^{.1929}<\ell\le X^{.2}$,
$C_\ell$ is the normalized contribution at $\ell$ in (12), and
$\mathcal R_X$ is the full normalized signed remainder for
$X^{.19}<r\le X^{.42}$. Absolute values in the first line come
**after summation over the cofactors**. These bounds overlap. The
sufficient upper bound $.40$ on the full remainder remains open.

The key is to retain $p,q$ on both sides and use the exact condition
on $jf$ in a signed difference. A short upper sieve has the same
normalized mean on both sides. Subtracting it lets us replace a large
part of the comparison cost by the cost on the original sequence.
Sections 3 and 4 identify how much can be subtracted. These are
unconditional analytic arguments on paper. [Section 8](#8-verification)
describes the finite Lean proofs and independent checks.

## 1. Keeping the two prescribed primes

Use $L=\log X$, $D=X^{.42}$, $z=X^{.2}$ and
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ over primes.
The positions satisfy $t=abc+2$, with $c$ odd and $a,b$ prime in
the exponent intervals $[.201,.202),[.203,.204)$. Uppercase letters
denote exponents to base $X$. In particular $C=1-A-B$ lies in
$[.594,.596]$ and $c$ is comparable with $X^C$.

Use the [same comparison $W$](BAND_CORRELATION.md#4-a-majorant-keeping-two-primes-on-the-product-side),
but leave the summation indices $p,q$ visible. Thus $i=(a,b,c,p,q)$,
$p,q$ are primes in the full mesh cells of ratio $1.01$ on
$[.205,.206),[.230,.240)$, and
$W_i=\mathbf1_{t\in I}\mathbf1_{pq\mid t}B(t)A(t)$ with the interval,
presieve and Selberg square of that construction. On its support set

$$
 J_i=\mathbf1_{\{t/(pq)=jf\text{ with the prescribed primes }j,f\}}.
$$

This means that $j$ lies in a full mesh cell on $[.250,.260)$
and $X/(2p_0q_0j_0)\le f<.6X/(p_0q_0j_0)$, using cell left
endpoints. Set $J_i=0$ off the support. On a match both sieve
factors equal one. The disjoint ranges give a unique match, so
$\sum_{p,q}W_iJ_i=w(a,b,c)$ exactly.

Write $Y$ and $Y_W$ for the [original and comparison main masses](BAND_CORRELATION.md#5-comparing-the-main-masses).
Let $\rho=Y_W/Y\in[1,276.5]$ for large $X$ and $\theta=1/\rho$.
Use the same denominator for both functionals,

$$
 [H]_W=\frac{L}{\mathfrak S Y}\sum_i W_i H_i,\qquad
 [H]_w=[JH]_W,\qquad
 \Delta(H)=[(J-\theta)H]_W .
$$

In particular the signed filter involves the actual quotient at each
retained $p,q$. Distribution is used **in aggregate** over $p,q$.
We do not claim a uniform estimate on individual prime pairs.

## 2. A test whose signed contribution vanishes

Put $b_0=.22/3$ and $I_b(c)=\mathbf1_{P^-(c)>X^b}$, where $P^-$
is the least prime factor and $P^-(1)=\infty$. There is a function
$U(c)$ satisfying

$$
 U\ge I_{b_0},\qquad \Delta(U)=o(1),\qquad
 [U]_w=\theta[U]_W+o(1)\le9.222+o(1). \tag{1}
$$

To see this use the upper half of the [Iwaniec sieve in
Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30)
at level $X^{.2169}$, with odd sieve primes up to $X^{b_0}$.
As in the [choice of lower weights](PARITY_SIEVE.md#which-weights)
take the fixed sequence-independent construction. Apply it to a
unit mass, with main mass one. Since $2<.2169/b_0<3$ and
$2/.2169<9.222$, sufficiently small fixed upper-sieve precision
allows the following pointwise upper bound for all large $X$,

$$
 U(c)=9.222\,\mathfrak S/L+
       \sum_d \lambda^+(d)(\mathbf1_{d\mid c}-1/\varphi(d)).
$$

Here $\lambda^+$ is a fixed finite sum of well-factorable weights
at this level on the indicated squarefree support. In the exact
sample the [forward distribution argument](PARITY_SIEVE.md#3-proof-of-the-cancellation-in-6)
splits each weight at $.048,.1689$. It keeps $p$ on the short side
of the convolution and **all three primes $q,j,f$** on the other
side. The two exponent tests are bounded by $.9998,1.9998$ in
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20).
In the comparison sample the absolute error estimate
[(9) in the preceding note](BAND_CORRELATION.md#4-a-majorant-keeping-two-primes-on-the-product-side)
applies. The constant term uses the corresponding mass estimates
at $d=1$. Thus both discrepancy terms are $o(1)$ in our units and
the constant terms cancel in $\Delta$. The same cancellation works
for any fixed finite sum of these short well-factorable tests.

For the band score below $[H]_W=o(1)$, so for bounded $k$,

$$
 [H]_w=\Delta(H-kU)+o(1). \tag{2}
$$

Here is the one-sided estimate that makes (2) useful. Suppose
$H\le G+e$, $R\le G+e$, $R\le Q+E$, where $Q=kU$ and $e,E\ge0$.
Then

$$
 \boxed{[H]_w\le\Delta(Q)+\theta[Q]_W+
                     [G-R+E+2e]_W.} \tag{3}
$$

Indeed $H-Q\le G-R+E+2e$ and the right side is nonnegative.
Multiply the left side by $J\in[0,1]$ and sum. This is the step
that charges the short test at its **exact-sample** cost while
subtracting $R$ at its **comparison-sample** value. Bounding
$J$ by one before the subtraction loses that improvement.

## 3. Calibrating the lower weights

Use the original lower coefficients $\Lambda$ with the sign from
[(3) of the previous note](BAND_CORRELATION.md#1-the-setup).
Define

$$
 m=.45\,\mathfrak S/L+\sum_r\Lambda(r)/\varphi(r)-\Lambda(1),
 \qquad
 D_-(c)=I_{.2}(c)-m+\sum_{1<r\mid c}\Lambda(r).
$$

The unit-mass lower sieve gives $D_-\ge0$ on every odd integer.
The value of its lower test on the empty pattern is $m$, so
$m\le1$. On any nonempty pattern the lower test is nonpositive.
In particular $\Lambda(\ell)\ge m$ for every sieve prime $\ell$.

A near-extremal sample gives a useful **lower** bound on $m$.
Use the [even-parity probability law](BAND_CORRELATION.md#3-a-parity-bound-for-the-model-means)
with no hits deleted. It samples odd $n\le X^\alpha$ with weight
$1+(-1)^{\Omega(n)}$, then independently adds hits with probability
$1/(p-1)^2$. Take $.42<\alpha<.43$ fixed. The expected lower test
is $.45\,\mathfrak S/L+o(1/L)$ by the uniform divisor estimates
there. It is at most $m$ times the probability of the empty pattern.
The latter, in units of $\mathfrak S/L$, is asymptotic to
$2\log(\alpha/.2-1)/\alpha$ by the semiprime count. Hence

$$
 \liminf m\ \ge\ \frac{.45}{2\log(1.1)/.42}>.991 .
$$

First take the liminf for each fixed $\alpha$, then let
$\alpha\downarrow.42$. Equivalently choose $\alpha$ close enough
that for large $X$ the two normalized quantities are at least
$.4499$ and at most $.4539$, respectively. We may use
$\kappa=.991$ as a common lower bound for $m$ and the singletons.

## 4. A larger region with a guaranteed contribution

Write $e_\ell=\log_X\ell$, $b_\ell=(.42-e_\ell)/3$,
$g_\ell=1/(\ell-1)$, $h_\ell=\mathbf1_{\ell\mid c}$ and
$F_\ell(c)=\sum_{s\mid c}\Lambda(\ell s)$. Put $I_\ell=I_{b_\ell}$,
so $b_0\le b_\ell<.0757$. We will prove

$$
 \boxed{\left[\sum_{\ell\in\mathcal B}(h_\ell+g_\ell)
               (\kappa I_\ell-F_\ell)^+\right]_W=o(1).} \tag{4}
$$

The earlier [negative-part bound](BAND_CORRELATION.md#2-negative-terms-are-negligible-on-actual-hits)
proves this off $I_\ell=1$. The new point is the strictly positive
floor on the larger region $I_\ell=1$.

For any three distinct primes $p>q>r$ in a supported divisor,
$pqr^2\le D$. Split the level just below $r$. All three primes
must enter the other factor, then let the split tend up to $r$.
This uses well-factorability separately on each component.
The two-prime version gives $pq^2\le D$. Consequently on $I_\ell=1$

$$
 F_\ell(c)=\Lambda(\ell)+
     \sum_{\substack{v\mid c,\ v\ {\rm prime}\\
                     X^{b_\ell}<v<X^{.11355}}}\Lambda(\ell v).
$$

Two primes in the sum would give a product with
$\ell v_1v_2^2>D$ for $v_1>v_2$, so no higher term can occur.
Several of the displayed linear terms can still contribute.

### Negative coefficients on the medium primes

Let $M$ bound $|\Lambda|$ and write $x^-=\max(-x,0)$. We claim

$$
 \sum_{\ell\in\mathcal B}\frac1\ell
 \sum_{X^{b_\ell}<v<X^{.11355}}\frac{\Lambda(\ell v)^-}{v}=o(1)
 \quad(v\text{ prime}). \tag{5}
$$

Fix $\varepsilon>0$. Call $v$ bad for $\ell$ when it lies in the
indicated range and $\Lambda(\ell v)\le-\varepsilon$. Choose a
fixed integer $k$ with $k\varepsilon\ge M+1$. Any fixed set $T$
of $k$ distinct columns can be bad for at most $M2^k+1$ rows.
Indeed let $A$ be all such rows and test the lower inequality at
the product of $T$ and $A$. At most one band prime occurs in a
supported divisor. For each $\ell\in A$ its contribution is
$\Lambda(\ell)+\sum_{v\in T}\Lambda(\ell v)\le-1$.
Terms supported on $T$ alone have total absolute value at most
$M2^k$. On this nonempty pattern the sum over nontrivial divisors
must be at least $m$. This proves the cap.

Give the rows weights $1/\ell$ and all prime columns
$X^{b_0}<v<X^{.11355}$ weights $1/v$. Both total weights are
bounded and the column total is below one for large $X$ by the
reciprocal prime sum. For fixed $\delta>0$ take the rows of bad
column weight at least $3\delta$. Removing fewer than $k$ columns
still leaves weight at least $2\delta$ on every such row for large
$X$. Average over columns with their weights. Some new column is
bad on at least a fraction $\delta$ of the current row weight.
Retain these rows and repeat $k$ times. If the starting row weight
was $a>0$, the common columns now have row weight at least
$\delta^k a$, hence

$$
 \delta^k a\le(M2^k+1)X^{-.1929}.
$$

The other rows have bad column weight below $3\delta$. First let
$X$ tend to infinity, then $\delta$ tend to zero. This proves
negligible weighted mass for every fixed $\varepsilon$. Bounded
total weight and $|\Lambda|\le M$ give (5) on letting
$\varepsilon$ tend to zero. No rate uniform in $k$ is needed.

For (4) it remains to transfer (5) to the rough cofactors. On
$I_\ell=1$ the deficit is at most the sum of the negative parts in
the displayed formula for $F_\ell$. For each pair $(\ell,v)$
one must have $v\mid c$ and, for the hit term, $\ell v\mid c$.
After division by either product the remaining integer is still
$X^{b_0}$-rough and has exponent at least
$.594-.2-.11355+o(1)$. Section 5 gives an upper bound of a
constant times $1/(vL)$ or $1/(\ell v L)$ for the corresponding
fraction of the interval. Use that comparison **once on the
aggregate nonnegative test**, then (5), to get (4). This avoids
multiplying the distribution error by the number of prime pairs.

## 5. Counting the recovered part in the comparison

We need the reverse distribution calculation for a slightly wider
class of tests. Let $H(c)$ be supported on $I_{b_0}=1$, bounded by
a fixed divisor power, and independent of $a,b,p,q$. In each
comparison cell, for each $a,b$, put
$\mathcal I=(I-2)/(ab)$ and let

$$
 d_{\mathcal I}(H)=\frac{L}{|\mathcal I|}
                      \sum_{c\in\mathcal I} H(c).
$$

If these quantities are bounded, $[H]_W$ equals $\rho$ times
a positive weighted average of $d_{\mathcal I}(H)$, up to $o(1)$.
The weights are the individual main masses
$|I| B_0 A_0/(2abpq)$ defining $Y_W$, normalized by their sum.
The negligible adjustment of $Y_W$ there is harmless.

Indeed in [the reverse convolution](BAND_CORRELATION.md#why-the-distribution-theorem-applies)
insert $H(c)$ in the coefficient at $bc$. The prime factor $a$
supplies the Siegel–Walfisz condition as before. The moduli $pqk$
are below $X^{1/2-\delta+o(1)}$, so
[Polymath8b, Claim 2.6 and Theorem 2.8](https://arxiv.org/pdf/1407.4897#page=6)
apply unconditionally. The same dyadic subdivision, boundary strips
and divisor moment estimates are uniform for these coefficients.
All prime factors of $k$ have exponent at most $.0325+o(1)$,
less than $b_0$. Thus $(c,k)=1$. Summing the main term over $k$
gives $B_* A_*=(\mathfrak S/2+o(1))B_0 A_0$ as in
[the surviving mass calculation](BAND_CORRELATION.md#6-the-surviving-mass-of-the-majorant).
Imposing $(c,pq)=1$ removes at most
$X^{o(1)}(|\mathcal I|/p+|\mathcal I|/q+2)$ in absolute weight.
This is negligible even after multiplying the average by $L$.
Finally $\varphi(pq)\sim pq$. This proves the assertion. It will
be used only on nonnegative tests.

### Uniform rough counts

For $b$ bounded away from zero and an interval comparable in
location and length to $X^d$ the fraction of $X^b$-rough integers is

$$
 \frac{\omega(d/b)+o(1)}{bL},\qquad
 \omega(u)=1/u\ (1\le u\le2),\qquad
 u\omega(u)=1+\int_1^{u-1}\omega(v)\,dv\ (u\ge2). \tag{6}
$$

Here $d/b$ stays in a compact subset of $(1,\infty)$. This is
[Buchstab's rough-number estimate](https://www.sciencedirect.com/science/article/pii/S0022314X24000349)
at two endpoints. For this range it also follows directly by
induction. In the cumulative count up to $x$ take the primes first,
then split the composites by their least prime $v$ from $X^b$
through $\sqrt x$. Discarding multiples of $v^2$ costs
$O(x/X^b)$. For the quotient $x/v$ the parameter is
$\log x/\log v-1$. Exclude the strip where this is below
$1+\eta$ at a cost $O(\eta x/L)+o(x/L)$ by counting prime quotients
and summing $1/v$. On the rest use the preceding induction range
and the prime number theorem. The change of variable
$u=\log x/\log v-1$ gives the integral in (6). Let $\eta$ decrease
to zero. This proves uniformity by induction over bounded ranges.
The endpoint exponents in each interval differ from $d$ by $O(1/L)$.

We use two elementary numerical bounds,

$$
 \omega(u)\ge .56\quad(u\ge3),\qquad
 \omega(u)\le .568\quad(2\le u\le3).
$$

On $[2,3]$ use $(1+\log(u-1))/u$. The tangent to the numerator
at $2.76$ proves the upper bound. On the mesh $u_j=2+j/20$,
$0\le j\le20$, concavity of the numerator bounds the quotient
below by the smaller of the two endpoint values on each piece.
The sum of the resulting deficits below $.56$, multiplied by $1/20$,
is below $.012$. This is less than $1+\log 2-3(.56)$.
Integrating the recurrence therefore gives the lower bound on
$[3,4]$, and then successively on all later unit intervals.
The [rational checks](checks/test_factor_contrast.py) enclose these
logarithms by the series for $2\operatorname{atanh}((x-1)/(x+1))$.

### Single and repeated hits

Partition the band arbitrarily into $\mathcal P,\mathcal N$,
which may vary with $X$. Set

$$
 R_0(c)=\sum_{\ell\in\mathcal P}h_\ell I_\ell+
         \sum_{\ell\in\mathcal N}g_\ell I_\ell,\qquad
 N(c)=\sum_{\ell\in\mathcal B}h_\ell,\qquad
 E_0(c)=I_{b_0}\binom{N(c)}2 .
$$

For a hit divide $c$ by $\ell$, leaving exponent $C-e_\ell$.
For the density term use the interval itself. Both arguments
of $\omega$ exceed $5$ since $.594-.2>5(.0757)$.
As $\ell>X^{b_\ell}$ the roughness test on the quotient is
equivalent to that on $c$. Thus uniformly in the partition,

$$
 [R_0]_W\ge \rho\,3(.56)\mathcal I_1+o(1),\qquad
 \mathcal I_1=\int_{.1929}^{.2}\frac{du}{u(.42-u)}
 =\frac1{.42}\log\frac{.2\cdot.2271}{.1929\cdot.22}>.16168 . \tag{7}
$$

Here $g_\ell=1/\ell+O(1/\ell^2)$ and the prime sum converges by
partial summation. The same counts with a bounded upper estimate
justify the transfer after (5).

For two distinct hits divide out their product. The remaining
exponent lies in $[.194,.2102]$ and dividing it by $b_0$ gives
a parameter strictly between two and three. Since
$\sum_{\ell\in\mathcal B}g_\ell\to\log(.2/.1929)<.03615$,

$$
 [E_0]_W\le \rho\,\frac{.568}{b_0}\frac{.03615^2}2+o(1)
             \le .00507\rho+o(1). \tag{8}
$$

All these calculations use the same test across the retained
prime pairs. Equation (6) is applied to ordinary intervals only
after the progression estimate.

## 6. The signed correlation

Take $\mathcal P$ to consist of the primes with $C_\ell\ge0$ and
$\mathcal N$ its complement. Write

$$
 H=\sum_{\ell\in\mathcal B}\operatorname{sgn}_+ (C_\ell)
                    (h_\ell-g_\ell)F_\ell,\qquad
 G=\sum_{\ell\in\mathcal P}h_\ell F_\ell+
       \sum_{\ell\in\mathcal N}g_\ell F_\ell ,
$$

where the sign at zero is $+1$. Then $[H]_w=\sum|C_\ell|$.
By the [two equal comparison means](BAND_CORRELATION.md#7-putting-the-bounds-together)
$[H]_W=o(1)$ and $[G]_W=\rho\Gamma(\mathcal B)+o(1)$, with

$$
 \limsup\Gamma(\mathcal B)\le
 \frac{2}{.42}\log(.42/.1929-1)-.45 < .32724 .
$$

Use (3) with $R=\kappa R_0$, $E=\kappa E_0$ and
$Q=\kappa(1+\sum_{\mathcal N}g_\ell)U$. For $e$ use the sum
inside (4). It bounds both $H-G$ and $R-G$. To check $R\le Q+E$,
on a rough cofactor use $N\le1+\binom N2$ and $I_\ell\le I_{b_0}$.
Off this region $R=0$. Hence (1), (4), (7) and (8) give

$$
 \begin{aligned}
 \limsup\sum_{\ell\in\mathcal B}|C_\ell|
 &\le276.5\left(.32724-.991(3\cdot.56\cdot.16168-.00507)\right)\\
 &\quad +.991(1+.03615)9.222\\
 &<\boxed{27}.
 \end{aligned} \tag{9}
$$

The positive coefficient of $\rho$ in this upper comparison permits
using $276.5$. The recovered mass in (7) is charged at the
comparison scale. The replacement term on the second line has
no such factor because of the cancellation in (1).

### How much correlation with the factorization remains?

There is also a bound directly on the signed filter $J-\theta$,
split into two parts. Set $D_\ell=F_\ell-\kappa I_\ell$. Then

$$
 \begin{aligned}
 \limsup\sum_{\ell\in\mathcal B}
  |\Delta((h_\ell-g_\ell)D_\ell)|&<16.06,\\
 \limsup\sum_{\ell\in\mathcal B}
  |\Delta((h_\ell-g_\ell)\kappa I_\ell)|&<10.87 .
 \end{aligned}
$$

For the first line choose the partition by the signs of the
contrasts in that line. Define $G_1$ as $G$ with $F_\ell$ replaced
by $D_\ell$ and $G_2$ with the two sets of primes interchanged.
By (4) the negative parts have $W$-mass $o(1)$. By (7) each has
$W$-mean at most $\rho(.32724-.991\cdot3\cdot.56\cdot.16168)+o(1)$.
The desired sum is
$[(J-\theta)G_1+(\theta-J)G_2]_W$. Its upper bound is
$(1-\theta)[G_1]_W+\theta[G_2]_W+o(1)$, a convex combination.
The resulting comparison is $16.0541987424$.

For the second line the absolute contributions in the exact sample
sum to at most $\kappa((1+.03615)9.222+.00507\rho)+o(1)$
by (1) and (8). For the subtracted comparison mean, first choose
the signs of the differences under $W$, then use Section 5 on
the nonnegative hit and density sums for each of the two sign sets. The two rough densities at each $\ell$, after
removing the common $1/(\ell b_\ell)$, differ by at most
$.568-.56+o(1)$. Indeed the upper bound $.568$ propagates from
$[2,3]$ to all $u\ge3$ by the same recurrence. Thus the absolute
comparison cost after multiplication by $\theta$ is at most
$\kappa\,3(.008)\mathcal I_1+o(1)$, with $\mathcal I_1<.16169$.
This gives the second line. Together the two bounds recover
$27$ by the triangle inequality since the original $W$ hit and
density means agree up to a uniform aggregate $o(1)$.

## 7. The full remainder

There is a second use of the same cancellation. By the definition
of $D_-$ and the negligible mass error at $r=1$,

$$
 [D_-]_w=[I_{.2}]_w-.45+\mathcal R_X+o(1),\qquad
 [D_-]_W=[I_{.2}]_W-.45\rho+o(1).
$$

The first identity uses the [small-modulus estimate](PARITY_SIEVE.md#which-weights)
to discard $r\le X^{.19}$. Section 5 gives
$[I_{.2}]_W\le(2.826+o(1))\rho$. Indeed the density in these units
is $(1+\log(C/.2-1))/C$. This decreases on $[.594,.596]$ since
$1/1.97<\log(1.97)$, and its left endpoint value is below $2.826$.

Suppose a sieve prime of exponent $R$ divides $c$ and all other
sieve primes dividing $c$ have exponents strictly above
$b(R)=(.42-R)/2$ and below $R$. Require at least one such other
prime. The two-prime support restriction forbids any term involving
the distinguished prime together with any of the others. Removing
it leaves a nonempty pattern of nonnegative slack. Reinserting it
adds its singleton coefficient, so $D_-(c)\ge\kappa$.

Let $V$ indicate the union of the following two disjoint families,
both with distinct prime factors. All inequalities can be taken
strict for the lower estimates.

1. Three prime factors, of which exactly two are at most $z$.
   Their exponents $R>S$ satisfy
   $.14<R<.2$, $b(R)<S<R$, $R+S<.394$.
   The remaining prime is above $z$ away from the boundary.
2. Four prime factors, the largest of exponent $.176<R<.2$
   and the other three of exponents strictly between $b(R)$ and $R$.

Both families satisfy $D_-\ge\kappa V$ and $V\le I_{b_0}$,
since $b(R)\ge.11$. We claim

$$
 [V]_W\ge \rho(.343+.0108)+o(1). \tag{10}
$$

To compute the density in Section 5 for $k$ prime factors,
integrate $1/(u_1\cdots u_k)$ over the first $k-1$ exponents with
$u_k=C-\sum_{i<k}u_i$. This follows by fixing the first primes
and counting the last in the divided interval by the prime
number theorem. Each reciprocal prime sum gives $du_i/u_i$.
The ordering counts each factorization once. More explicitly,
one may first trim a fixed strip of width $\eta$ from the
linear boundaries, then for large $X$ the actual last exponent
differs from $u_k$ by $O(1/L)$ and satisfies the required inequalities.
All exponents stay bounded away from zero. The strips have volume
$O(\eta)$ uniformly in $C$. Taking $\eta\downarrow0$ gives the
lower integrals. These test densities are bounded above as well
by the count for $I_{b_0}$.

For triples the $(R,S)$ area is

$$
 (.06)(.09)/2-.006^2/4=.002691 .
$$

The subtracted triangle is where $R+S\ge.394$ near the corner
$(.2,.2)$ below the diagonal. The arithmetic-geometric mean
inequality bounds the integrand below by $(3/.596)^3$.
The contribution exceeds $.343$.

For quadruples order the three smaller factors. After subtracting
$b(R)$ from their exponents, the available sum is
$H=C-R-3b(R)$. Throughout $.176<R<.2$,

$$
 .052\le H\le R-b(R).
$$

Thus the upper cutoff on each smaller prime removes no area.
The simplex has area $H^2/2$ in the two free coordinates and the
ordering retains one sixth. The volume is at least
$.024(.052)^2/12$. The integrand is at least $(4/.596)^4$,
giving more than $.0108$. This proves (10).

Apply (3) with $H=G=D_-$, $R=\kappa V$, $Q=\kappa U$,
$E=e=0$. Using $[I_{.2}]_w\ge0$ gives the stronger joint estimate

$$
 \boxed{\limsup\big(\mathcal R_X+[I_{.2}]_w\big)
 \le276.5(2.826-.45-.991\cdot.3538)+.45+.991\cdot9.222
 <570.} \tag{11}
$$

The lower bound $\liminf\mathcal R_X\ge-9$ is unchanged.

### What remains

The comparison still pays for the excess of $F_\ell$ above the
rough contribution, and it pays for one possible large-prime hit
on every rough cofactor in the exact sample. Equation (2) gives
a specific residual correlation. For the upper bound on the signed
band sum alone set all signs positive, let $G=\sum h_\ell F_\ell$,
$B=\sum g_\ell F_\ell$ and $R=\kappa\sum h_\ell I_\ell$. Then

$$
 \sum_\ell C_\ell
 =\Delta(G-R-B)+\Delta(R-\kappa U)+o(1).
$$

The second term measures the cost of allowing a hit even on a
rough cofactor with no band divisor. A sharper estimate would keep
this **absence** in the exact $jf$ sample and estimate the first
term with its density subtraction intact. The proof above uses
positivity to bound both losses. Even a vanishing band sum leaves
the terms with all sieve primes below the band.

The [no-hit calculation](NO_BAND_HIT.md) gives a positive bound
on a shorter interval with the exact factorization. It quantifies
the gain from absence on the entire band in (10) of that note
and isolates the remaining single-hit count.

## 8. Verification

[FactorContrast.lean](BitstringSieve/FactorContrast.lean) checks
the finite arguments.

* `center`, `subtract`, `short_test` and `transfer` give the signed
  identities and the pointwise comparison summed over a finite sample.
* `three_primes`, `affine_range`, `calibrate`, `bad_columns`,
  `common_subset`, `sparse_rows` and `rough_floor` verify the
  support argument, calibration and weighted incidence estimates.
* `thresholds`, `extra_pairs`, `pair_cost`, `triple_region`,
  `quadruple_region`, `isolated`, `triple_product`,
  `quadruple_product`, `volumes`, `band_bound` and `full_bound`
  check the finite exponent, product and constant comparisons.

The [Python checks](checks/test_factor_contrast.py) use rational
enclosures for the logarithms, the Buchstab mesh and both upper
comparisons. They also test the common-column and signed identities
and the quotient condition on the earlier arithmetic examples.
The external sieve and distribution theorems, the prime number
theorem, the asymptotic counts, integrals and limits are on paper.
The project audit applies to the Lean proofs only.

Run `lake build` here and `python3 -B checks/test_factor_contrast.py`.
