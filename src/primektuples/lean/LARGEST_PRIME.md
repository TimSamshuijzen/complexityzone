# Summing first at the largest preceding prime

Use the notation of [the inverse projection](INVERSE_PROJECTION.md).
Let $Y=X^{1/6}$, $L=\log X$, $c=e^{-\gamma}$,
$T_X=2C_2 X/L^2$, and $\tau_X=\pi_2(X)/T_X$. The bound
$\liminf R_6\le0.2585$ remains open. There are two advances.

1. In [equation (11)](INVERSE_PROJECTION.md#beyond-the-square-root-using-the-largest-old-prime)
   we can sum over **all** the smaller primes first. The resulting
   progression errors use divisors of the original modulus. Section 2 gives
   cancellation on whole families of moduli, both before and after
   this change, without a bound on the number of prime factors.
2. Keeping the signs after that summation gives the unconditional
   bounds
   $$
   \boxed{\quad 0.6102-o(1)\le R_6(X)+\tau_X
                   \le 1.3119+o(1).\quad}                      \tag{1}
   $$
   In particular $\limsup R_6\le1.3119$. The projected part satisfies
   $\limsup E_6\le\beta-0.6102<0.355101$, improving the previous
   $0.7068$, since $E_6+R_6+\tau_X=\beta+o(1)$ and
   $\beta=0.96530059129017\ldots$.

Consequently **$\liminf R_6\le0.6100$ would suffice** for both
$\limsup\tau_X\ge0.0002$ and $\liminf\mathcal E_2<0.96530059$.
The corresponding limsup bound on $R_6$ would imply those conclusions
with liminf and limsup interchanged. The original $0.2585$ would
give the much stronger $\limsup\tau_X\ge0.3517$ by (1).
Neither upper bound on $R_6$ follows from (1).

## 1. Two ways to sum at the largest prime

The anchors have $h=0,2$, $n=pr\in[h,X+h)$,
$p=P^-(n)\in(Y,\sqrt X]$, $m=n+2-2h$. Let
$$
 V(p)=\prod_{2<l<p}\frac{l-2}{l-1},\quad
 V_q=\prod_{2<l\le q}\frac{l-2}{l-1},\quad
 Z_l(m)=\frac{1-(l-1)\mathbf1_{l\mid m}}{l-2}.
$$
Prime products use primes $l$. Denote the product of odd primes
below $q$ by $P_q$. In the conductor expansion, group the terms
$d=qe$ by $q=P^+(d)$, so $Y<q<p$ and $e\mid P_q$. The inner sum is
$$
 \begin{aligned}
 V(p)Z_q(m)\sum_{e\mid P_q}\prod_{l\mid e}Z_l(m)
 &=V(p)Z_q(m)\prod_{2<l<q}(1+Z_l(m))\\
 &=\frac{V(p)}{V_q}\mathbf1_{(m,P_q)=1}
             \left(\frac1{q-1}-\mathbf1_{q\mid m}\right).
 \end{aligned}                                                 \tag{2}
$$
This uses the actual inverse of each prime. The factor at $q$ is
negative only on a hit, and a hit at any smaller prime makes
the entire term zero. Summing (2) over anchors and $Y<q<p$ gives
$T_X R_6$ exactly, including the endpoints.

Put $a_h=2h-2$ and
$\Delta_j(n)=\mathbf1_{n\equiv a_h\bmod j}
-\mathbf1_{(n,j)=1}/\varphi(j)$. Expand only the smaller-prime
pass on the right of (2). The same quantity is
$$
 \boxed{\quad\frac{V(p)}{V_q}\sum_{b\mid P_q}\mu(b)
       \left[\frac{\Delta_b(n)}{q-1}-\Delta_{bq}(n)\right].\quad} \tag{3}
$$
Indeed $n$ is a unit at every preceding prime. The two principal
terms cancel. Equivalently, on interchanging the $b,e$ sums in the
previous equation (11), the coefficient from $e$ uses
$$
 \sum_{b\mid e\mid P_q}\frac{\varphi(b)}{\prod_{l\mid e}(l-2)}
      =\frac{1}{V(q)} .
$$
Thus **even conductors $qe>X$ have been included**. In the paired
difference in (3) only $b\mid m$ contributes. For example, on an
actual $q$ hit the nonzero terms have $bq\le m$. We use (3) as
a signed sum, with no absolute values on the divisor weights.

## 2. Cancellation on larger families

Here are precise ranges. For a squarefree product
$D=l_1\cdots l_k$ of odd primes in decreasing order put
$t_i=\log_X l_i$, $t=t_1$. Call $D$ a member of
$\mathcal D^+(H)$ if $l_1\cdots l_{j-1}l_j^3\le H$ at each
odd $j$. For $\mathcal D^{\rm well}(H)$ use
$l_1\cdots l_{j-1}l_j^2\le H$ at **every** $j$. Write
$$
 \theta(z)=\min((1+z)/2,1-3z/2).
$$

**Claim.** With any fixed sufficiently small $\epsilon>0$, each
of the following restrictions gives a total $o(T_X)$ in the
unnormalized sum. One may take their union, with overlaps counted
once.

* $D\in\mathcal D^+(X^{3/5-\epsilon})$.
* $D\in\mathcal D^{\rm well}(X^{\theta(t)-\epsilon})$.
* $k\ge3$, $t\le1/4$, $t+t_2\le1/3$ and
  $D\in\mathcal D^{\rm well}(X^{\theta(t+t_2)-\epsilon})$.

There are **two separate versions** of the claim.

* Use $D=qe$ on the left side of (2), retaining the indicated
  terms of the original conductor sum.
* Use $D=qb$ on the right side of (3), after the full sum over
  $e$. This removes some terms from arbitrarily large original
  conductors.

The two versions are different decompositions. Their savings
cannot be added. In either version one may also impose separate
fixed power intervals on $p,q,D$ and cuts such as $D>\sqrt X$.
For the second version one may also remove all $D\le X^{1/2-\epsilon}$
by ordinary bilinear distribution, as detailed below.

For example, consider the descending exponents
$$
 \begin{gathered}
 0.180,\ 0.070,\ 0.065,\ 0.060,\ 0.055,\ 0.050,\\
 0.045,\ 0.040,\ 0.025,\ 0.014,\ 0.006,\ 0.004 .
 \end{gathered}
$$
They sum to $0.614$. The largest square test has exponent
$0.618$, and $\theta(0.180+0.070)=0.625$. Thus even a
neighborhood of this list qualifies in the third range with
$\epsilon=0.004$. The product after the first prime has exponent
$0.434$, outside the previous single-group test. The proof
depends on the individual factors of the modulus.

### Proof of the distribution claim

We use [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20),
[Proposition 5.2](https://arxiv.org/pdf/2505.00653#page=24) and
[Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=28).
On an intermediate sequence of scale $N$ with $x^{2\delta}\le N
\le x^{1/3+\delta}$, the last two propositions put a representative
modulus in three groups of sizes $Q_i$ with power margins in
$$
 Q_1\le N,\qquad N^2Q_2Q_3^2\le x,\qquad
 N^2Q_2^5Q_3^2\le x^2 .                                       \tag{4}
$$
Here $x=XL^{O(1)}$ is the product of the dyadic scales of the two
sequences. Take $\delta$ sufficiently small in terms of $\epsilon$.
For the third restriction use
[case (i) with the first two factors](https://arxiv.org/pdf/2505.00653#page=31).
The proof uses $t_1\le (2-2\theta)/3$ and the indicated prefix sum
between $2\theta-1$ and $(2-2\theta)/3$. This allows the change
from $X$ to $x$ even at $t_1=1/4$, by using some of the margin.
At $\theta(t+t_2)$ within $\epsilon/2$ of $1/2$ simply use the
ordinary distribution estimate below. The same convention applies
to the second restriction. Otherwise the exponent of the level
can be taken above $1/2$ and strictly below the permitted level.

**Anchor separation.** For fixed $n$, the total absolute size of
the original terms with $D\le X$ is $\ll L^{O(1)}\tau(m)$ by
separating the primes dividing $m$ and summing the other reciprocal
factors. Here $\tau(m)$ without a subscript is the divisor function.
The same bound for (3) follows by first cancelling the principal
terms, then counting divisors of $m$. Thus $r=1$, the endpoint
changes to $1\le n<X$, and $n<X/L^K$ are negligible for sufficiently
large fixed $K$, by divisor moments. Separate $p,r,P^-(r),q$
in intervals of ratio $1+L^{-B}$ for sufficiently large fixed $B$.
The boundary strips at $pr=X,X/L^K$ and $p=P^-(r)$
cost $o(T_X)$ as in
[the anchor boxes](INVERSE_PROJECTION.md).
Keep only interior boxes. At $q=p$ we must also control the hit
term. For $p-q\ll p/L^B$ the reciprocal terms cost
$O(L^{-B}+1/p)$ per anchor before divisor factors. The number
of hit pairs is bounded by
$$
 \ll\sum_{Y<p\le\sqrt X}(p/L^B+1)(X/p^2+1)
 \ll XL^{1-B}+X/Y+\sqrt X .
$$
This follows by the two congruences modulo $p,q$ at fixed primes.
The retained $n$ specify $p$ uniquely, and $m$ has at most six
such prime divisors. Cauchy–Schwarz absorbs the divisor factors.
Thus no fixed gap between $p$ and $q$ is necessary.

For $p\le X^{1/3}$ use $p$ as the intermediate variable, with
the remaining restrictions on $r$ in its coefficient. The
prime coefficient satisfies Siegel–Walfisz. For $p>X^{1/3}$,
$r\ge p$ is also prime. Use the
[two-slot decomposition](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors).
It applies up to $X^{5/8}$ here. Indeed the two-large-variable
case costs $X^{15/16+20\delta+o(1)}$ by the same completion
bound, still a power saving. The factor $V(p)$ is bounded
and monotone and can be handled by partial summation, or
frozen on the fine rectangles with an error
$O(L^{-B}+1/p)$. The factor $1/V_q\ll L$ is on the modulus side.

For ordinary distribution below $X^{1/2-\epsilon}$ the
[bilinear argument](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
works for $p$ prime and $r$ arbitrary with the above interval
and roughness restrictions. The short-conductor estimate uses
Siegel–Walfisz on the prime variable alone. The principal term
is kept with its coprimality condition as in $\Delta$. In (3)
each $bq$ is unique and the accumulated coefficient of $\Delta_b$
is at most polylogarithmic. For (2) expand as in the old (11).
The coefficients at any divisor $j$ are bounded by
$L^{O(1)}\sum_{i\le X/j}1/i$ using $\varphi(j)/\prod_{l\mid D}(l-2)
\ll L^2j/D$ when $j\mid D$. This justifies the ordinary range
for both versions, including any needed intersections.

### Keeping an unbounded number of factors

An individual factorization furnished by (4) does not by itself
give separated coefficients. The following grouping supplies them.

Choose a fixed $\eta$ much smaller than the power margins in (4).
Keep the prime slots above $X^\eta$ separate, and call the product
of the others $s$. There are at most $1/\eta$ separate slots,
including $q$. Put these slots and $s$ into dyadic boxes. In
each nonempty box choose one admissible product, and factor it
as in (4). Keep the assignment of the separate slots. Suppose
the three contributions from its small primes have sizes
$S_1,S_2,S_3$ (the products themselves, allowing 1).

For **every** product in that box, split the descending list
of small primes into three consecutive blocks. Use the longest
prefix of product $\le S_1$, then the longest remaining prefix
of product $\le S_2$, then the rest. If the third block is
nonempty the first two products exceed $S_i/X^\eta$, so the
last product is $\le2X^{2\eta}S_3$. The dyadic changes and
this loss fit the margins in (4). Denote the three **new**
products of complete groups by $G_1,G_2,G_3$.

All constraints used to select these groups can be separated
with only powers of $L$ in the cost.

* Within a small block retain its squarefree product as one
  variable. Across blocks require strict descent, and test the
  prefix stopping rule using the first prime of the next
  nonempty block. Empty blocks, the parity of their lengths,
  and lengths capped at three can be handled by finitely many
  cases. This also locates the second largest prime when needed.
* Inside each block record the maximum of the required local
  prefix products with their last powers, selecting the
  appropriate index parity for the cubic tests. Multiplication
  by the total product in earlier blocks gives exactly the
  original tests. Thus all cross restrictions are comparisons
  of products, including the two branches defining $\theta$.
  After clearing the half powers, the variable side is a
  ratio of integer products with numerator and denominator
  bounded by $X^{12}$ on the dyadic boxes. Distinct such
  ratios differ by at least $X^{-24}$, so their logarithms
  differ by at least $X^{-36}$. Move the log threshold
  halfway between the adjacent allowed and forbidden values
  and round logs on mesh $X^{-40}$. A cyclic interval of
  polynomial length now suffices. The finite Fourier
  comparison of [Section 3](INVERSE_PROJECTION.md)
  separates each of these tests at cost $O(L)$.
* After separating the tests each $G_i$ has bounded multiplicity.
  Its small-prime part is a single integer, and the number of
  separate prime slots is bounded. This holds even on the
  extended boxes used after Fourier expansion.

For (3) these are exactly the modulus coefficients needed for
$\Delta_{bq}$. For $\Delta_b$ omit $q$ from its group and sum
its separated coefficient with the extra $1/(q-1)$. For (2)
expand each group on primes other than $q$ by the old (11).
A group product $G$ is replaced by a divisor $j$ with coefficient
of absolute size bounded, after summing over $G$, by
$$
 \sum_{\substack{G\le X\\j\mid G}}\frac{\varphi(j)}{\prod_{l\mid G}(l-2)}
       \ll L^2\sum_{i\le X/j}\frac1i .
$$
Here $G$ excludes $q$, and the sum is over odd squarefree products
with the bounded multiplicities above. The $q$ slot is either
included with a bounded factor or summed with weight $1/(q-2)$.
The cancellation of principal terms is performed **before**
separation. Subdividing the resulting groups dyadically only
decreases the upper bounds in (4), up to constants. Proposition
4.4 now gives the claim, since any fixed logarithmic loss is
allowed. A finite union follows by inclusion-exclusion with
the same tests on each intersection.

## 3. A weight that changes sign at the cube root

We now use the **whole** of (2). Retain the starts $0\le j<X$
for which both $j,j+2$ have no prime divisor through $Y$.
Write $\mathcal A$ for this set and $C_X$ for its count with
both members surviving through $\sqrt X$. For a retained member
$n$ put
$$
 w(n)=\begin{cases}
  V(p)/V_Y & p=P^-(n)\le\sqrt X,\\
  0 & \text{otherwise},
 \end{cases}
 \qquad g(n)=1-2w(n),
$$
where $V_Y$ uses primes through $Y$ and $P^-(1)=\infty$.
Then exactly
$$
 \boxed{\quad T_X R_6+C_X=
      \tfrac12\sum_{j\in\mathcal A}(g(j)+g(j+2)).\quad}        \tag{5}
$$
Indeed, for each anchor in (2) the sum over $q$ telescopes to
the pass through primes below $p$ minus the pass through $Y$
times $V(p)/V_Y$. Equivalently, insert the primes between $Y$
and $p$ one at a time in the product. If neither member has an
active prime the start contributes 1 on adding $C_X$. Otherwise
there is precisely one actual deletion, because the two members
cannot share any prime greater than $Y$. Both projected losses
are subtracted. This proves (5) with no assumption of independence.

We have $C_X/T_X=\tau_X+o(1)$ by the endpoint and small-prime
exceptions. On the active members use $z=L/\log p$.
Mertens' estimate gives $g(n)=1-z/3+o(1)$ uniformly, at a total
cost $o(T_X)$ by the ordinary dimension-two upper sieve on
$\mathcal A$ (or by the one-sided upper estimates below).
Thus the positive part comes from primes and composites with
least prime above the cube root. The negative part comes from
the other composites. Each sign is now determined by **one**
integer, and its neighbor only has to pass through $Y$.

In one orientation let the positive and negative parts of the
anchor weight, with signs removed, have masses $P,M$ in units
of $X/L$, before testing the neighbor. Their limiting values are
$$
 P=1+\int_2^3(1-z/3)\omega(z-1)\,dz
    =1+\frac{4\log 2-2}{6},\qquad
 M=\int_3^6(z/3-1)\omega(z-1)\,dz .                            \tag{6}
$$
Here 1 is the prime number theorem term. The density
$\omega(z-1)\,dz$ for the least-prime slot follows by summing
the rough cofactor count $X\omega(z-1)/(p\log p)$ over $p$,
as in [the singleton calculation](CORRELATION_FLOW.md#evaluation-of-the-comparison).
The endpoint at 2 has zero mass. Small primes serving as anchors
with $r=1$ are negligible.

## 4. A common estimate for the two signs

The next bound is for either orientation and any of the following
anchor populations $\mathcal B$ in $[1,X)$.

* Primes.
* Composites whose least prime lies in a fixed exponent interval
  inside $[1/6,1/2]$. Intervals may be split at $1/3$.

Let $\#\mathcal B\sim m_0 X/L$. Let $N$ count those whose
neighbor at the prescribed signed gap has no prime divisor
through $Y$. Then
$$
 H_- m_0-o(1)\le N/T_X\le H_+m_0+o(1),                       \tag{7}
$$
where $H_->3.1758345$ and $H_+<3.5317801$.
This also holds for nonnegative continuous weights on each
least-prime band, by step approximation using the unweighted
upper bound. Initial and final shifts of the endpoint cost $o(T_X)$.

### Two removals by least prime

Write $F,f$ for the upper and lower linear sieve functions
and $G_+=F$, $G_-=f$. Use the following total level exponents
for computing $H_\pm$, with $a=1/u$, $b=1/v$,
$6\le u\le12$, $u\le v\le18$,
$$
 \begin{array}{c|cc}
     & \text{upper bound on }N & \text{lower bound on }N\\ \hline
 \theta_0 & 3/5 & 1/2\\
 \ell(a)&3/5 &(1+a)/2\\
 k(a,b)&\max(\ell(a),\theta(a+b))&\max(\ell(a),\theta(a+b)).
 \end{array}                                                 \tag{8}
$$
Use levels with a fixed small loss and then send that loss to zero.

Begin with the count through $X^{1/12}$. Subtract the losses
where the neighbor's least prime is $l=X^a\in(X^{1/12},Y]$.
For each such $l$, start by imposing $l\mid m$ and sieving $m$
through $X^{1/18}$. To count the actual losses at $l$, subtract
those for which the least prime divisor of $m$ is some
$j=X^b\in(X^{1/18},l)$. Here $m$ denotes the neighbor, as in
Section 1. This is the exact Buchstab identity twice. In the
last term $l$ need not be the second least divisor of $m$.
Only the prescriptions $jl\mid m$ and no prime below $j$ are used.
The signs of the three counts are $+,-,+$.

The local density for a prescribed odd sieve prime $l$ is
$1/(l-1)$ because the anchor is a unit. The sieve product
through $X^{1/v}$ is asymptotic to $2C_2 cv/L$.
The prime sums for the two prescriptions give $du/u,dv/v$
in increasing reciprocal exponents. Thus (8) yields
$$
 \begin{aligned}
 H_\pm={}&12c\,G_\pm(12\theta_0)
    -\int_6^{12}18c\,G_\mp(18(\ell(a)-a))\,\frac{du}{u}\\
 &+\int_6^{12}\int_u^{18}
           c\,G_\pm(v(k(a,b)-a)-1)\,dv\,\frac{du}{u}.          \tag{9}
 \end{aligned}
$$
When the lower parameter is at most 2 use zero. Repeated prescribed
primes are excluded. Diagonal boundaries cost zero in the limiting
integrals.

### Why these sieve levels apply

Use the [Rosser weights and their main terms](JOINT_COUNTS.md#small-primes-and-the-main-terms)
with the odd sieving primes. The upper support tests the cube
at odd positions, the lower one at even positions with a square
test at the first prime. Either support implies the square tests
at every position. Indeed, at an untested position after a
tested one use the preceding cube and decreasing order. For the
lower weight the first square test is automatic whenever we use
a nonzero lower bound.

* At the initial cutoff use the upper support at $3/5$, or
  ordinary Bombieri–Vinogradov at $1/2$ for the lower bound.
* In the upper calculation the first prescribed prime $l$
  prefixes a lower support. Its own cube has exponent at most
  $1/2$. The remaining cube tests are exactly at the odd
  positions of the full product. For the final term at the
  baseline $3/5$, prefixing $l,j$ preserves the parity of the
  upper support. These are the first range in Section 2.
* In the lower calculation use the second range of Section 2
  at $\theta(a)=(1+a)/2$. The prefix $l$ satisfies the square
  test, as does $j$ when present since $a+2b\le1/2$.
* For either final term, when $\theta(a+b)$ improves the
  level, use the third range. The full modulus satisfies all
  square tests by the preceding prefix check and the residual
  support. With just the two primes the ordinary estimate
  suffices, since $a+b\le1/3$.

Here the distribution argument of Section 2 is applied to the
**ordinary progression errors** of the weights. The grouping
proof there allows either parity of the cube tests, any fixed
number of prescribed leading slots and further upper bounds on
the smaller slots. We are using the proof of that claim, without
the extra restriction $q>Y$ or the $Z$ factors. In particular
the lower and upper weights are used separately. One can
work directly with all the Rosser factors, including arbitrarily
small primes, by the three-block argument. Their signs are products
of the block signs. There is no need to majorize a possibly
negative lower weight by multiplying it by an upper weight.

For precision, take narrow fixed exponent boxes for $a,b$,
use the minimum allowed level in each box with a small fixed
margin and deduct the upper exponents of the prescribed primes
for the remaining sieve. Upper and lower estimates on the
remaining cutoff can use the appropriate extreme of its box,
excluding the prescribed primes. Equivalently retain the exact
ordered cutoff by the comparisons in Section 2. At a cutoff
equal to $Y$ the anchors have least prime strictly above $Y$,
up to the negligible prime anchors $\le Y$ which can be
removed first. The density on all other odd primes is exactly
$1/(l-1)$ in the principal term. The linear sieve estimates
are uniform on compact parameter intervals. Take $X$ to
infinity, refine the boxes and let the margins go to zero.
Where a parameter is 2 use continuity and positivity for
the lower estimate.

For the prime population, ordinary Bombieri–Vinogradov supplies
the initial lower estimate. For the larger levels use the same
argument as for two prime slots, now with just **one**
[Heath-Brown identity](https://arxiv.org/pdf/2006.07088#page=7).
To spell out the extra case, keep roughness above
$(10X)^{1/(\log\log(10X))^3}$ on its factors. Any intermediate
variable is handled by (4) and Proposition 4.4 as before.
Two large variables are covered by completion. If just one is
large, the other at most five variables have product
$O(X^{10\delta})$. Expand roughness on the large ordinary
variable by inclusion-exclusion truncated at
$\lceil(\log\log X)^2\rceil$ primes as in the
[two-variable argument](INVERSE_PROJECTION.md#only-small-and-large-variables).
The omitted part has arbitrarily small logarithmic cost by
divisor moments. For each of the $X^{o(1)}$ short divisors
the remaining interval count has error $O(1+\tau(d))$ at
modulus $d$, by counting the reduced residues in the principal
term. Summation over $d\le X^{5/8}$ and all the small variables
is sufficient. This verifies the needed distribution for
each population and proves (7).

## 5. Numerical enclosures and the resulting test

The [integer enclosure script](checks/largest_prime_bound.py)
uses the [linear sieve equations](https://arxiv.org/pdf/2109.02851#page=8)
to compute both bounds in (9). In particular $f$ increases
and $F$ decreases. For $s>2$, $(sf(s))'=F(s-1)$, and for
$s>3$, $(sF(s))'=f(s-1)$. The upper formula extends down
to $s>2$ because $f=0$ through 2.

First set $k=\ell$ in (9). For fixed $u$ integrate the derivative
of $vcG_\mp(v(\ell-a))$ between $u$ and 18. The two baseline
answers reduce to
$$
 B_-=12cf(6)-c\int_6^{12}F((u-1)/2)\,du,\qquad
 B_+=6cF(18/5).
$$
For the second formula use the same derivative once more in
the outer variable. The benefit in each direction is a positive
double integral. Set
$$
 s_0=v(\ell(a)-a)-1,\qquad
 s_1=\min\{v(1-a)/2-1/2,\ v(1-5a/2)-5/2\}.
$$
Then $H_-=B_-+J_-$ and $H_+=B_+-J_+$, where
$$
 J_-=\iint [cf(s_1)-cf(s_0)]_+\,\frac{du\,dv}{u},
 \qquad
 J_+=\iint [cF(s_0)-cF(s_1)]_+\,\frac{du\,dv}{u}.
$$
Each uses its own $\ell$ and the domain of (9).
Both parameters increase in both coordinates, so a lower sum
uses $s_1$ at the lower left and $s_0$ at the upper right.
The script uses complete squares of side $1/600$, discards
the diagonal cells, and divides by the right endpoint of $u$.
The enclosures give $J_->0.0727020$ and $J_+>0.0141716$.

For the one-dimensional tables enclose $t\omega(t),csF(s),csf(s)$
on a grid of spacing $10^{-5}$. The initial pieces are 1, 2 and
0 respectively. A derivative on every subsequent cell is the
corresponding delayed table value divided by the delayed argument.
Use the left numerator and right denominator for a lower increment,
the reverse for an upper increment. All three tables are
nondecreasing before dividing by their arguments. The script
rounds outward at scale $10^{11}$. For (6) the positive integrand
decreases, while the negative magnitude is
$(z-3)((z-1)\omega(z-1))/(3(z-1))$, increasing.
This gives
$$
 1.1287631<P<1.1287665,\qquad 0.8422157<M<0.8422263 .
$$

Apply (7) to the positive and negative weights in (5), using
opposite sides of the interval. This gives
$$
 P H_- - M H_+ - o(1)
 \le R_6+\tau_X
 \le P H_+ - M H_- + o(1).
$$
The outward enclosures of these two expressions give (1).
In particular, this calculation bounds the sum with the twin
count **still present**. Removing that term from the upper
bound by positivity loses exactly the information needed to
prove a small upper bound on $R_6$.

## 6. What remains

Let $U_X$ be the sum of $1-w_p$ over retained pairs with
exactly one active member, divided by $T_X$, and $D_X$ the
sum of $w_p+w_q-1$ over those with two active members, also
divided by $T_X$. Then $R_6=U_X-D_X$. The new condition
$\liminf (U_X-D_X)\le0.6100$ would suffice. Controlling the
two terms through their one-member marginals loses the joint
survivor in (5). A direct attack needs a signed estimate that
distinguishes these two types of pairs. Neither (1) nor
the removed modulus ranges establish it.

One can see the exact loss of information with two abstract pairs.
Write $\infty$ for an inactive member and take distinct active least
primes $p,q$. Compare
$$
 \{(\infty,\infty),(p,q)\}\quad\text{and}\quad
 \{(\infty,q),(p,\infty)\}.
$$
Each orientation has the same list of least factors in both cases,
so even exact counts for every band in (7) would give the same
right side of (5). The second configuration has one fewer joint
survivor and its unnormalized remainder is larger by exactly 1.
This only tests the information in the marginals. Real neighbors
also have to satisfy $pr-qs=\pm2$ on the two-active part.
The next useful estimate would lower-bound the contribution of
these simultaneous factorizations relative to the single hits,
with $P^-(r)\ge p$ and $P^-(s)\ge q$ still imposed.

The [simultaneous-factor estimate](SIMULTANEOUS_FACTORS.md)
proves $D_X\ge0.35U_X+0.3825\tau_X+0.0002-o(1)$ and narrows
(1) to $[0.6664,1.25935]$ up to vanishing errors. It gives a
separate bound on the pairs with a least prime through the
fifth root. A sufficient estimate beyond that cutoff remains open.

[The independent count](checks/largest_prime.py) uses the finite
scale $\widehat T_X=S(\sqrt X)X/L^2$ and the exact weights.
Positive and negative columns include both orientations with
the factor $1/2$ in (5). The survivor column uses $C_X$, with
the finite endpoint convention.

| $X$ | Positive | Negative | Difference | Survivors | $R_6$ |
|---:|---:|---:|---:|---:|---:|
| $10^6$ | 3.8061043 | 2.6664737 | 1.1396306 | 1.1757160 | −0.0360854 |
| $10^7$ | 3.5840867 | 2.4710795 | 1.1130072 | 1.1588437 | −0.0458365 |
| $10^8$ | 3.6225240 | 2.5312115 | 1.0913126 | 1.1310582 | −0.0397457 |
| $10^9$ | 3.6115660 | 2.5363345 | 1.0752315 | 1.1137070 | −0.0384755 |

## 7. Verification

[LargestPrime.lean](BitstringSieve/LargestPrime.lean) checks the
smaller-prime sum, ordered product identity, centered local
discrepancy, inclusion-exclusion, cancellation of the two means,
the weighted pair identity, signs in the two subtractions and
a conservative numerical implication from rounded inputs.
It does not formalize the distribution and limiting estimates.
The sharper decimal bounds use the integer script separately.

Run from this directory with Python and NumPy.

~~~sh
python checks/largest_prime_bound.py
python checks/largest_prime.py 1000000 10000000 100000000 1000000000
~~~

The second script checks both subset expansions and compares the
ordered sum with the histogram method using exact fractions on
small inputs. The large table uses floating-point weights and is
only a finite check.
