# Three pairings at shift two

The [principal character calculation, equation (12)](PRINCIPAL_MULTIPLES.md#the-simultaneous-conditions)
leaves the simultaneous divisibility conditions in one of

$$
 (pq,jf),\qquad (pj,qf),\qquad (pf,qj).
$$

The products of the two uncentered counts are identical. The
useful information comes from **crossing the pairings**. Two
edges from different pairings involve only three of the four
prime positions.

* For the actual shifted products there is an upper bound uniform
  over **arbitrary selections of three positions** in each mesh
  cell. It applies even to selections made after counting the hits.
  Section 2 gives a sufficient condition for the full $.094$ bound.
* Put $G=\gcd(pq-jf,pj-qf,pf-qj)$, taking absolute values. The
  part of the signed sum on which $G$ has a prime factor at least
  $79$ has absolute limsup strictly below
  $.090$. The contribution with a prime factor above any threshold
  tending to infinity is $o(1)$. This is a restriction of the
  original sample, with the exact fourth interval.
* There is a limitation to a proof from the pair estimates alone.
  Sections 4–5 construct two nonnegative weights on actual integers
  with shift two. All six pair divisibility tests on $I$ agree to arbitrary
  logarithmic precision, even allowing **every divisor through
  $X^{.64}$**.
  Yet the two normalized counts on the exact sample tend to $0$
  and $2\mathcal M$. The weights also obey the upper bounds on
  triples. They do not have the prescribed factorization on the
  left.

**The unrestricted upper bound $.094$ remains open.** In
particular, the three divisibility conditions on $G$ are extra
conditions. They do not follow from $t=pqjf$.

## 1. Uniform bounds when one prime is free

Keep the [intervals, mesh and prime products](FORCED_PRIME.md#1-the-count-and-its-comparison-mean)
unchanged. Set $L=\log X$, $N=|\mathcal T|$, and write $\pi$ for
uniform probability on $\mathcal T$. With $a_F$ denoting the
multiplicity of $n=ab\ell sr$ define, for $0\le W\le1$,

$$
 H(W)=\lambda\sum_{t\in\mathcal T}a_F(t-2)W(t),\qquad
 R(W)=\lambda\sum_{t\in\mathcal T}g_X(t-2)W(t),\qquad
 \Delta(W)=H(W)-R(W).
$$

Here $\lambda=L/(\mathfrak S N B_X)$, $B_X=\sum_{a,b}1/((a-1)(b-1))$,
and $g_X$ is the [reference weight of equation (10)](PRINCIPAL_MULTIPLES.md#a-reference-weight).
Thus $R(1)=\mathcal M+o(1)$, $.2199<\mathcal M<.2201$ and
$\Delta(1)=\Delta(G_H)+o(1)$ in the previous notation.

Let $i$ be the free position. The selection $W$ may be an
arbitrary function of the mesh cell and the three other primes.
For that selection we have, uniformly,

$$
 \boxed{H(W)\le K_i\,\pi(W)+o(1),\qquad
 R(W)=\mathcal M\,\pi(W)+o(1).} \tag{1}
$$

The constants below are rounded up. The levels $d_i$ are
limiting exponents approached from below.

| Free prime $i$ | Other positions | Upper exponent $m_i$ | $d_i=.625-.202-m_i$ | $K_i>2/d_i$ |
|---|---|---:|---:|---:|
| $p$ | $q,j,f$ | $.206$ | $.217$ | $9.22$ |
| $q$ | $p,j,f$ | $.240$ | $.183$ | $10.93$ |
| $j$ | $p,q,f$ | $.260$ | $.163$ | $12.28$ |
| $f$ | $p,q,j$ | $.315$ | $.108$ | $18.52$ |

**Proof.** In one cell the four prime intervals are independent.
The reference estimate follows as in (10) of the previous note,
using [Siegel–Walfisz](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)
on the free prime. Each interval has length comparable with its
scale, a fixed positive power of $X$. Multiplication by the three
fixed primes permutes the units modulo $Z$.

For $H$, retain $ab\mid t-2$ and upper sieve $(t-2)/(ab)$.
Every hit counted by $a_F$ has this quotient free of primes
through $X^{11/150}$. For fixed $a,b$ there is at most one
representation of the quotient on a hit, by the
[forced prime argument](FORCED_PRIME.md#1-the-count-and-its-comparison-mean).
Use the [Iwaniec upper linear sieve, Matomäki–Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30)
at level $X^d$ with $d$ just below $d_i$. Use sieving exponent
$z=.073$ in the first three rows and $.045$ in the last, so
$2<d/z<3$ and $z<11/150$.

Here are the details ensuring uniformity in $W$. Apply
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20)
to the free prime and the product of the other three, with
residue $2$. Put the entire selection on the latter product.
Its coefficient is bounded by one by unique representation,
even if the selection depends on all three primes jointly.
The free prime satisfies the required Siegel–Walfisz and least
prime factor conditions. Write $u$ for its scale exponent,
so $.205\le u\le m_i$ up to $O(1/L)$. Split each well-factorable
sieve coefficient at $.048,d-.048$. The three modulus factors
are $b,av,w$ with $v\le X^{.048}$ and $w\le X^{d-.048}$.
The prime $a$ is recovered uniquely from $av$. The exponent
tests have fixed margins since

$$
 .204<u,\qquad
 2u+.25+2(d-.048)<1,\qquad
 2u+5(.25)+2(d-.048)<2 .
$$

Indeed $2m_i+.25+2(d_i-.048)=1$. Constant scale factors
are harmless. Restrict $v,w$ to squarefree products of odd
sieving primes. To impose $(v,w)=1$, expand by Möbius inversion.
Common divisors $l\le L^B$ allow separate restrictions on the
two coefficients. Larger ones cost
$O(XL^{O(1)}\sum_{l>L^B}l^{-2})$ by counting progressions
of modulus $abvw<X^{.63}$ and bounding the corresponding
main terms. The argument works with $|W|\le1$. This is the
[coprimality separation used in the forward sieve](NO_BAND_HIT.md#2-first-sieve-the-cofactor-with-the-exact-factorization).
All cell and dyadic subdivisions cost fixed powers of $L$.

The primes dividing the modulus are below the primes of $t$.
The main mass is $N\pi(W)B_X$ and the odd sieve density is
$1/(r-1)$ at a prime $r$. The sieve product and upper function
give $\mathfrak S e^{-\gamma}/(zL)$ times $2e^\gamma z/d$,
up to arbitrary fixed relative precision in the limit.
After normalization the resulting constant is $2/d$.
Take $d$ close enough to $d_i$ and the fixed sieve error small
enough for the stated $K_i$. This proves (1).

In particular, for the partition into fibres $C$ given by
fixing the cell and the other three primes,

$$
 \sum_C \big(H(\mathbf1_C)-K_i\pi(C)\big)_+=o(1). \tag{2}
$$

Take the union of all fibres with positive excess in (1).
This controls total excess and allows exceptional individual
fibres.

## 2. Using the three pairings together

For a fixed cell write $x_p,x_q,x_j,x_f$ for the four counts
of prime divisors of $t$ in the indicated intervals. The
disjointness of the intervals makes every pair count in (12)
equal to $x_i x_j$. The raw term of each pairing is
$x_p x_q x_j x_f$. The difference of any two centered terms
therefore consists entirely of constants and pair counts, all
negligible against $D_X$ after normalization by the
[divisor estimate (11)](PRINCIPAL_MULTIPLES.md#a-reference-weight).
The same is true if we take a bounded linear combination of
pairings in each cell with coefficients summing to one.

### Intersections between different pairings

Allow a mark $m_e\in\{0,1\}$ on each edge $e$ of the four
positions. It can depend arbitrarily on that pair of primes and
the mesh cell. Say a pairing succeeds if both its edges are
marked. Let $E$ be the event that at least two of the three
pairings succeed. For each position $i$, let $T_i$ consist of
the three edges omitting $i$. Put

$$
 b_i=\sum_{\{e,e'\}\subset T_i}\pi(m_e m_{e'}).
$$

Each triangle $T_i$ contains exactly one edge from each
pairing. On $E$, at least two of its edges are marked. Thus,
with each test involving only the other three primes,

$$
 \boxed{H(\mathbf1_E)\le
 \min_i K_i\pi\left(\sum_{e\in T_i}m_e\ge2\right)+o(1)
 \le\min_i K_i b_i+o(1).} \tag{3}
$$

The first bound counts three marks once. The second can be
used even if we only know the twelve separate intersections.
For example if each of them has probability at most $\rho$,
averaging the four costs gives $38.22\rho+o(1)$. Using the
$p$ row alone gives $27.66\rho+o(1)$ and needs just the three
intersections in that row. At $\rho=1/441$ these are below
$.087$ and $.063$ respectively. Even $\rho=1/300$ gives an
upper bound below $.094$ with the $p$ row.

More generally, on the subset to be bounded, let the sum of
four functions $0\le W_i\le1$ be at least one, where $W_i$
uses only the cell and the positions other than $i$. Then its
$H$ mass is at most $\sum_i K_i\pi(W_i)+o(1)$ by positivity.
This allows the useful triangle to vary across the sample.

**A sufficient condition for the full bound.** If the marks
can be chosen so that all but $o(1)$ of the **hit mass** is
in $E$ and the three intersection probabilities on $T_p$ are
at most $1/89+o(1)$, then

$$
 \limsup\Delta(G_H)\le 27.66/89-\mathcal M < .094.
$$

Existence of such marks is open. Marking every pair occurring
in a hit automatically covers the hits, but may give very
large intersection probabilities.

### What failure would force on actual hits

Suppose $\limsup\Delta(G_H)>.094$. Along a subsequence
$H(1)>.3139$ with fixed slack. For every fixed $\eta>0$
one can retain a set $S$ of actual hits of $H$ mass greater
than $.0003$ such that **simultaneously for all four positions**
and every fibre $C$ meeting $S$,

$$
 .0784\,\pi(C)\le H(\mathbf1_{C\cap S})
      \le (K_i+\eta)\pi(C). \tag{4}
$$

First discard the fibres exceeding $K_i+\eta$ in density.
By (2) they cost $o(1)$ in total, since on such fibres the
mass is at most $(K_i+\eta)/\eta$ times its excess over
$K_i\pi(C)$. Next repeatedly discard any nonempty remaining
part of a fibre with mass below $.0784\pi(C)$. Each fibre is
charged at most once, and the original probabilities sum to
one per position. The total additional cost is at most
$4(.0784)=.3136$. The finite procedure terminates and gives (4).

Every fibre in (4) fixes one pair from each pairing. Summing (4) over the active fibres refining any fixed edge
also bounds the mass over that edge, with the probability of
those active fibres on both sides.
Since $\lambda N\asymp L$ and $a_F$ is bounded, each active
triple must admit $\gg |C|/L$ different prime completions in
the retained set. Finding a single isolated hit cannot witness
failure of the desired upper bound.

The [subsequent analysis of nearby completions](ANCHORED_COMPLETIONS.md)
retains one of $a,b,\ell$ inside each fibre. It strengthens (4)
to require twelve nearby companions for every retained hit and
gives a sufficient short correlation estimate in one direction.

## 3. A common prime in the three differences

Here is a directly checkable application without any hypothesis
on the hit set. For $R_0\ge3$ let $E_{R_0}$ be the event that
some prime $r\ge R_0$ divides all three differences
$pq-jf,pj-qf,pf-qj$. We claim

$$
 \boxed{\limsup |\Delta(\mathbf1_{E_{R_0}})|
 \le 4(9.22)\sum_{r\ge R_0,\ r\ {\rm prime}}\frac1{(r-1)^2}.} \tag{5}
$$

In fact the same right side bounds the limsup of $H$ on this
event. No $r$ in the event divides $pqjf$, since the positions
are distinct primes. Work modulo $r$. From $pq=jf$, $pj=qf$
we get $j^2f=q^2f$. The first and third equalities similarly
give $f^2j=q^2j$. Thus the event is contained in the test

$$
 \exists\ r\ge R_0\ {\rm prime}:\quad j\equiv\pm q\bmod r,
                         \qquad f\equiv\pm q\bmod r. \tag{6}
$$

In particular the majorant omits $p$, despite the dependence
of the original fourth interval on the mesh cell of $p$.

For $r\le L^4$ the two prime intervals for $j,f$ in each cell
are independent given $q$. By Siegel–Walfisz the probability of
the two congruences is $4/(r-1)^2+O_A(L^{-A})$ uniformly.
For larger primes fix $q,j$. The nonzero integer $q^2-j^2$
has $O(L)$ prime divisors. For each of them the possible $f$
in its interval of length $F$ number at most $2(F/r+1)$ even
before imposing primality. There are $\gg F/L$ primes there.
The union for $r>L^4$ has probability $O(L^2(L^{-4}+1/F))=o(1)$.
Apply both parts of (1) with $p$ free to (6), and use
$|H-R|\le\max(H,R)$ on a nonnegative test. This proves (5).

For $R_0=79$ the reciprocal sum is less than $.002436$ by
summing primes below $20000$ and bounding the rest by
$1/19998$. Thus $4(9.22)(.002436)<.090$. This bound also
holds for the absolute discrepancy of any subset of the event.
For any $R_0(X)\to\infty$ the whole contribution tends to zero
by first using fixed $R_0$. Concretely, the unrestricted
discrepancy can be restricted to $G$ with all its prime factors
below $\log\log X$, at cost $o(1)$. Typical small values of
$G$ are still allowed. There is no estimate here of $.094$
for the complement of $E_{79}$.

## 4. What all six divisor estimates can miss

We now ask how far the progression information alone can go.
The following construction uses the fixed shift throughout.
It adapts the [permutation argument for divisor tests](DIVISOR_OBSTRUCTION.md)
and the [fixed-shift distribution argument](SHIFTED_OBSTRUCTION.md#4-distribution-lemma-for-the-remaining-cycles)
to the **specific four prime intervals** of (12).

Keep $I=[.5X,.6(1.01)^3X)\cap\mathbb N$, $c_X$ and $B_X$ from
[the preceding calculation](PRINCIPAL_MULTIPLES.md#a-reference-weight).
There are nonnegative bounded weights $a^\pm(n)$, supported
on $n+2\in I$, with the following properties. For either
weight $a$ and any $A>0$,

$$
 \sum_{\substack{h\le X^{.64}\\h\ {\rm odd}}}
 \left|\sum_{\substack{n+2\in I\\h\mid n+2}}a(n)
 -\frac1{\varphi(h)}
  \sum_{\substack{n+2\in I\\(n,h)=1}}a(n)\right|
 \ll_A XL^{-A}. \tag{7}
$$

The same bound holds for the sum over **all** $h\le X^{.64}$
of the absolute differences between the two progression counts.
For $h$ with all prime factors at least $X^{.205}$ the comparison
in (7) can also be replaced by the progression count for $g_X$.
Thus both models meet (11) and the associated centering estimates
of the previous note, with room in the exponent. But

$$
 \boxed{\lambda\sum_{t\in\mathcal T}a^-(t-2)=0,\qquad
 \lambda\sum_{t\in\mathcal T}a^+(t-2)=2\mathcal M+o(1).} \tag{8}
$$

In fact (8) holds with any selection $W$ of (1) inserted, with
$2\mathcal M\pi(W)$ on the right. Both models consequently
satisfy all four upper bounds in (1). The plus model gives a
signed excess $\mathcal M+o(1)>.2199$ on the whole sample.
The domain of each observation matters. Equation (7) tests
divisibility on the interval **before** requiring $t\in\mathcal T$.
Equation (1) gives upper bounds **after** requiring membership.
The two models disagree on the actual counts after that restriction.

### Moving the four prime intervals

Use subscripts $0,1,2,3$ in the order $p,q,j,f$.
Take a continuous point in an original mesh box with exponent
coordinates $x_i=\log_X t_i$. Use the following **two** vectors
of offsets $d$, and all 24 permutations for each vector,

$$
 10^4 d\in\{(0,200,310,420),(0,105,210,435)\},
 \qquad y_i=x_i+d_i-d_{\sigma(i)}\quad(\sigma\in S_4).
$$

The numerical intervals for the four factors are simply dilated
by $X^{d_i-d_{\sigma(i)}}$. Their product and the condition on
the actual interval $I$ are unchanged. In each new box take
**primes** $r_i$ with exponents $y_i$, recovering $x_i$ by
translation. The preimages need not be primes. Assign the
weight

$$
 w(t)=\frac12\sum_{\substack{d,\sigma,\ (r_i)\ {\rm as\ above}\\
                          \prod_i r_i=t}}
      \operatorname{sgn}(\sigma)\prod_{i=0}^3 y_i/x_i. \tag{9}
$$

Use only distinct primes. Within a fixed labeling and permutation
of offsets the mesh cell is determined by the preimage. Use the
original half-open endpoints.

**Bounds on multiplicities.** The count must include all possible
labelings of a given set of four primes. For example, with the
first vector and $\sigma=(1,0,2,3)$ in list notation, a prime
in the second position moves up by exponent $.020$. That interval
can overlap the third. The two middle primes can exchange places
without changing $\sigma$. A single vector with unit coefficient
could therefore give more than unit weight.

Here is a short finite certificate for the factor $1/2$ in (9).
In units of $1/10000$ the original intervals lie inside

$$
 [2049,2061],\quad [2299,2401],\quad
 [2499,2601],\quad [2939,3151].
$$

The slack includes all the constant scale factors for large $X$.
For each vector, each $\sigma$ and each ordering of the four
labels, shift these four closed intervals and list them in that
order. Keep the list if it can contain a weakly increasing
four-tuple. Test intersections of lists the same way, using
the maximum lower and minimum upper endpoint at each coordinate.
The exact test starts with $v=0$ and at coordinate $[a,b]$ sets
$v=\max(v,a)$, rejecting if $v>b$. This is sufficient since
the greedy choice gives the smallest possible current coordinate.

| Finite check | Count |
|---|---:|
| Lists kept for the two vectors | $28+32$ |
| Pairs of lists with common point | $19$ |
| Triples with common point | $0$ |
| Lists meeting the original ordered box | $2$, both identity |

The [integer enumeration](checks/test_three_pairings.py) keeps
duplicate lists as separate entries. These tests use just the
closed endpoints. The ordered prime exponents of any actual $t$
belong to at most two lists.

For the size of one summand, each initial segment of the $y_i$
has sum at most that of the corresponding $x_i$, since the
offsets are increasing. Total sums agree. By partial summation
against the decreasing $1/x_i$ we have $\sum_i y_i/x_i\le4$.
Arithmetic-geometric mean gives $\prod_i y_i/x_i\le1$.
Consequently

$$
 |w(t)|\le1,\qquad w(t)=1\quad(t\in\mathcal T). \tag{10}
$$

Both identity contributions are present on $\mathcal T$.
Finally every shifted prime has exponent between $.1614$ and
$.3586$. Any three have combined exponent at least
$.999-.3586>.64$ for large $X$. This is what makes all the
pair estimates simultaneous.

### Cancellation after fixing divisors

For the unscaled weight $w$ we prove, for fixed $A>0$,

$$
 \sum_{h\le X^{.64}}\ \sum_{k\le X^{.10}}
 \left|\sum_{\substack{t\in I\\h\mid t,\ k\mid t-2}}w(t)\right|
 \ll_A XL^{-A}. \tag{11}
$$

Only squarefree $h$ with at most two prime factors contribute.
We may take $k$ odd and $(k,h)=1$. Assign the prime factors
of $h$ injectively to positions. With these positions fixed,
there are at least two free primes. Write $U=X/h$. Their
product must be $2\bar h\bmod k$. For any one original mesh
cell, the free intervals are independent and their product
scale is comparable to $U$.

We justify replacing the remaining prime sums, in this
progression, by their logarithmic integrals divided by
$\varphi(k)$. Temporarily allow repetitions among the free
primes and with the fixed ones. When summed over the moduli,
the added terms cost $O(X^{1-.1614+o(1)})$ by counting integers
with a prime square above this cutoff and using
$\tau(t)\tau(t-2)=X^{o(1)}$. This argument counts the repeated
tuples only for the injective assignments already being used.

For clarity, the following are the details of the distribution
step, as in the [remaining product lemma](SHIFTED_OBSTRUCTION.md#4-distribution-lemma-for-the-remaining-cycles).
The weights $y_i/x_i$ are bounded and have bounded variation on
each free interval. Split off a single free prime of scale $P$
from the remaining product of scale $Q$. Then $PQ\asymp U$,
both scales are $\gg X^{.1614}$ and multiplicities are bounded.
For nonprincipal characters of conductor at most $L^B$ use
Siegel–Walfisz on this prime, omitting at most $O(L)$ prime
divisors of $k$. For larger conductors, write $k=vl$ with $l$
the conductor. Impose coprimality to $v$ on both coefficients.
Cauchy–Schwarz and the [multiplicative large sieve](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=14)
on the primitive sums, for $k\asymp D$, give

$$
 \frac{L^{O(1)}\sqrt U}{D}
 \sum_{v\ll D/L^B}\sqrt{(P+(D/v)^2)(Q+(D/v)^2)}
 \ll UL^{O(1)}
 \left(L^{-B}+P^{-1/2}+Q^{-1/2}+D/\sqrt U\right).
$$

Here $D\le X^{.10}$ and $U\ge X^{.36}$. The principal character
imposes no further exclusions since the free primes exceed $k$.
Partial summation and the prime number theorem replace each
principal prime sum by its integral with arbitrary logarithmic
saving. Choosing $B$ and then the prime savings sufficiently
large absorbs the $O(L^3)$ cells and the harmonic sum over $h$.

In the resulting integral, the density of each **free** prime
in exponent coordinates, with its weight, is

$$
 \frac{d(X^{y_i})}{\log(X^{y_i})}\frac{y_i}{x_i}
       = X^{y_i}\frac{dx_i}{x_i}.
$$

Swap the two offsets assigned to any two free positions.
The fixed positions and their original mesh tests do not
change. The domain in the free $x_i$ is identical and the sum
of their $y_i$ is unchanged. The product integral is therefore
identical, while the permutation sign reverses. This proves
(11). In particular there is no need to identify the individual
prime tuples under the transposition.

## 5. The two nonnegative models

It is possible to impose roughness on $n=t-2$ while retaining
the cancellation. Use
$z_*=X^{1/(\log L)^3}$, $P_*=\prod_{r\le z_*}r$ over primes
and $V_*=\varphi(P_*)/P_*$. Put

$$
 b(n)=\frac{c_X}{V_*}\mathbf1_{(n,P_*)=1},\qquad
 a^\pm(n)=b(n)(1\pm w(n+2)),\qquad n+2\in I. \tag{12}
$$

These weights are nonnegative by (10) and bounded since
$c_X\asymp 1/L$ and $1/V_*\ll\log z_*$. Roughness here is
weaker than the fixed power cutoff of the actual $a_F$.

**Progression tests.** Truncate inclusion-exclusion for the
roughness indicator just before $J=\lceil(\log L)^2\rceil$
prime factors. The pointwise absolute error is at most the
number of squarefree $k\mid(n,P_*)$ with exactly $J$ primes.
Every divisor used, including those in the error, is at most
$z_*^J=X^{o(1)}$. For each $A>0$,

$$
 \sum_{\substack{k\mid P_*\\\omega(k)=J}}\frac1k
 \le \frac{(\sum_{r\le z_*,\ r\ {\rm prime}}1/r)^J}{J!}
 \ll_A L^{-A}.
$$

The same holds with $1/\varphi(k)$ by the same calculation.
Counting $h\mid t,k\mid t-2$ costs $O(X/(hk)+1)$ since any
common divisor divides 2. Thus the sum of all truncation errors
for $h\le X^{.64}$ is $\ll_A XL^{-A}$, using $X^{.64+o(1)}$
for the endpoint errors. Apply (11) to the truncated expansion
for $b(t-2)w(t)$. This proves the claimed agreement of the two
progression counts, including $h=1$.

For $b$ itself, the Chinese remainder theorem for odd $h$ gives,
up to the same summed errors,

$$
 \sum_{\substack{t\in I\\h\mid t}}b(t-2)
 =\frac{c_X |I|}h\prod_{\substack{r\mid h\\r\le z_*,\ r\ {\rm prime}}}
                              (1-1/r)^{-1}.
$$

This follows by retaining just $(k,h)=1$ in the expansion.
Extending the product to all primes dividing $h$ costs
$O(L/z_*)$ in relative error. For the coprime comparison of
either $a^\pm$ only primes above $z_*$ can remove any $n$.
Their removal before division by $\varphi(h)$ costs
$O(XL/z_*)$ per $h$ by boundedness. The case $h=1$ already
gives total mass $c_X|I|$ up to arbitrary logarithmic saving.
Summing with the totient weights proves (7). For $h$ with
prime factors at least $X^{.205}$ the comparison is
$c_X|I|/h$ to the required precision, as it is for $g_X$ by
[the original CRT calculation](PRINCIPAL_MULTIPLES.md#a-reference-weight).

**Evaluation on the exact sample.** On $\mathcal T$ the two
weights are $0$ and $2b(t-2)$. Fix any three primes and their
cell. As the fourth prime varies, the fraction of products
with $(t-2,P_*)=1$ is, uniformly,

$$
 \prod_{2<r\le z_*,\ r\ {\rm prime}}
       (1-1/(r-1)) + O_A(L^{-A})
 =V_*\big(\mathfrak S+o(1)\big).
$$

Indeed $t$ is odd. For each odd $k$ in the truncated expansion
or its error, $k\mid t-2$ gives one unit class for the fourth
prime. Apply [Bombieri–Vinogradov with endpoints](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)
to sum the errors even with the class depending on the fixed
triple. The moduli are $X^{o(1)}$ and the fourth interval has
length comparable to its scale, which exceeds $X^{.20}$.
The tail of the main terms is bounded by the reciprocal
totient estimate above. The product identity follows by dividing
by $V_*$, including the factor 2.

Now use $Lc_X=B_X\mathcal M+o(1)$ as in the
[reference calculation](PRINCIPAL_MULTIPLES.md#a-reference-weight).
This proves (8) even with the indicated selections. In
particular, centering all three pairings leaves the same
nonvanishing signed excess in the plus model. This gives
a limitation on inference from (7), the divisor estimates
and (1) alone. It leaves open arguments using the exact
factorization $n=ab\ell sr$ or additional tests at $t-2$.

## 6. Verification and remaining question

[ThreePairings.lean](BitstringSieve/ThreePairings.lean) contains
23 finite proofs. These include the centered difference, the
level checks, exceptional mass, fractional covers, intersections,
the field calculation in (6), the swap of the two free labels,
offset checks for the first vector, the density ratio inequality
and the two model identities. The analytic estimates and limits
are on paper. The full two-vector multiplicity check is a finite
enumeration in [test_three_pairings.py](checks/test_three_pairings.py),
outside Lean. The script also checks all 64 binary mark patterns,
the rational sieve costs and the reciprocal-square bound in (5).

The remaining question is whether the actual factorization of
$t-2$ permits the simultaneous concentration in (4), even after
the large common prime factors in (5) are excluded. In applying
(4) one may first remove $E_{R_0(X)}$ for any $R_0(X)\to\infty$,
using its $o(1)$ **hit mass**. The comparison models above
explain why studying the six separate divisor averages more
precisely, by itself, need not decide this question.
