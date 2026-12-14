# How much information can all the smaller patterns supply?

Fix an admissible pattern $H$ of $k\ge2$ offsets. Suppose we
could count **every** smaller pattern with arbitrary logarithmic
accuracy, even in each compatible progression with a power
of the interval length left over. Would this information,
together with survival of small-prime sieving, force the
right answer for $H$?

Here is an obstruction. It works with **one set of integers**
and ordinary translates. In this example we can prescribe
the main term for $H$ to be any fixed nonnegative multiple
of its Hardy–Littlewood prediction. At multiplier zero we
can prohibit $H$ completely. Every fixed pattern that does
not contain any translate of $H$ retains the usual prediction.
This includes all the smaller patterns at once.

This result concerns what can be deduced from the indicated
data. The substitute set is not the primes. In particular
it has only passed a sieve of depth $x^{o(1)}$. The
[border in the paper](README.md#result) uses all primes
through the square root.

## 1. Statement

Normalize $\min H=0$ by translation. Fix $0\le t<\infty$.
For any finite set $C$ of distinct nonnegative offsets put
$$
     e_H(C)=\#\{u\in\mathbb Z:u+H\subseteq C\},\qquad
     \nu_p(C)=\#(C\bmod p).
$$
Use $0^0=1$. For an admissible $C$ of size $j$ define
$$
 S_q(C)=
   \underbrace{\prod_p\frac{1-\nu_p(C)/p}{(1-1/p)^j}}_{\mathfrak S(C)}
   \prod_{p\mid q}(1-\nu_p(C)/p)^{-1}.
$$
Call $a\bmod q$ compatible if $\gcd(a+c,q)=1$ for every
$c\in C$. We allow $q=1$.

There exists a set $B\subset\mathbb N$ with the following
properties.

1. For $D$ a sufficiently large power of two, every
   $m\in B\cap[D,2D)$ has no prime factor through
   $Z_D=D^{1/(\log\log D)^2}$.
2. Take any fixed $j\ge1$, $\eta,\epsilon>0$ with
   $\eta,\epsilon<1$ and any $A>0$. Uniformly for integer
   $X$ sufficiently large, $C\subseteq[0,X]$ of size $j$,
   intervals $I\subseteq[X,2X]$ of length $N\ge X^\eta$
   with integer endpoints (left open, right closed),
   $q\le N^{1-\epsilon}$ and compatible $a$, we have
   $$
   \begin{aligned}
    &\#\{n\in I:n\equiv a\bmod q,\ n+C\subseteq B\}\\
    &\qquad =
        \frac{t^{e_H(C)} S_q(C)}{q}
            \int_I\frac{du}{\prod_{c\in C}\log(u+c)}
        +O_{A,j,\eta,\epsilon,H,t}\left(\frac{N}{q(\log X)^A}\right).
                                                                  \tag{1}
   \end{aligned}
   $$
   For an inadmissible $C$ take the main term to be zero.
   Then the count eventually vanishes, since some $p\le j$
   divides a member at every start.
3. At $t=0$ no translate of $H$ lies in $B$, including
   across dyadic boundaries.

In particular $e_H(H)=1$. For $j<k$ the main term in (1)
is unchanged at every $t$. At $j=1$ even the sum over
$q\le N^{1-\epsilon}$ of the maximum error over reduced
classes admits every logarithmic saving by using $A+2$.
The assertion only concerns compatible classes.
It would be wrong to assume $B$ has no large elements
divisible by primes above its sieve cutoff.

For example, one can have no pairs at distance two and
still get the predicted main term for **every** fixed
pattern with no two entries at distance two. With
$H=\{0,2,6\}$ and $t=0$ the example even has the usual
twin prime prediction, and the reflected pattern
$\{0,4,6\}$ keeps its prediction as well.

## 2. A local probability law

Choose $0<r\le1/2$ so that $|t-1|r\le1-r$. Independently
at each $u\in\mathbb Z$ draw a binary word on $u+H$.
Give one specified word with $a$ zeros and $b$ ones mass
$$
        r^b\left((1-r)^a+(t-1)(-r)^a\right).                    \tag{2}
$$
This is nonnegative. At $a=0$ the mass is $t r^k$.
At $a\ge1$, $|t-1|r^a\le(1-r)^a$.
The change from independent bits sums to zero over the
two choices of **any one** free bit, since it is
$(t-1)r^k(-1)^a$. Thus the total mass is one, and every
proper marginal is independent with success probability
$r$. When $t=0,r=1/2$ this just draws uniformly from
words with an odd number of zeros.

Keep a site $m$ at this step if **all** the words
covering it give it a one. Each site belongs to $k$
words. For any finite $S\subset\mathbb Z$ this gives
$$
      \Pr(\text{all sites in }S\text{ kept})
          =r^{k|S|} t^{e_H(S)}.                                \tag{3}
$$
Indeed, the word at $u$ contributes $r^{|(u+H)\cap S|}$
times $t$ just when the entire translate is requested,
with multiplier one otherwise. The intersection sizes
sum to $k|S|$ by counting incidences. Independence between
words justifies multiplication even when the translates
overlap. The veto at $t=0$ works everywhere on the line.

Let $V(z)=\prod_{p\le z}(1-1/p)$. On a dyadic block
$[D,2D)$ additionally require that $m$ survive the
sieve through $Z_D$ and an independent Bernoulli test
of probability
$$
              \frac{1}{r^k V(Z_D)\log m}.
$$
This is at most one for sufficiently large $D$, since
$1/V(Z_D)\ll\log Z_D$ by the prime harmonic sum. Take
nothing on earlier blocks. All the additional random
tests are independent of all the original words.
These rules define the random set $B$. For a given
start satisfying the deterministic sieves the probability
of inclusion of $n+C$ is now exactly
$$
          t^{e_H(C)}\prod_{c\in C}
                   \frac{1}{V(Z_{D(n+c)})\log(n+c)},           \tag{4}
$$
where $D(m)$ is the left endpoint of the block of $m$.
The random words are **not** restarted at the block
boundaries.

## 3. Evaluating the expectation

Write $L=\log X$ and split $I$ into $O_j(1)$ intervals
on which each cutoff $Z_c=Z_{D(n+c)}$ is constant.
Use half-open real blocks adjusted by one unit for
integer endpoints if necessary. Let $Z_-,Z_+$ be the
least and largest cutoffs on such a piece. Both have
logarithm $(1+o(1))L/(\log L)^2$ uniformly.

At $p\le Z_+$ let $\nu'_p$ count the distinct residues
of those offsets $c$ with $Z_c\ge p$. If $p\mid q$ the
sieve requirement is automatic in the chosen progression.
On any subinterval $J$ of the piece, the number passing
the deterministic sieves in the progression equals
$$
   \frac{|J|}{q}\prod_{p\le Z_+,\ p\nmid q}(1-\nu'_p/p)
              +O_{A,j,\eta,\epsilon}\left(\frac{N}{qL^A}\right) .       \tag{5}
$$
This tolerates subintervals of any length. Indeed, truncate
inclusion-exclusion at consecutive even and odd orders
about $m=\lfloor(\log L)^{3/2}\rfloor$. For a product of
$h$ primes one gets at most $j^h$ progression classes by
the Chinese remainder theorem. The total rounding cost
is at most $(1+j Z_+)^{m+2}=X^{o(1)}$, absorbed since
$N/q\ge X^{\eta\epsilon}$. The discrepancy between the
two model bounds relative to $|J|/q$ is bounded by
$$
   \frac{(j\sum_{p\le Z_+}1/p)^h}{h!}
       \ll_{A,j} L^{-A}
$$
for $h=m+O(1)$, by the prime harmonic sum and $h!\ge(h/e)^h$.
These are the elementary alternating upper and lower
bounds for the union of forbidden events.

Multiplying the product in (5) by $\prod_c V(Z_c)^{-1}$
gives $S_q(C)$ up to relative error $O_j(L/Z_-)$.
Here are details when the offsets and $q$ vary.

* Through $Z_-$ the local factors agree. Beyond $Z_-$,
  away from divisors of $q\prod_{c<c'}(c'-c)$, each
  local factor of either product is $1+O_j(p^{-2})$.
  Indeed, for the finite product use the number of
  active offsets at that prime instead of $j$.
* The exceptional primes above $Z_-$ cost $O_j(1/p)$
  each in the log ratio, and there are $O_j(L)$ of
  them. Both products are at most a fixed power of $L$
  by the same separation and the prime harmonic sum.

Consequently the replacement costs less than any log
power, uniformly. Apply partial summation to (5)
with the decreasing weight $\prod_c 1/\log(u+c)$
and use (4). The fixed powers of $L$ from the factors
$1/V(Z_c)$ are absorbed by increasing $A$ in (5).
This gives (1) for the expectation, including the
integral with the individual shifted logs.

## 4. One realization for all tests

For fixed test data, let $I_n$ be the inclusion indicator
at a start in the progression. It depends only on the
Bernoulli variables at $n+C$ and the words at $n+C-H$.
Different starts can share a random variable only when
their difference lies in $(C-H)-(C-H)$, since $H$ is
nonempty. There are at most $j^2 k^2$ such differences.
Color the finite graph of starts greedily with at most
$1+j^2 k^2$ colors. Within one color the indicators are
jointly independent. This works even if the diameter
of $C$ is of order $X$.

Set $M=N/q$. For any positive integer $b$ the centered
sum has $2b$-th absolute moment $O_{b,j,k}(M^b)$.
Within one color, expand the power. A term with a
singleton index has mean zero and the remaining lists
have at most $b$ distinct indices among $O(M)$ starts.
Each product has absolute value at most one. Sum across
the bounded number of colors using the triangle inequality
in $L^{2b}$. The probability of a deviation exceeding
$M^{3/4}$ is therefore $O_{b,j,k}(M^{-b/2})$.

There are $O_j(X^{j+4})$ tests at integer scale $X$
by counting offsets, endpoints, modulus and residue.
Since $M\ge X^{\eta\epsilon}$, choose $b$ large enough
that the sum of all the failure probabilities over $X$
converges. The probability of any failure beyond $X_0$
is then bounded by a tail tending to zero. Almost surely
the error $M^{3/4}$ works eventually for all the tests,
and is $O_A(M/L^A)$ for every fixed $A$. Intersect over
integer $j$ and positive rational $\eta,\epsilon<1$.
Decreasing the exponents slightly covers the real
parameters. This proves the existence of a single set
as claimed.

## 5. Scope of the obstruction

One can vary $t$ in (1) while keeping every predicted
main term for patterns of fewer than $k$ sites, even
with the indicated uniformity. There is also an exact
finite statement. Before drawing the words, the
expectations of **all** products of inclusion indicators
at fewer than $k$ distinct sites are independent of
$t$ if a common $r$ works for the values being compared.
Arbitrary deterministic weights on the starts preserve
this agreement. This follows directly from (4) and the
deterministic sieve. In particular every term involving
at most one indicator in the
[finite correction](COMPOSITE_TUPLES.md#2-finite-cancellation)
has the same expectation in these examples.

Care is needed with that last observation. In the finite
identity the divisor weights must equal one at every
selected site. The original weights through a **fixed
power** of $X$ need not satisfy this for $B$. For
weights supported below $Z_-$ this issue goes away.
The [short prime interval calculation](BAND_COUNTS.md)
gives an example where the signed count itself can be
tested against the construction.

For the real primes the missing information might come
from factorizations beyond the small-prime sieve, from
estimates involving the joint $k$ positions, or from
other arithmetic identities. Formula (1) does not
simulate those inputs. In particular it provides no
argument against the Hardy–Littlewood prediction for
the primes themselves.

## 6. Checks

[PatternMasks.lean](BitstringSieve/PatternMasks.lean)
verifies nonnegativity, normalization, the all-ones
probability, the inclusion probabilities for proper
subsets and the product formula for specified intersection
sizes. [The exact tests](checks/test_pattern_masks.py)
sum all proper subword probabilities for lengths two
through six using rational arithmetic. They also
convolve overlapping translates on seven sites, including
masks meeting the boundary, and compare every subset
probability to (3). The passage to one infinite set
and the arithmetic estimates here are outside Lean.

## 7. A second test supported on the actual primes

The sieve cutoff in the first example raises a natural
question. Can one separate the same estimates **on the
true primes**? This is possible if we allow bounded
nonnegative weights. It also works for an ordinary
subset of primes if we allow a fixed density factor.

### 7.1. A sparse change of weights

Let $P$ denote the actual prime indicator. Call a
translate of $H$ active if all its members are prime.
Draw the independent words (2) only on active
translates. Put
$$
     w(m)=P(m)\prod_{u:\,u+H\ \mathrm{active},\ m\in u+H}
                      \frac{\xi_u(m)}{r}
$$
where $\xi_u(m)$ is the corresponding bit. Then
$0\le w\le r^{-k}P$ and $w=P$ outside primes belonging
to a copy of $H$. In particular the number of changed
sites in $[X,2X]$ is $O_H(X/L^k)$ by the
[upper sieve](COMPOSITE_TUPLES.md#52-an-estimate-with-one-prescribed-product)
with no prescribed product, applied to starts within
a bounded distance of the interval. This bound uses
no lower estimate for the actual prime tuples.

For any finite set $S$ of sites,
$$
       \mathbb E\prod_{m\in S}w(m)
           = t^{e_H(S)}\prod_{m\in S}P(m).                        \tag{6}
$$
If a member is composite both sides vanish. Otherwise
all copies within $S$ are active. In each active word
the normalization cancels all powers of $r$ in its
marginal, leaving precisely the factor in (6). In
particular $t=0$ forces zero product on **every**
translate of $H$.

This gives a single realization with the following
uniform comparison to the **actual counts**, whatever
their asymptotics. In the ranges of (1), now for any
residue class, and for every fixed $\delta>0$,
$$
    \sum_{n\in I,\ n\equiv a\bmod q}
     \left(\prod_{c\in C}w(n+c)-
           t^{e_H(C)}\prod_{c\in C}P(n+c)\right)
             = O\big((N/q)^{1/2+\delta}\big).                   \tag{7}
$$
This follows by Section 4 with the same bounded degree,
using bounded summands and deviation threshold
$M^{1/2+\delta}$. The failure probability is now
$O(M^{-2b\delta})$. Take a countable intersection for
rational $\delta>0$. The same proof allows any
prespecified polynomial number of additional deterministic
coefficient arrays of modulus at most one multiplying
the summands. One must fix the arrays independently
of the random words.

Thus every test on fewer than $k$ distinct positions
in these ranges survives a change confined to
$O_H(X/L^k)$ prime sites. At $t=0$ these weights erase
all the targeted tuples. At $t=2$ their weighted count
agrees with twice the true count up to the error in
(7). These conclusions use no assumption that the
true count has its predicted order.

### 7.2. An actual partition of the primes

There is also a simultaneous version. Partition the
primes into finitely many classes so that no class
contains any translate of $H$, while every prescribed
color assignment on any pattern avoiding $H$ has its
independent share of the actual prime count, to the
accuracy of (7).

Let $p$ be any prime divisor of $k$ and $d=1+\max H$.
Use $d$ coordinates over $\mathbb Z/p\mathbb Z$ as
colors, so there are $Q=p^d$ colors. Assign coordinate
$u\bmod d$ to the translate $u+H$. Translates using
the same coordinate are disjoint. At that coordinate
give the $k$ sites of the translate a uniformly
random vector **with sum one modulo $p$**. Do this
independently for every translate, on all integers.
Fill every unused site-coordinate pair independently
and uniformly.

Each proper subvector is uniform, by completing all
but one free entry arbitrarily and solving for that
entry. A constant vector has sum zero since $p\mid k$,
so there is no monochromatic translate. If $e_H(C)=0$,
the colors on $n+C$ are independent uniform colors.
Restrict to the primes. For any assignment of the $j$
colors the expected count in the progression is exactly
$Q^{-j}$ times its true prime count. The same moment
proof as in Section 4 gives (7) for this difference,
simultaneously for all color assignments and all
patterns avoiding $H$. For example, each class has
relative density $1/Q$ in the primes, by the singleton
case, the prime number theorem and dyadic summation.

This partition leaves the full set of primes intact.
Its smaller correlations cannot specify how colors
combine on a whole copy of $H$.

### 7.3. What the prime indicator adds

These two tests leave different gaps. The weights in
(6) can exceed one. The classes in Section 7.2 have a
density loss. If one required $0\le w\le P$ **and**
preserved the total count to $o(X/L^k)$ across the
interval and its bounded shifts, then
$$
   0\le\sum_n\left(\prod_{i\in H}P(n+i)-\prod_{i\in H}w(n+i)\right)
       \le\sum_{i\in H}\sum_n(P(n+i)-w(n+i))
       =o(X/L^k)
$$
by telescoping. This prevents either device from
being a counterexample for the true unweighted primes.
The estimate also identifies a possible way forward
using one-sided bounds if one can get that accuracy.

[Exact finite tests](checks/test_pattern_masks.py)
check the word laws for both constructions. The
arithmetic and existence arguments in this section
are outside Lean.
