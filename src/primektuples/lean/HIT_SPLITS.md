# The number of balanced splits with at least one hit

For the wider band from [the reflection argument](WIDE_DIVISORS.md),
the proposed bound was $0.710$ per sign. The following estimates
are unconditional. The distribution results used here are those of
[Pascadi, Propositions 4.4 and 5.2](https://arxiv.org/pdf/2505.00653v2#page=20).
The proof uses the short prime in **every** balanced split. It also
applies outside the wider band.

## 1. Statement

Let $X=x+2$, $L=\log X$, $u=\lfloor X^{1/5}\rfloor$, $v=u+1$ and

$$
 \mathfrak S=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right),
 \qquad \mathcal N=\frac{\mathfrak S X}{L^2}.
$$

An eligible member is squarefree in $[2,X]$ with every prime factor
above $u$. For each sign $\epsilon\in\{2,-2\}$ count splits

$$
 t=m+\epsilon=cde,\qquad 1<c<d<e<cd=k
$$

with both members eligible. Let $T_\epsilon$ be the count and let
$T_W$ restrict it to $e\in W=(X^{2/5},X^{7/15}]$, suppressing the
sign. Define $Q_W$ by counting such a split once if the set

$$
 \{a\mid m:\ \max(X^{2/5},X/k)<a<\sqrt m\}
$$

is nonempty. These are precisely the splits in $W$ with at least one
long hit since $X/k\ge e>X^{2/5}$. One integer $t$ can give more
than one split. No split is counted twice because of two successful
divisors.

For each sign, even with no further restriction on the size of $t$,

$$
 \boxed{\limsup_{X\to\infty}\frac{Q_W}{\mathcal N}
 \le\limsup_{X\to\infty}\frac{T_W}{\mathcal N}<0.627.} \tag{1}
$$

For the [signed test](ABSENT_DIVISORS.md#7-consequences-for-the-signed-prime-pair-test),
let $S$ count all long hits with multiplicities in both directions
and put $E=r_{13}+6r_{34}+36r_{44}$, where $r_{ij}$ counts starts
with unordered member prime-factor counts $(i,j)$. Then

$$
 \boxed{\limsup\frac{S-E}{\mathcal N}<2.409,\qquad
        \limsup\frac S{\mathcal N}<2.453.} \tag{2}
$$

In particular the eligible prime-pair count satisfies
$N\ge C_{\le X}-(2.409+o(1))\mathcal N$ in the notation of the
[original splitting identity](SWITCHED_SEMIPRIMES.md#1-which-term-needs-an-upper-bound).
Section 6 separates the contribution of the stronger sieve from
the improvement due to the divisor test.

The previous signed upper constant was $2.887$. The intermediate
goal $2.879$ follows already by inserting (1) into the
[earlier calculation](WIDE_DIVISORS.md#a-sufficient-target-at-full-size).
We get (2) by using the same stronger sieve in the complement as
well. No lower bound for $C_{\le X}$ of the required size is proved
here. Nor does (1) by itself show that a positive fraction of $T_W$
has no hit.

## 2. Why the short factor matters

First omit the test on $m$. Let $U$ count the resulting triples in
a region of the ordered splits, and let $T$ count the same triples
after testing $m$. We will use the estimate

$$
 U=(J_*+o(1))X/L
 \quad\Longrightarrow\quad
 \limsup T/\mathcal N\le \frac{10}{3}J_* . \tag{3}
$$

The regions needed are the full region, $W$, and complements of
fixed exponent bands in $k$, including a distinction between prime
and composite $e$. The earlier absolute error estimate gave the
coefficient 4. Here we retain the signs in a linear sieve of level
approaching $X^{3/5}$ from below.

Discard $t<X/L^{20}$ at cost $O(X/L^{20})$ since a rough integer
through $X$ has at most four prime factors with multiplicity.
By the [small-parts lemma](BitstringSieve/SwitchedSemiprimes.lean),
$c,d$ are prime. Indeed if either were composite, then
$e>d>X^{2/5}$ and $c>X^{1/5}$ would imply $t>X$. Crucially,

$$
 X^{1/5}<c,\qquad c^3<t\le X .
$$

Cover the region from outside by boxes with coordinate ratios at
most $1+\eta$ for a fixed small $\eta>0$. Keep the prime tests on
$c,d$ and the rough squarefree test on $e$, including any specified
prime or composite restriction on $e$. Inside a box allow repeated
prime factors of $cde$ and ignore the ordering. The extra triples
with a repeated factor cost $O(X/u)$ altogether, since their product
is divisible by $p^2$ for some $p>u$ and has bounded multiplicity.
The sieve is applied to whole boxes. Section 6 gives the masses in
the limit $\eta\downarrow0$.

For a box write $Y$ for the product of its upper endpoints, so
$X/L^{20}\le Y\ll X$. Group $n=c$ and $j=de$. Their coefficients
$\alpha_n,\beta_j$ are the box prime indicator and the number of
admissible factorizations $de=j$ in the box. The latter is bounded
by an absolute constant because $d$ is a prime factor of $j$ and
$j$ is rough. Subdivide into dyadic intervals $n\sim N_0,j\sim M$
so $N_0 M\asymp Y$. In the proof $N_0$ denotes a length.
For every fixed sufficiently small $\delta>0$ and all large $X$,

$$
 Y^{2\delta}\le N_0\le Y^{1/3+\delta}.
$$

The sequence $\alpha$ satisfies
[Pascadi's Definition 4.3](https://arxiv.org/pdf/2505.00653v2#page=20).
For moduli through a fixed large power of $\log N_0$ use
[Siegel–Walfisz](https://personal.science.psu.edu/rcv4/571s25/Class571-06.pdf#page=13)
at both endpoints, with partial summation for the prime count.
Excluding primes dividing an auxiliary integer $b$ costs
$O(\omega(b))$, allowed by the divisor factor in that definition.
Above the logarithmic cutoff the trivial bounds
$O(N_0/q+1+N_0/\varphi(q))$ suffice, by increasing the power for
each requested saving. The prime support also gives the required
least-factor cutoff $Y^{1/(\log\log Y)^3}$.

For an odd modulus $q$ put

$$
 \Delta(q)=\sum_{n,j}\alpha_n\beta_j
 \left(\mathbf1_{nj\equiv\epsilon\pmod q}
       -\frac{\mathbf1_{(nj,q)=1}}{\varphi(q)}\right).
$$

We use two results from Pascadi's
[On the exponents of distribution of primes and smooth numbers](https://arxiv.org/abs/2505.00653v2).

1. [Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20)
   bounds a signed sum of $\Delta(q_1q_2q_3)$ by
   $O_A(Y/L^A)$ for every fixed $A$, with independent bounded
   coefficients on odd $q_i\sim Q_i$, provided

$$
 Q_1\le N_0Y^{-\xi},\qquad
 N_0^2 Q_2 Q_3^2\le Y^{1-15\xi},\qquad
 N_0^2 Q_2^5 Q_3^2\le Y^{2-40\xi}. \tag{4}
$$

   Both fixed residues $2,-2$ are allowed. Bounded sequences are
   rescaled to be 1-bounded. A factor equal to 1 can be isolated
   in a constant dyadic interval.
2. [Proposition 5.2](https://arxiv.org/pdf/2505.00653v2#page=24)
   supplies the factorization needed for these inequalities.
   For $0<\delta<10^{-5}$ and $N_0$ as above, every modulus in
   the upper linear sieve support $\mathcal D^+(Y^{3/5-50\delta})$
   factors as $q_1q_2q_3$ with

$$
 q_1\le N_0Y^{-\delta},\qquad
 N_0^2 q_2 q_3^2\le Y^{1-\delta},\qquad
 N_0^2 q_2^5 q_3^2\le Y^{2-\delta}. \tag{5}
$$

We need a sum of products of three independent coefficients, so
pointwise factorization alone is insufficient. Sections 3–4 give
the passage to such coefficients, including the small primes.

## 3. Two upper sieve weights

Let $P$ be a finite set of odd primes. For a squarefree product
$q=p_1\cdots p_r$ with $p_1>\cdots>p_r$ in $P$, put

$$
 \lambda_D(q)=\mu(q)\mathbf1_{q\in\mathcal D^+(D)},\qquad
 q\in\mathcal D^+(D)
 \ \Longleftrightarrow\
 p_1\cdots p_{i-1}p_i^3\le D\quad\text{for all odd }i\le r .
$$

Include $q=1$. These conditions imply $q\le D$ by applying the
last odd test. For a vector $0\le g(p)\le1$ write

$$
 V_P(g)=\prod_{p\in P}(1-g(p)),\qquad
 R_D(P,g)=\sum_{q\mid\prod_{p\in P}p}\lambda_D(q)\prod_{p\mid q}g(p).
$$

For a prefix $b$ failing for the first time, let $P_b$ be the primes
in $P$ smaller than its last prime. The length of $b$ is odd.
All subsets excluded from the expansion of $V_P$ have a unique
such prefix, with an arbitrary subset of $P_b$ appended. Thus

$$
 R_D(P,g)=V_P(g)+
 \sum_{b\ {\rm first\ failure}}\left(\prod_{p\in b}g(p)\right)V_{P_b}(g).
 \tag{6}
$$

In particular the divisor weight $R_D(P,\mathbf1_{p\mid m})$ is
nonnegative on every integer and equals 1 when no prime in $P$
divides $m$. Also if $0\le h\le g<1$ pointwise, then

$$
 \frac{R_D(P,h)}{V_P(h)}\le \frac{R_D(P,g)}{V_P(g)} . \tag{7}
$$

Indeed each correction after division has numerator
$\prod_{p\in b}g(p)$ and denominator $\prod_{p\in P\setminus P_b}(1-g(p))$.
Decreasing the densities decreases the numerator and increases
the denominator. Setting a density to zero simply deletes that
prime from the sum and product.

Choose the following parameters in order. Fix $\delta$ as above,
then $0<\nu<\delta/4$. Set

$$
 D=X^{3/5-60\delta},\qquad D_0=X^{\delta/4},\qquad w=X^\nu,
 \qquad P_0=\{2<p<w\},\qquad P_1=\{w\le p<v\}
$$

where $p$ runs over primes. Use the product of the upper weights
of levels $D_0,D$ on $P_0,P_1$ respectively. Every eligible neighbor
passes both tests. Oddness is automatic from $t$ odd and the even
gap. The product majorizes the indicator of a split with at least
one hit, even when the hit multiplicity exceeds one.

For $g(p)=1/(p-1)$ on odd primes let $V(z)=\prod_{2<p<z}(1-g(p))$.
The dimension-one product estimates follow from Mertens' theorem
by taking out the absolutely convergent twin-prime product. In
particular $V(z)\sim\mathfrak S e^{-\gamma}/\log z$, with relative
error $O(1/\log z)$. For the full set of odd primes below $z$
we use the [ordinary Rosser main term, equation (4.9) in Lichtman](https://arxiv.org/pdf/2109.02851#page=17),

$$
 R_H(\{2<p<z\},g)=
 V(z)\big(F(\log H/\log z)+o(1)\big) \quad (z\le H).
$$

Here $F(s)=2e^\gamma/s$ for $1\le s\le3$ and $F(s)\to1$ as
$s\to\infty$ by the [linear sieve](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
The local function at 2 can equivalently be set to zero.
Use the formula for $P_0$, and compare $P_1$ to the full range
through $u$ using (7). With $s_0=\delta/(4\nu)$ and
$s=\log D/\log v$, this gives

$$
 R_{D_0}(P_0,g) R_D(P_1,g)
 \le V(v)\big(F(s_0)+o(1)\big)\big(F(s)+o(1)\big). \tag{8}
$$

The small primes cost a factor tending to one as $\nu\downarrow0$
at fixed $\delta$. Keeping them separate makes the number of large
prime variables bounded independently of $X$.

## 4. The signed error in a box

Expanding the product of the two weights gives moduli $q=q_0b$,
where $q_0$ is supported on $P_0$ with $q_0\le D_0$ and $b$ on
$P_1$ with $b\le D$. Their decomposition is unique. We claim,
for each fixed $A$,

$$
 \sum_{q_0,b}\lambda_{D_0}(q_0)\lambda_D(b)\Delta(q_0 b)
 \ll_{A,\delta,\nu} Y/L^A . \tag{9}
$$

The weights are restricted to the squarefree products just specified.
The signs stay inside the sum. Here are details of the separation
needed to apply (4).

**Uniform placement of the prime factors.** Write $b=p_1\cdots p_r$
in descending order. Because $p_i\ge w$, we have $r\le 1/\nu$.
Fix $r$ and dyadic ranges for each $p_i$. If the ranges meet the
ordering and support tests, take one tuple in the intersection.
We have $D\le Y^{3/5-50\delta}$ for large $X$, even in the bottom
boxes. Apply (5) to that tuple. This partitions the labelled
positions into three groups. Keep the same groups throughout these
dyadic ranges. For any choices of primes in them the products in
each group change by at most $2^r$. This comparison even allows
repetitions after the ordering tests are separated.

Append $q_0$ to the first group, then localize each of the three
resulting products to a dyadic interval. The first size is at most
$2^r D_0 N_0Y^{-\delta}\le N_0 Y^{-\delta/2}$ for large $X$.
In the last two bounds of (5) we lose at most a constant depending
on $r$. Thus (4) holds, for example with $\xi=\delta/100$.
The construction includes $b=1$ by taking all three groups empty
before appending $q_0$.

**Separating the ordering and support tests.** We give an exact
finite Fourier argument to preserve the original Rosser weights.
Each constraint is either $p_i>p_{i+1}$ or an upper bound on a
monomial with fixed integer exponents. Put $H=\lceil X^4\rceil$
and $a(p)=\lfloor H\log p\rfloor$. Distinct primes here have
distinct labels for large $X$, so strict order is preserved.
For a monomial $m'$ tested against $D$, replace $D$ by
$\lfloor D\rfloor+1/2$. The integer $m'$ has logarithmic distance
$\gg1/X$ from this threshold, by considering the two nearest
integers. Consequently the test is exact after replacing the
logarithms by the labels, multiplying the threshold logarithm by
$H$ and rounding it down. The sum of rounding errors on the left
is $O_r(1)$.

All these tests are now interval indicators of sums of individual
labels with fixed integer coefficients. Take a cyclic group of
order $\lceil X^6\rceil$, large enough for all the signed sums
to be represented without ambiguity. An interval indicator on
this group has normalized Fourier coefficients with absolute sum
$O(L)$, by the geometric series bound
$O(1/\min(j,\lceil X^6\rceil-j))$ at nonzero frequency $j$.
Expand each test. At fixed frequencies the resulting phase is a
product of separate phases on the labelled primes. The total
absolute coefficient cost is $L^{O_r(1)}$.

**Collecting the coefficients.** For each group sum its separate
phases over its internal factorizations, including the small
weight $\lambda_{D_0}(q_0)$ in the first group. The factor $q_0$
is determined by the primes below $w$. Factorizations of the
other part into labelled prime slots have multiplicity at most
$r!$. Hence the three coefficients are independently bounded by
constants depending only on $\nu$. The sign $(-1)^r$ is fixed.
There is no residual coprimality test between groups. The strict
ordering, already enforced by the Fourier expansion, excludes
repeated prime slots in the original sum. Proposition 4.4 allows
the intermediate moduli to have repeated factors.

Apply (4) to these coefficients. The number of dyadic choices and
the Fourier cost are both $L^{O_\nu(1)}$, so increasing the requested
logarithmic saving proves (9). In particular we have avoided an
absolute-value estimate over individual moduli beyond the square root.

**Principal term.** Every prime in the original modulus $q_0b$
is at most $u$, whereas every prime of $cde$ exceeds $u$. Thus
$(cde,q_0b)=1$ identically and the main term in $\Delta(q_0b)$
uses the entire box count divided by $\varphi(q_0b)$. Multiplicativity
on the squarefree moduli of the original sum gives exactly the
product in (8). This reasoning applies after recombining the Fourier
expansion.

## 5. Evaluating the bound for the wider band

Sum (8)–(9) over $O_\eta(L^3)$ boxes, choosing $A$ sufficiently
large. First take $X\to\infty$ at fixed $\eta,\delta,\nu$. Since
$s\to5(3/5-60\delta)<3$, the upper sieve coefficient in units of
$\mathfrak S/L$ is at most

$$
 \frac{2}{3/5-60\delta}\,F\left(\frac{\delta}{4\nu}\right).
$$

Take $\nu\downarrow0$, then $\delta\downarrow0$, giving $10/3$.
All the sieve and distribution estimates were used at fixed
positive distances from their endpoints. Shrinking the outer box
ratio to one gives (3) by the mass evaluations below.

For clarity, let $z$ denote the exponent corresponding to the
largest factor, $z=1-\log k/L$, and write

$$
 P(s)=\frac{\log(5s-1)}s,\qquad
 \rho(z)=\frac{1+\log(5z-1)}z\quad (2/5\le z\le1/2).
$$

The actual exponent $\log e/L$ differs from $z$ by
$O(\log L/L)$ on the retained products. In the interior of $W$
the inequalities $d<e<cd$ are automatic since $d\le k/v$.
For fixed $k$ count $e$ up to $X/k$ by the prime number theorem.
A prime contributes density $1/z$ in units of $1/L$ and a product
of two primes contributes

$$
 \int_{1/5}^{z/2}\frac{dy}{y(z-y)}
 =\frac{\log(5z-1)}z .
$$

Here and below endpoints of exponent intervals have measure zero.
The integral follows by summing the smaller prime reciprocally,
counting the larger prime last, with the diagonal and lower endpoint
subtraction of lower order. Similarly the reciprocal prime sums for
$c<d$ at exponent sum $s$ have density
$\int_{1/5}^{s/2}dy/(y(s-y))=P(s)$.
Thus the unsieved coefficient in (3) for $W$ is

$$
 J_W=\int_{2/5}^{7/15}P(1-z)\rho(z)\,dz .
$$

These calculations also follow from the
[earlier supply calculation](WIDE_DIVISORS.md#3-bounding-the-reverse-doubles-at-full-size)
before applying the sieve. The [rational check](checks/test_hit_splits.py)
gives $J_W<0.188099$, so $(10/3)J_W<0.627$. This proves (1).

In fact the **same upper bound applies to the combined charge**
$Q_W+B_{\rm rev}$, where $B_{\rm rev}$ counts the reverse doubles
of [(3) in the preceding note](WIDE_DIVISORS.md#2-which-misses-can-be-removed).
Each such double has no forward hit. Thus $Q_W+B_{\rm rev}\le T_W$
pointwise. Adding a separate upper estimate for $B_{\rm rev}$ to
the new bound for $T_W$ would pay for the same split twice.

### Almost every individual largest part

There is also a local version retaining the full range of member
sizes. Fix a sign and let $T_e^*,Q_e^*,B_e^*$ be the corresponding
counts for one rough squarefree $e\in W$. For any fixed $\tau,A>0$,
outside $O_{\tau,A}(R/L^A)$ exceptions in each $(R,2R]\cap W$,

$$
 Q_e^*+B_e^*\le T_e^*\le
 \left(\frac{10}{3}P(1-\log e/L)+\tau\right)
 \frac{\mathfrak S X}{eL^2} .
$$

Indeed restrict $e$ to any subset of the block. This only changes
$\beta_j$ in Section 2, whose bound is unchanged. For an individual
$e$ put $s=1-\log e/L$. Counting prime pairs $c<d$ with $cd\le X/e$
before testing the neighbor gives the upper estimate
$(P(s)+o(1))X/(eL)$, uniformly for $8/15\le s<3/5$, by the same
reciprocal sum over $c$ as above. The part with $t<X/L^{20}$
costs $O(X/(eL^{20}))$ per $e$. In the outer boxes the top product
endpoint grows by at most $(1+\eta)^3$, and the extra pairs near
the diagonal have both primes $O(\sqrt{X/e})$, hence contribute
$O(X/(eL^2))$ before sieving. These estimates are uniform even
when the chosen subset is sparse.

Choose the fixed parameters so the main upper coefficient is
at most $(10/3)P(s)+\tau/2$. By (9)
the total additional error is $O_{\tau,J'}(X/L^{J'})$ for any
fixed $J'$. Apply the estimate to the subset of failures. Each
failure consumes at least a constant times $\tau X/(RL^2)$
of this error, so $J'>A+2$ suffices. This argument uses a
distribution theorem for an average over the chosen subset.
It does not assert uniform distribution for one fixed $e$.

## 6. The signed constant

For the full ordered region the unsieved coefficient in (3) is
[the earlier integral (15)](SWITCHED_SEMIPRIMES.md#7-a-numerical-upper-bound-even-at-the-square-root),

$$
 J=\int_{1/3}^{2/5}\frac{\log(z/(1-2z))}{z(1-z)}\,dz
    +\int_{2/5}^{1/2}P(1-z)\rho(z)\,dz .
$$

In the first interval $e$ is prime up to a negligible boundary
strip. The ordering $d<e$ requires $\log c/L>1-2z+o(1)$,
so replace $1/5$ by $1-2z$ in the reciprocal integral for
$c<d$. The exponent region ends at $1/2$ because $e<cd$.
The part with composite $e$ has coefficient $3F_0$ where

$$
 F_0=\frac13\int_{2/5}^{1/2}P(1-z)\frac{\log(5z-1)}z\,dz .
$$

Each four-prime member has precisely three balanced splits.

For the outer boxes in (3), a coordinate ratio at most $1+\eta$
enlarges the top product cutoff to at most $(1+\eta)^3X$ and
changes each exponent inequality by $O(\log(1+\eta)/L)$.
The exponent integrals use bounded densities on the compact ranges
above. One can first remove strips of fixed width around their
boundary lines, estimate the strips from above by the unrestricted
reciprocal sums for the primes and the upper count for rough $e$,
then let the widths tend to zero. Thus in the limit the enlarged
top endpoint costs at most the factor $(1+\eta)^3$, which tends
to one. The same proof treats complements of the bands below and
the restriction to prime or composite $e$. This justifies (3)
for each region used.

### The two orientations

Use [inequality (12) in the pairing argument](ABSENT_DIVISORS.md#pairing-the-two-orientations).
Over both signs $S-E\le T_2+T_{-2}-D^+$, where $D^+$ counts
zero-hit splits with $e>X^{7/15}$. Even dropping $D^+$ gives

$$
 \limsup (S-E)/\mathcal N\le 2KJ<2.424,\qquad K=10/3.
$$

To retain the sharper divisor bound near the square root, write
$y=\log k/L-1/2$. In $0<y\le a\le0.01$ and $t\ge X/L^{20}$
we have $e>X^{7/15}$ for large $X$. Hence **only the splits
with a hit need to be counted in this band**. The unsieved mass
and the earlier [modular hyperbola upper bound](ABSENT_DIVISORS.md#5-summing-the-rectangles)
for hits with multiplicities have coefficients

$$
 \begin{aligned}
 B(a)&=\int_0^a P(1/2+y)\rho(1/2-y)\,dy,\\
 U(a)&=\int_0^a\frac{9yP(1/2+y)}{(1/8-3y/4)^3}\,dy .
 \end{aligned}
$$

Bound the complement directly by (3) and count a nonempty interval
inside the band by at most its number of divisors. This gives

$$
 \limsup (S-E)/\mathcal N
 \le 2\{K[J-B(a)]+U(a)\}<2.409,\qquad a=0.00196 .
 \tag{10}
$$

This is a replacement on a disjoint region. The upper bound for hits in this band already accounts for the
missing divisors there.

For the raw cost the other half of the same pairing argument gives
$S\le T_2+T_{-2}-D^+_3+3r_{44}$. Only the splits with prime $e$
are removed in this calculation. Keep the composite ones in (3),
set $B_3(a)=\int_0^a P(1/2+y)/(1/2-y)\,dy$ and use the whole
$U(a)$ for the remaining hits with prime $e$. By the
[earlier four-prime bound (14)](SWITCHED_SEMIPRIMES.md#7-a-numerical-upper-bound-even-at-the-square-root)
applied with the four-prime indicator in one orientation,
$\limsup r_{44}/\mathcal N\le 2\log(3/2)F_0$. This yields

$$
 \limsup S/\mathcal N
 \le 2\{K[J-B_3(a)]+U(a)\}+6\log(3/2)F_0
 <2.453,\qquad a=0.00141.
$$

## 7. Verification and scope

The [Lean module](BitstringSieve/HitSplits.lean) constructs the
first-failure partition from the odd-prefix tests and proves (6),
the comparison (7) after clearing denominators, the nonnegative
majorant, and the exact signed expansion for two prime ranges.
It instantiates the bound with the eligible neighboring divisor
sets, and checks the short factor, exponent margins and the last
arithmetic in (1) and (10). The external distribution theorems,
their application in (9), the analytic sieve main term, prime
sums and limiting arguments are mathematical proofs outside Lean.

The [certificate](checks/test_hit_splits.py) uses 6,000 cells for
$J_W$ and the earlier rational computations with 24,000 cells per
region for $J,F_0$ and 400 for each band. For $J_W$ the decreasing
$\log(4-5z)$ uses the left endpoint, the increasing
$1+\log(5z-1)$ the right endpoint, and the denominator $z(1-z)$
the left endpoint. The logarithm bounds use the positive series
for $2\operatorname{atanh}((x-1)/(x+1))$ with the geometric tail.
The certified bounds, rounded outwards, are

| Quantity | Upper bound |
| --- | ---: |
| $KJ_W$ | 0.626981 |
| $2KJ$ | 2.423884 |
| Signed expression in (10) | 2.408750 |
| Raw expression including $r_{44}$ | 2.452369 |

For a finite check, the script tests all 128 subsets of seven
primes at ten sieve levels, including equality cases in the prefix
condition. It independently enumerates the splits at $x=10^6$.
There are 6,564 splits per sign before testing the neighbor. The
two product majorants with test levels 125 and 2,197 total 1,691
and 1,715 for signs $-2$ and $2$ respectively. The signed expansion
reproduces both totals exactly. The corresponding counts of splits
with hits are 99 and 92, agreeing in sum with the difference of the
[earlier eligible and absent columns](checks/wide_divisors.csv).
These finite tests make no assumption on the size of the discrepancy.

At $x=10^7$ the split $t=31\cdot241\cdot1171=8748541$ has
$m=37\cdot41\cdot73\cdot79=8748539$. The three witnesses are
$1517,2701,2923$. The split contributes one to $Q_W$.

From `checks` run

```sh
python3 -B test_hit_splits.py
python3 -B test_wide_divisors.py
python3 -B test_absent_divisors.py
python3 -B test_switched_semiprimes.py
```

The improvement in (1) uses $Q_W\le T_W$. An independent gain
specific to the hit condition would require a sharper estimate
for the portion of the eligible population that actually has a
hit. The scale of the [proved lower bound for removable misses](WIDE_DIVISORS.md#1-results-and-sizes)
in $W$ is still below $\mathcal N$.
