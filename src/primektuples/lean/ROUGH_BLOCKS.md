# Both members have between three and a fixed number of prime factors

For every fixed positive even gap $h$, the prime-pair count
can be recovered up to any prescribed multiple of $X/\log^2 X$
from a signed count with **both factor counts bounded above and
below**. Each member still exceeds $X^{0.034}$ after removing
its two largest primes. The weights on a pair of qualifying
three-prime members multiply to four.

This combines the lower restriction of the
[integer comparison](INTEGER_MARKS.md#7-prescribing-additional-divisors-of-fixed-power-size)
with an upper restriction of the kind previously available
for the [smooth comparison](COMPOSITE_TUPLES.md). The point
is to handle the **sharp** integer weights. No absolute
tail estimate for those weights on all starts is assumed.

There is also a mixed result for the [signed test at fixed
shifts](SHIFTED_OBSTRUCTION.md) against a true neighboring
prime. It uses a distribution theorem for multiplicative
functions in place of a theorem for primes alone.

Neither result evaluates the remaining signed correlation.
A [variant with a wider cutoff](POSITIVE_PAIRS.md) gives
lower bounds on the number of contributing starts of each
sign and a restriction on where the negative terms can occur.

## 1. Two applications

Put $L=\log X$, $Y_0=\exp(\sqrt L)$, $W=X^{0.534}$,
$P(m)=\mathbf1_{m\ {\rm prime}}$. For squarefree $m$ set
$$
 \begin{aligned}
 D(m)&=\sum_{a\mid m,\ aW<m}\mu(a),\\
 E_t(m)&=\tfrac12\sum_{\substack{rxy=m,\ r\le X^t\\ x,y\le W}}
                       (\mu*\mu)(r),\\
 I_t(m)&=P(m)-D(m)+E_t(m).
 \end{aligned}                                                    \tag{1}
$$
The convolution here is Dirichlet convolution, with ordered
free factors $x,y$. For both values of $t$ below, $I_t(m)$
is zero unless $m$ is composite and
$$
     P_1(m)\le W,\qquad m/(P_1(m)P_2(m))>X^t,                    \tag{2}
$$
where $P_1,P_2$ are the two largest primes. On (2) use just
$E_t-D$. This follows from the
[complementary cutoff calculation](TWO_COMPOSITE_DIVISORS.md#82-direct-proof-of-support)
since $3X<W^2$ and $X^{2t}W<X$. The weight is even, and on
three primes satisfying (2) it is two.

Let $N=n(n+h)$, $X<n\le2X$, and let $\sum_s$ restrict to
squarefree $N$ with no prime divisor through $X^{1/s}$.
Write
$$
 \mathcal L_b(s)=
   \exp\{-b s(\log s+\log\log s)+O_b(s)\}.
$$
All bounds below are for sufficiently large $s$ with
$s\le\sqrt L$, and are uniform there. Constants may depend
on the fixed gap and the weights.

**Prime pairs.** With $b=0.033$ and any fixed $A>0$,
$$
 \boxed{\quad
 \Pi_h(X)=\sum_s I_{0.034}(n)I_{0.034}(n+h)
       +O_{h,A}(X/L^A)+O_h\big((X/L^2)\mathcal L_b(s)\big).
 \quad}                                                          \tag{3}
$$
Here $\Pi_h(X)=\sum_{X<n\le2X}P(n)P(n+h)$.
In particular for **fixed** $s$ each contributing member
has at least three and at most $\lfloor s\rfloor$ prime factors
for large $X$. Indeed $X^{(\lfloor s\rfloor+1)/s}>3X$
eventually. The coefficients have both signs. For example
the five-prime case with exponents in $(0.19,0.21)$ has
weight $-6$ by the [small divisor count](TWO_COMPOSITE_DIVISORS.md#83-weights-on-products-of-a-few-primes).

**A neighboring prime.** In either order let $v,w$ be
$n,n+h$. Take $F(v)$ to be exactly the order-three weight
in [the signed test](SHIFTED_OBSTRUCTION.md#1-statement),
including its varying weight on primes. Thus $F$ is supported
on squarefree integers all of whose primes exceed $X^{1/4}$.
With $b=0.004$,
$$
 \boxed{\quad
 \sum_{X<n\le2X} F(v)P(w)=\sum_s F(v)I_{0.005}(w)
       +O_{h,A}(X/L^A)+O_h\big((X/L^2)\mathcal L_b(s)\big).
 \quad}                                                          \tag{4}
$$
Only the $w$ position is forced to have at least three factors
here. The smaller constants leave room for the free modulus
estimate in Section 4. In particular (4) makes no assertion
that either side is $o(X/L^2)$.

## 2. Passing from individual divisor tests to a roughness condition

Here is the common argument. Write $\sum_*$ for restriction
to squarefree $N$ with no prime through $Y_0$. Let $B(n)$ be
a real weight on this sample satisfying $|B(n)|\le C^{\omega(N)}$
for fixed $C\ge1$. Suppose $0<b<2/5$ and
$$
   \sum_{d\le X^b}
   \left|\sum_{\substack{*\\ d\mid N}}B(n)
            -\mathbf1_{d=1}M(X)\right|\ll_A X/L^A                 \tag{5}
$$
for every fixed $A$. Then
$$
    \sum_s B(n)=M(X)+O_A(X/L^A)
                  +O\big((X/L^2)\mathcal L_b(s)\big).             \tag{6}
$$
The same argument takes only the divisors of $w$ in (5)
if the other member is already free of primes through
$X^{1/s}$ on the support. All prime products used below
are then taken on $w$ alone.

A single sharp truncation at $X^b$ can err on integers
containing a large product of very small primes. On those
integers a bound by $C^{\omega(N)}$ alone can cost powers
of $L$. We allocate separate product cutoffs so that the
**last occupied band** gives a lower bound for *all* prime
factors at the same time as it supplies the large product.

### 2.1. The bands

Put $H=\log s$, taking $H>16$, and define
$$
 \begin{array}{ll}
 s_0=s,& b_0=b(1-8/H),\\
 s_j=Hs\,4^{j-1},& b_j=4b/(H2^{j-1})\qquad(j\ge1).
 \end{array}
$$
Thus $\sum_{j\ge0}b_j=b$ and $b_j s_j=4bs\,2^{j-1}$
for $j\ge1$. Set $Y_j'=X^{1/s_j}$. Band $j$ is
$(Y_{j+1}',Y_j']$ intersected with $(Y_0,\infty)$,
where $Y_0$ without a prime denotes the original subpower
cutoff. Use only bands with $Y_j'>Y_0$.

Let $S_j$ be the product of primes in that band dividing $N$.
Test with
$$
        U=\prod_j\sum_{d\mid S_j,\ d\le X^{b_j}}\mu(d).
$$
Every term in its expansion has a unique band allocation,
has coefficient of modulus one and index at most $X^b$.
The coefficient at one is one. Hence (5) gives
$\sum_* B(n) U=M(X)+O_A(X/L^A)$.

If there is no hit, $U=1$. If there are hits and $U\ne0$,
take the largest $j$ with $S_j>1$. Necessarily
$S_j>X^{b_j}$, since otherwise the complete divisor sum in
that band vanishes. Consequently

* no prime through $Y_{j+1}'$ divides $N$,
* some $d\mid S_j$ satisfies
  $X^{b_j}<d\le X^{b_j+1/s_j}\le X^{2/5}$.

The second claim follows by multiplying successive primes
until crossing the threshold. In the first claim the initial
restriction through $Y_0$ covers any part of the last band
below that cutoff. These implications hold also for the
one-member version of (5). The missed weight is bounded
by $(2C)^{\omega(N)}$ since $|U|\le 2^{\omega(N)}$.

### 2.2. Cost of the last occupied band

For squarefree $d$ as above use
[the prescribed-product upper bound, equation (8)](COMPOSITE_TUPLES.md#52-an-estimate-with-one-prescribed-product)
with pattern $\{0,h\}$, constant $2C$, and frequency
parameter $T=s_{j+1}$. On these rough starts every factor
$\min(1,T\log p/L)$ in that estimate is one. Thus the
cost for this $d$ is at most
$$
       \frac X{L^2}(2+s_{j+1})^{O_C(1)}
                                \frac{C_1^{\omega(d)}}d .          \tag{7}
$$
This is where it matters that the smaller bands are empty.

Take $\lambda=\log s+\log\log s$. The sum of the last
fraction in (7) over the possible crossing divisors is at most
$$
   e^{-b_j s_j\lambda}
    \prod_{p\ \mathrm{in\ band}\ j}
          \left(1+\frac{C_1}{p}e^{\lambda\log p/\log Y_j'}\right)
          \le \exp(-b_j s_j\lambda+O_C(s)).                       \tag{8}
$$
Indeed the unweighted prime harmonic sum in the band is
$O(1+\log H)$ since $s_{j+1}/s_j$ is either $H$ or four.
For the increment subtract one from the exponential. On
the lower half in log scale, convexity and the log-weighted
prime harmonic sum give $O(e^{\lambda/2})$. On the upper
half use log intervals of width $\log Y_j'/\lambda$ and
sum the geometric series from the top. This costs
$O(e^\lambda/\lambda)$ by the same prime bound, since
$\log Y_j'\ge\sqrt L\gg\lambda$. Both costs are $O(s)$.

The log of the polynomial in (7) is $O_C(\log s+j)$.
For $j=0$ the budget loss $8bs\lambda/H$ is $O_b(s)$.
For $j\ge1$ the exponent $-4bs\,2^{j-1}\lambda$
absorbs the polynomial and gives a summable tail with
room to spare. This proves (6). In particular there is no
factor depending on the number of bands left in the error.

## 3. Application to the prime pair

Use $B(n)=I_{0.034}(n)I_{0.034}(n+h)$. On a squarefree
member the absolute value of (1) is at most
$1+2^{\omega(m)}+4^{\omega(m)}/2$. In the last term each
prime goes to one of two free factors or to one of the
two Möbius arguments. This gives the required bound
$C^{\omega(N)}$.

For $d\mid N$ on the starred sample, the divisor splits
uniquely as $d_1d_2$ with $d_1\mid n$ and $d_2\mid n+h$.
Both are $Y_0$-rough. Apply the
[marked integer estimate, equation (5)](INTEGER_MARKS.md#7-prescribing-additional-divisors-of-fixed-power-size)
with both small parts equal to one, and take the triangle
inequality over these splits. It gives (5) with
$M(X)=\Pi_h(X)$ and $b=0.033$ since each $d_i\le d$.
This proves (3). The absolute values in (5) are around
the sums on starts, never around their individual summands.

## 4. Application to the neighboring prime

Here $w=v-a$ where $a=\pm h$ is fixed, $t=0.005$ and
$b=0.004$. We prove the stronger starting estimate
$$
 \sum_{d\le X^b}
       \left|\sum_{\substack{*\\ d\mid w}}
                     F(v)(I_t(w)-P(w))\right|\ll_A X/L^A .        \tag{9}
$$
This gives the one-member version of (5) because a prime
$w$ only contributes for $d=1$ and the star is then
automatic on the support of $F$. For large $s$ that support
already enforces roughness of $v$ through $X^{1/s}$.
Section 2 gives (4).

### 4.1. A free sum of moduli

We use [Fouvry and Tenenbaum, Definition 1.1 and Theorem 1.5](https://arxiv.org/pdf/2004.04766#page=5)
with periodicity modulus one. For any fixed $\rho<1/105$,
$R\le X^\rho$, $Q\le X^{0.54}$, and any single subinterval
$\mathcal J$ of the $v$ range, we claim
$$
 \sum_{\substack{R'\le R\\(R',a)=1}}
 \left|\sum_{\substack{q\le Q\\(q,a)=1}}
      \sum_{\substack{v\in\mathcal J\\v\equiv a\bmod R'q}}F(v)
                                                \right|\ll_A X/L^A .       \tag{10}
$$
The estimate is uniform in the endpoints. **The absolute value
is outside the $q$-sum.** The product $RQ$ is below $X$
by a fixed power. Here are details verifying the application.

First apply the theorem with its usual reduced-residue mean
subtracted, taking differences of prefixes at endpoints
$\asymp X$. It allows multiplicative functions bounded by a
fixed divisor function and constant on primes in each of
a sequence of intervals meeting its spacing requirement.
We only need a bounded number of intervals with consecutive
boundaries separated by a fixed power of $X$ in ratio.
For each function below set all prime-power values of
exponent at least two to zero.

* On the prime component, give primes above $X^{3/4}$
  value one, and all other primes zero. In the $v$ interval
  the resulting function counts primes exactly. Insert
  $w_3(\log v/L)/3$ by partial summation, since its total
  variation is bounded.
* For $5/8\le u\le3/4$, give primes in $(X^{1/4},X^{3/8}]$
  value $z$ and those in $(X^{1/2},X^u]$ value $z'$, and
  all others zero. Take coefficients of $z^3(z')^0$ and
  $zz'$. This uses only a fixed linear combination of
  permissible multiplicative functions. Indeed the degree
  on the interval is at most four, so interpolate on
  $\{0,1,2,3,4\}^2$. The bound by $\tau_4$ suffices.
  Apply interpolation after differencing the endpoints.
  The first coefficient counts the triples. The second
  counts the semiprimes with large prime at most $X^u$.
  That prime necessarily exceeds $X^{5/8}$ because $v>X$.
  Integrate the second coefficient against $-du/(u-3/8)$
  from $5/8$ to $3/4$. The result is exactly the negative
  semiprime row, including its zero extension. Using
  $X^{1/2}$ as the lower interval boundary keeps the
  spacing uniform even as $u$ approaches $5/8$.

This proves (10) with the reduced-residue means subtracted.
To restore those means use $\sum_{v\in\mathcal J}F(v)
\ll_A X/L^A$ from the
[fixed-shift estimate](SHIFTED_OBSTRUCTION.md#1-statement)
with all divisors one. A prime of $R'q$ dividing a contributing
$v$ exceeds $X^{1/4}$. Excluding all such multiples costs
$O(X^{3/4}L)$ per modulus before division by $\varphi(R'q)$.
The double sum of reciprocal totients costs at most a fixed
power of $L$. This proves (10).

### 4.2. The short divisor and the two free factors

We may sum (9) with arbitrary coefficients of modulus at most
one on the squarefree $Y_0$-rough $d\le X^b$. On the support
of $F$, both members are coprime to $h$ for large $X$.
In particular the squarefreeness test on $w$ can be dropped
after enforcing its roughness at negligible cost. A square
with prime base above $Y_0$ occurs on $O(X/Y_0+\sqrt X)$
starts and the total multiplicity at a start is divisor
bounded. Use Cauchy and divisor moments. All expansions of
roughness below use
[short inclusion-exclusion](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve)
through products of at most $\lfloor L^{1/4}\rfloor$ primes.
They cost $X^{o(1)}$ in length. Excess hits through $Y_0$
cost $O_A(X/L^A)$ even with divisor powers.

For $D(w)$, impose roughness on $w$ by those markers. The
least common multiple of the marker, $d$, and the selected
divisor in (1) is at most
$3X^{1-0.534+0.004+o(1)}$. Apply the
[fixed-shift estimate](SHIFTED_OBSTRUCTION.md#1-statement)
with no divisor on $v$. The cutoff on the selected divisor
is a single moving endpoint on $v$. To handle different
endpoints, partition the range of $w$ at mesh $X/L^J$ and
freeze the cutoff on each piece. A change requires a divisor
near $X/W$ in a strip of relative width $O(L^{-J})$ for that
piece. Counting multiples on the pieces gives at most
$$
            O(X/L^J+X/W+W+L^J)
$$
starts with a change. Apply Cauchy with divisor moments
and take $J$ sufficiently large. On each frozen piece the
multiplicities at a given modulus are divisor bounded.
This proves the part of (9) with $D$.

For $E_t(w)$ impose $d\mid rxy$ by splitting $d=d_r d_x d_y$
with each part dividing the corresponding factor. There
is exactly one split on the squarefree sample. Keep $r$
rough and expand the roughness tests on $x,y$ separately
with markers $c,e$ supported on primes not dividing $h$.
The assignments are exact before squarefreeness is relaxed,
and the preceding error bounds cover this relaxation.
Since $d$ is rough, write
$$
    d_r\mid r,\qquad x=c d_x q,\qquad y=e d_y m,\qquad
    R'=rce d_x d_y .
$$
For fixed outer data the count asks precisely for
$$
       v\equiv a\bmod R'q,\qquad
       \frac{w}{r c d_x W}\le q\le\frac W{c d_x},\qquad (q,a)=1.   \tag{11}
$$
Indeed $w=R'q m$ and $y=w/(r c d_x q)$. In particular no
coprimality between $q$ and $R'$ should be imposed. Here
$$
       R'\le X^{0.005+0.004+o(1)},\qquad Q\le W .
$$
We can take $\rho=0.0093$ in (10). The number of choices
and their total absolute coefficient at each $R'$ are
bounded by a fixed power of $\tau(R')$. In particular
$d_r$ is a divisor of $r$.

For completeness freeze $w$ on the same kind of mesh as
above and round each resulting prefix length to a common
geometric grid of ratio $1+L^{-J}$. All endpoints in (11)
are at least $X^{0.45}$ for large $X$. For each outer choice
the changed $q$'s lie in strips with total harmonic mass
$O(L^{-J}+X^{-0.45})$ on each piece. For a piece of length
$\ll X/L^J$ there are $O(X/(L^J R'q)+1)$ possible $v$ per
$q$, with the one absorbed since $R'q<X^{0.56}$. Summing
over pieces, outer data and strips costs
$O(X L^{O(1)}(L^{-J}+X^{-0.45}))$, with log exponent
independent of $J$. This bound covers endpoint equalities too.

For each of the polynomially many log-grid choices and
pieces apply (10) to the resulting prefix. A divisor power
on $R'$ is harmless by truncating at $L^K$ and using the
trivial prefix bound $O(XL/R')$ with one higher harmonic
divisor moment on the discarded terms. Choose $K$ after
$J$ and the saving in (10) last. This completes (9).

## 5. What the remaining estimate must say

Let $C_h(X,s)$ be the sum in (3) and $\mathfrak S_h$ the
singular series for $\{0,h\}$. By (3), the Hardy–Littlewood
asymptotic for this pair is equivalent to
$$
 \lim_{s\to\infty}\limsup_{X\to\infty}
   \left|\frac{L^2 C_h(X,s)}{\mathfrak S_h X}-1\right|=0 .        \tag{12}
$$
The dyadic-to-prefix argument is the same as for the
[full pattern](COMPOSITE_TUPLES.md#1-statement). There is
no assertion that an inner limit exists for fixed $s$.
In both (3) and (4) one can also take
$s=C'\log L/\log\log L$ to make the second error
$O(X/L^{2+bC'-o(1)})$.

The small-prime error is now controlled at the prime-pair
scale. The joint counts for the remaining large prime factors
are still unknown, including pairs of triples with factors
near $X^{1/3}$. Even a proof of (12) would settle only the
chosen pair case of the paper's conjecture.

[Lean](BitstringSieve/RoughBlocks.lean) checks the finite
block argument, the crossing witness, the size and transfer
bounds and several exponent margins. The analytic input and
these asymptotics are outside Lean. The [finite tests](checks/test_rough_blocks.py)
include both orientations of (11), coefficient extraction
and the actual integer weights at gaps two and six.
