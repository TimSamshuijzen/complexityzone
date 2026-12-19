# How much of each inverse can we keep?

Write $L=\log X$, $c=e^{-\gamma}$, $S=2C_2$ and $T_X=SX/L^2$.
Use integer $X$ and starts $0\le a<X$. The following is for the twin
pattern, starting just after 3. By [(14)–(15) of the correlation
calculation](CORRELATION_FLOW.md#the-twin-constant-for-this-comparison),
$$
 \frac{\pi_2(X)}{T_X}=\beta-\mathcal E_2(X)+o(1),\qquad
 \beta=2c-c^2/2=0.96530059129017\ldots .                       \tag{1}
$$
The decimal $0.96530059$ is below $\beta$ by more than
$1.27\cdot10^{-9}$. Thus even a **liminf** upper bound of
$0.96530059$ would give a positive proportion of the predicted
twin count along a subsequence. Nonnegativity gives only
$\limsup\mathcal E_2\le\beta$.

Here are two partial results for the actual primes.

* Keep the actual inverse of each prime modulo **every preceding
  prime through the sixth root** and take the complete unit mean on
  the remaining primes. The limsup of this part of the signed
  excess is at most **0.7068**. A simpler estimate gives **0.9631**.
* In the difference between the true excess and this projection,
  **all terms with conductor at most $\sqrt X/L^{20}$ together
  contribute $o(1)$**. One can go through $\sqrt X$ for terms
  involving at most $0.35\log\log X$ primes. In particular every
  individual-prime term disappears in the aggregate. Separating
  the largest prime also gives cancellation in the restricted
  regions (10) extending to exponents arbitrarily close to $5/8$.

These bounds leave a signed sum. No upper bound of $0.96530059$
for the **full** excess is proved here.

## 1. Conditioning on part of the preceding primorial

For $3<p\le\sqrt X$ prime, put $P=\prod_{q<p}q$, $Y=X^{1/v}$,
$W=\prod_{q<p,\ q\le Y}q$, and
$$
 V(p)=\prod_{2<q<p}\frac{q-2}{q-1},\qquad
 A_p=\prod_{2<q<p,\ q\le Y}\frac{q-2}{q-1}.
$$
Letters $q$ in prime products denote primes. Take $v\ge 5$ fixed,
$X$ large enough that $Y\ge3$. In sums over anchors use
$$
 h\in\{0,2\},\quad h\le pr<X+h,\quad (r,P)=1,\quad
 n=pr,\quad m=pr+2-2h .
$$
Thus $p$ is the **least** prime of $n$. As $p$ moves to the next
prime the old modulus acquires the factor $p$.

The full test is whether $r+(2-2h)p^{-1}$ is a unit modulo $P$.
Among unit multipliers agreeing with $p^{-1}$ modulo $W$, the
proportion passing is precisely
$$
 J_{p,h,r}=\mathbf1_{(m,W)=1}\frac{V(p)}{A_p}.
$$
Indeed, the Chinese remainder theorem leaves independent unit choices
at each remaining odd $q$, with exactly one bad choice out of $q-1$.
This count makes no equidistribution assumption about the actual $p$.
Write
$$
 \mathcal E_2=E_v+R_v,\quad
 E_v=\frac1{T_X}\sum_{p,h,r}(J_{p,h,r}-V(p)),\quad
 R_v=\frac1{T_X}\sum_{p,h,r}
                 (\mathbf1_{(m,P)=1}-J_{p,h,r}).                \tag{2}
$$
Every term with $p\le Y$ is exact in $E_v$.

## 2. Upper estimate for the projection

Let $\omega$ be Buchstab's function and $F,f$ the upper and lower
linear sieve functions, with $sF(s)=2e^\gamma$ up to 3 and
$sf(s)=0$ up to 2. Put $u=L/\log p$. Then
$$
 \boxed{\quad\limsup_{X\to\infty} E_v(X)\le B(v;\theta)
 =\int_2^\infty 2cu\,\omega(u-1)
           \left[F\big(\theta(u)\max(u,v)\big)-1\right]\,du .\quad}    \tag{3}
$$
The two choices of $\theta$ used here are

1. $1/2$ on $2\le u<3$ and $3/5$ thereafter,
2. $3/5$ everywhere.

The first version uses only one prime slot in the distribution
estimate beyond $1/2$. Section 4 proves the extension to two slots.

| $v$ | $\theta$ | Certified upper bound for $B$ |
|---:|:---|---:|
| 6 | first choice | 0.9630127 |
| 5.7 | second choice | 0.9486237 |
| 6 | second choice | 0.7067585 |
| 8 | second choice | 0.0675139 |

### Proof of (3)

On a fixed band $2\le a<b\le U$, take
$X^{1/b}<p\le X^{1/a}$. For a given orientation let $N$ count
its anchors. We may unify the two $n$ intervals to $1\le n<X$,
drop $r=1$ and discard $n<X/L^{20}$. The total cost in (2) is
$o(1)$, by the unique least factor and $O(\sqrt X)$ endpoint
errors. In particular the remaining $r$ satisfies $r\ge p$.

Put $z=\min(Y,X^{1/b})$ and $V_z=\prod_{2<q\le z}(q-2)/(q-1)$.
A pass on $W$ requires avoiding one fixed reduced class
$n\equiv 2h-2\bmod q$ for every odd $q\le z$. All $n$ are units
at these primes. Sections 3–4 give the following upper bound on
the number passing these tests, with $\theta$ constant on the band,
$$
 N V_z\big[F(\theta\max(b,v))+o(1)\big]+o(T_X).                \tag{4}
$$
Here and below bounds at a limiting level mean that one first uses
any sufficiently close smaller fixed exponent, then takes a limit.
Split bands at 3 and $v$. Uniformly on the band $V_z/A_p$ is at
most $\max(b,v)/\max(a,v)+o(1)$ by Mertens' theorem, and the ratio
of largest to smallest $V(p)$ is at most $b/a+o(1)$. Thus using the
maximum of $V(p)/A_p$ in (4) costs a factor tending to one as
the mesh tends to zero, relative to the mass $\sum V(p)$.

On compact intervals the normalized mass $\sum V(p)/T_X$ over
both orientations has limiting density $2cu\,\omega(u-1)$.
This is the singleton cofactor calculation in
[Section 6 of the correlation note](CORRELATION_FLOW.md#evaluation-of-the-comparison),
including absence of an atom at 2. Subtract the actual mass
$\sum V(p)/T_X$ in each band and take the mesh to zero. For
$U>v$ the tail $u>U$ uses the full inverse. The absolute bound
(9) of that note, with the unit means as justified there, makes
its limsup $O_j(U^{-j})$ for each fixed $j$. Let $U$ increase.
This proves (3).

## 3. Why the upper sieve reaches level $3/5$ for $p\le X^{1/3}$

We detail the weights because an estimate for primes in progressions
alone would not justify (4). The local density is $1/(q-1)$ for odd
$q$, with dimension one. Use the ordinary
[Rosser upper linear sieve](https://arxiv.org/pdf/2109.02851#page=1)
with [upper support as in Definition 5.1 of Pascadi](https://arxiv.org/pdf/2505.00653#page=23).
The following separation keeps the small prime factors of a sieve
divisor out of the three-factor argument.

Fix a small $\delta>0$ with $\delta<10^{-5}$ and $3\delta<1/U$.
Use level $D=X^{3/5-100\delta}$, and write $w=X^\eta$ with
$0<\eta\ll\delta$. We can and do take $w<z$. On $w<q\le z$ use
the standard upper weights
$$
 \lambda_d=\mu(d)\mathbf1_{\{q_1\cdots q_{j-1}q_j^3<D
             \text{ for odd }j\le k\}},\qquad
 d=q_1\cdots q_k,\quad q_1>\cdots>q_k.
$$
On $2<q\le w$ use separate upper linear sieve weights at level
$X^{\delta/100}$. Multiply the two nonnegative divisor sums.
The main term is bounded above by
$$
 N V_z \left(F(\log D/\log z)+o(1)\right)
        \left(F(\delta/(100\eta))+o(1)\right).
$$
For instance, in the independent local model the large-prime
upper weight times the **exact** small-prime pass is bounded
pointwise by the full Rosser upper weight of level $D$. They
agree on a small-prime pass. On a failure the full upper weight
is nonnegative. Replacing the exact small-prime pass by its
separate upper sieve costs at most the second factor by independence.
This also follows from the one-sided dimension condition for the
restricted sieve. Send $\eta$ to zero after $X\to\infty$, then
$\delta$ to zero.

It remains to justify the signed distribution error. Its basic
summand for the product modulus $d e$ is
$$
 \Delta_{de}(n)=\mathbf1_{n\equiv 2h-2\bmod de}
             -\frac{\mathbf1_{(n,de)=1}}{\varphi(de)},
                                                                  \tag{5}
$$
where $e$ comes from the small-prime sieve. We use
[Pascadi's Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
and [Proposition 5.2](https://arxiv.org/pdf/2505.00653#page=24).
Here is the reduction, also used in Section 4.

* First suppose $n=pr$ with $p\le X^{1/3}$. Separate the variables
  into intervals of ratio $1+L^{-B}$, with $B$ a sufficiently large
  fixed number. Use inner or outer rectangles at the product endpoints
  and at $p\le P^-(r)$, where $P^-$ denotes least prime factor.
  For the latter test partition the possible least factor of $r$
  in the same mesh, retaining its restriction in the coefficient
  of $r$. Boundary strips cost $O(XL^{1-B}+X^{1-1/U})$ before
  sieving. For the ordering strip, at fixed $r$ there are
  $O(XL^{-B}/r+1)$ possible integers $p$. One can keep $P^-(r)$
  strictly above $X^{1/b}$ even on outer rectangles. Thus $n$
  remains a unit at the sieving primes. These extra anchors cost
  $o(T_X)$ both in actual counts and in the main terms. Apply the
  sieve **after** enlarging the boxes.
* In dyadic ranges let the prime slot have size $N_1$ and the
  other slot $M$, $x=N_1M=X L^{O(1)}$. The prime slot is
  1-bounded, supported above $x^{1/(\log\log x)^3}$, and satisfies
  the Siegel–Walfisz condition of Definition 4.3 by the ordinary
  theorem on intervals. For the additional coprimality with $d'$
  one removes at most the number of prime divisors of $d'$.
  The other slot is an arbitrary 1-bounded sequence.
* There are at most $1/\eta$ large prime factors of $d$. Put
  each into a dyadic range. In each nonempty box choose an
  admissible tuple. Proposition 5.2 applies since
  $d\in\mathcal D^+(x^{3/5-50\delta})$ and
  $x^{2\delta}\le N_1\le x^{1/3+\delta}$. It partitions the
  tuple into three groups of products $d_1,d_2,d_3$ satisfying
  $d_1\le N_1x^{-\delta}$,
  $N_1^2d_2d_3^2\le x^{1-\delta}$ and
  $N_1^2d_2^5d_3^2\le x^{2-\delta}$. Use this partition of the
  **slots** throughout the box and attach $e$ to the third group.
  The bounded dyadic factors and $e^2\le X^{\delta/50}$ leave
  (4.15) of Proposition 4.4 with, for example,
  $\epsilon=\delta/100$. Subdivide the three products dyadically.
  Empty groups give a coefficient at 1.
* Separate the ordering and upper-support inequalities exactly.
  For a product of boundedly many integer powers being below
  $D$, replace the cutoff by the half-integer between the allowed
  and forbidden integers and take logarithms. Round all logs on
  a mesh $X^{-10}$, fine enough since all products here are at
  most $X^4$. On a cyclic interval of polynomial size large
  enough to avoid wraparound, Fourier inversion of the interval
  indicator separates the slots at a cost $O(L)$ in the sum of
  absolute coefficients by the geometric series. The same
  argument works for comparisons. After separation each group
  has bounded multiplicity depending on $\eta$ by unique
  factorization, even if a prime repeats in the expanded sum.
  The factor $e$ is recoverable from the primes at most $w$.
  Divide by the multiplicity bound to apply Proposition 4.4.
  All moduli are odd and the residue in (5) is fixed.

The number of boxes and the Fourier cost are powers of $L$ for
fixed parameters. Proposition 4.4 saves any prescribed power of
$L$. In particular the signed error is $o(T_X)$.

For the first version of (3), when $p>X^{1/3}$ the factor $r$
is prime because $r\ge p$ and $pr<X$. Apply the
[bilinear distribution argument (8)](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
to these two prime intervals at level $X^{1/2-\epsilon}$.
The same inner and outer rectangles implement $p\le r$ and the
product endpoints. Both slots have power size, and the usual
linear sieve now suffices. This completes the first version.

## 4. Reaching the same level with two large prime factors

For $p>X^{1/3}$, keep the same upper weights as in Section 3.
We give details of the extension needed here since neither of the
two original prime slots need fit Proposition 5.2. The method is
the [Heath-Brown decomposition and two-variable argument in
Maynard, Sections 5 and 7](https://arxiv.org/pdf/2006.07088#page=7).
We apply the decomposition **separately** on the two slots.

Work in rectangles for $p,r$ as above. Write $x$ for the product
of their dyadic scales, $X/L^{O(1)}\ll x\ll X$. Within a rectangle
replace each prime indicator by $\Lambda(t)/\log t$, retaining
$P^-(t)>z_*=(10X)^{1/(\log\log(10X))^3}$. The prime powers
introduced have total cost $X^{1-1/6+o(1)}$ or less, using
$\sum_{t\ge X^{1/3},\ t\text{ proper prime power}}1/t
\ll X^{-1/6+o(1)}$ and the divisor bound for (5).

Here are useful details about errors in cutting the variables.
For any fixed number of slots the number of representations of
$n$ is at most $\tau(n)^{O(1)}$. For each $n$ the sum of absolute
weighted errors (5) over moduli is at most
$L^{O(1)}+\tau(n+2-2h)^{O(1)}$, since the actual
terms require $de\mid n+2-2h$. All coefficients have bounded
multiplicity. Thus Cauchy–Schwarz and the elementary divisor
moments $\sum_{n\le 2X}\tau(n)^j\ll_j XL^{O_j(1)}$ allow us to
ignore a set of $O(X/L^B)$ integers for sufficiently large fixed
$B$. In particular small relative changes $O(L^{-B})$ in the
original slot endpoints are harmless. Count the boundary by first
choosing the slot in its short interval, then its partner. Both
have power size. There are only powers of $L$ many original
rectangles. The same moment bounds justify freezing smooth log
weights with absolute errors $O(L^{-B})$. Precision here can be
chosen after fixing the original rectangles.

Use the Heath-Brown identity of order 3 on each $\Lambda$.
For a slot $t\le 2T$ its summands, up to fixed constants, are
products over $t=m_1\cdots m_j n_1\cdots n_j$, $1\le j\le3$,
with $m_i\le (2T)^{1/3}$, factors $\mu(m_i)$ and one $\log n_i$.
The roughness restriction passes to every factor. Subdivide all
variables further into intervals of ratio $1+L^{-B}$ and use the
preceding boundary estimates on the **original** products of
slots, including the inherited lower and upper endpoints.
For intervals at this accuracy one may also replace each log by
a constant, with the errors just described. This avoids imposing
an oscillating coefficient on a Siegel–Walfisz sequence. There
are at most twelve variables and only polylogarithmically many
boxes. Within each, the product of their scales is comparable to
$x$.

### A variable of intermediate size

If some variable has dyadic scale in $[x^{2\delta},x^{1/3+\delta}]$,
use that variable as $N_1$ in Section 3. It satisfies the support
condition in Proposition 4.4. The other variables grouped together
have a divisor-bounded coefficient. Truncate its absolute value
at $L^C$, using $C$ sufficiently large. The discarded part requires
$\tau(n)^{O(1)}\ge L^C$ and is negligible by the same moment
argument, now with $C$ chosen after subdivision. Divide by $L^C$
for the 1-bounded estimate. This costs only another logarithmic
power.

For completeness the Siegel–Walfisz condition here holds for
both $1$ and $\mu$ restricted to $P^->z_*$.

* For moduli $q$ exceeding a sufficiently large power of $L$ use
  the elementary interval bound and $1/\varphi(q)\ll q^{-1/2}$.
  The extra condition $(t,d')=1$ can be dropped with error
  $O(N_1\tau(d')/z_*)$, by counting multiples of primes above
  $z_*$.
* For smaller $q$ it suffices to bound the nonprincipal character
  sums. For the restricted constant sequence expand by
  inclusion-exclusion over primes through $z_*$. For restricted
  $\mu$ use the exact Dirichlet convolution
  $\mu * \mathbf1_{\{P^+\le z_*\}}$, where $P^+$ is largest
  prime factor and the indicator includes 1. In either case
  the smooth divisor $b>N_1^{1/2}$ has negligible total reciprocal
  mass. Rankin's bound with exponent $1/\log z_*$ gives
  $L^{O(1)}\exp(-\log N_1/(2\log z_*))$, smaller than every
  negative power of $L$. For $b\le N_1^{1/2}$ use periodicity
  for $1$ or ordinary Siegel–Walfisz for $\mu$ on the other
  factor and sum with $\sum 1/b\ll L$.
  This verifies [Definition 4.3](https://arxiv.org/pdf/2505.00653#page=20),
  also for subintervals by subtraction.

Thus Proposition 4.4, with the same modulus decomposition, gives
the required saving.

### Only small and large variables

Every $m_i$ lies below the top of the intermediate range, so all
of them are now small. Each original slot exceeds $X^{1/3}$
and cannot be made from six factors below $x^{2\delta}$.
Three factors above $x^{1/3+\delta}$ are impossible. Hence there
are exactly two large ordinary variables, one per original slot.
The product of the other variables is $\ll x^{20\delta}$.

Here is a direct completion bound, allowing arbitrary subintervals.
In the two large variables replace each roughness test by
inclusion-exclusion through $K=\lceil(\log\log X)^2\rceil$
distinct primes. The error is supported on integers $n$ with at
least $K$ distinct factors through $z_*$. Their count is at most
$$
 2X\frac{(\sum_{q\le z_*}1/q)^K}{K!}\ll_A X/L^A .
$$
The truncated weights are bounded by divisor functions, so the
moment argument applies. The two inclusion-exclusion divisors
are each at most $z_*^K=X^{o(1)}$. Fix them and all the small
variables, of total cost $X^{20\delta+o(1)}$. For $Q=de$,
a common factor of the fixed product with $Q$ kills both terms
in (5). Otherwise we need the discrepancy for $ij\equiv t\bmod Q$
on a rectangle, with $t$ a unit, relative to the product of the
two unit counts divided by $\varphi(Q)$.

This discrepancy is $O_\epsilon(Q^{1/2+\epsilon})$ by
[completion and the Weil bound](https://arxiv.org/pdf/2006.07088#page=12).
Indeed complete periods in either interval contribute zero.
For the remaining intervals use the two finite Fourier expansions.
The terms with either frequency zero cancel against the unit
product. For nonzero frequencies $a,b$ the normalized Fourier
coefficients are $O(1/|a|)$ and $O(1/|b|)$ in least absolute
representatives. The Kloosterman bound is
$\tau(Q)\sqrt{Q(a,b,Q)}$ and the subtracted Ramanujan product
is bounded by $(a,Q)(b,Q)/\varphi(Q)$. Summing by common
divisors gives the claimed bound. The case $Q=1$ is exact.
Summing up to $X^{3/5}$ costs
$X^{9/10+20\delta+o(1)}$ with the usual arbitrarily small
power loss, which suffices. This proves (4) also in this range.

## 5. Checking the constants

[The integer calculation](checks/projection_bound.py) bounds (3)
from above. It uses $W_0(t)=t\omega(t)$, $A(s)=csF(s)$ and
$D_0(s)=csf(s)$. Their initial pieces are respectively 1 on
$[1,2]$, 2 up to 3, and 0 up to 2. Subsequently
$$
 W_0'(t)=W_0(t-1)/(t-1),\qquad
 A'(s)=D_0(s-1)/(s-1),\qquad D_0'(s)=A(s-1)/(s-1).
$$
See [the linear sieve equations (2.5)](https://arxiv.org/pdf/2109.02851#page=8).
All three numerators are nondecreasing. On each cell of width
$1/10^5$ take the delayed numerator at the right and denominator
at the left, rounding each increment up. For the integral use
$$
 2\frac{u}{u-1}W_0(u-1)\left(\frac{A(s)}s-c\right),
 \qquad s=\theta(u)\max(u,v).
$$
Use the left endpoint for $u/(u-1)$ and the lower grid point
for the denominator $s$, and upper endpoints for $W_0,A$.
The mesh includes the change of level at 3. The lower bound
$c>0.56145948356$ follows from the alternating harmonic-number
expansion through the $1/(120n^4)$ term at $n=1000$ and the
Taylor bounds for the exponential, checked with fractions.

For the tail use $F-1\le F-f=2\rho(s-1)/(cs)$ from the delay
equations, with $\rho$ Dickman's function. Since
$y\rho(y)=\int_{y-1}^y\rho(t)\,dt$ and $\rho$ decreases,
$\rho(y)\le1/\lfloor y\rfloor!$. Thus for $u\ge20$ the integral
is at most $(100/9)\sum_{j\ge11}1/j!\le (100/9)(12/11)/11!$.

## 6. Which interactions between earlier primes survive?

For each odd $q<p$ put
$$
 Z_q(m)=\frac{1-(q-1)\mathbf1_{q\mid m}}{q-2}.
$$
The true pass is $V(p)\prod_{2<q<p}(1+Z_q)$ and the projected
pass is the same expression with the product restricted to
$q\le Y$. Thus $R_v$ is exactly
$$
 \frac1{T_X}\sum_{p,h,r} V(p)
 \sum_{\substack{d\ {\rm odd,\ squarefree}\\Y<P^+(d)<p}}
             \prod_{q\mid d}Z_q(m).                            \tag{6}
$$
This is a finite sum. Its largest moduli can be much larger than
$X$. The relationship between $p$ and its *preceding* primorial
is essential here. We have $(n,d)=1$, and the restriction on $p$
for any fixed set of earlier primes is just $p>P^+(d)$.

Put $a_h=2h-2$. Orthogonality on units gives
$$
 \prod_{q\mid d} Z_q(n-a_h)
   =\frac{\mu(d)}{\prod_{q\mid d}(q-2)}
        \sum_{\chi\bmod d}^{*}\overline{\chi(a_h)}\chi(n).     \tag{7}
$$
The star means primitive. At a single prime the numerator in
$Z_q$ is the negative of the sum over nonprincipal characters.
At squarefree $d$ the condition of being nonprincipal at every
factor is exactly primitivity. If one first unifies the two
intervals in (2), only even characters remain, with coefficient
$2\overline{\chi(2)}$. No replacement of the actual inverse by a
random variable occurs in (6) or (7).

### Below the square root

For any fixed $v\ge5$ the part of (6) with $d\le\sqrt X/L^{20}$
is $o(1)$. Here is a proof working separately with the two
original intervals. We can omit $r=1$ even for the truncated
sum. For each such $n$, $|\prod Z_q|$ equals the product of
$1/(q-2)$ over $q\mid d$ not dividing $m$, so the sum of absolute
values to $\sqrt X$ is $\ll\tau(m)L^{O(1)}$. There are at most
$\sqrt X$ such $n$.

On dyadic boxes $d\asymp D$, $p\asymp M$, $r\asymp N$,
$MN\ll X$ and $M,N\gg Y$. The two remaining coupled conditions
are
$$
 P^+(d)<p,\qquad
 p\le\min\left(P^-(r),\left\lfloor\frac{X+h-1}{r}\right\rfloor\right).
$$
The inequalities $p>Y$ and $r\ge Y$ can be imposed separately.
Fourier expansion of each comparison on a cyclic group of order
$>4(X+2)$ costs $O(L)$ in absolute coefficients and leaves
bounded coefficients separately on $d,p,r$. In particular the
least-factor condition for $r$ costs no independent sum over
its prime divisors. Also
$1/\prod_{q\mid d}(q-2)\ll L^2/D$ by Mertens' estimate.
For each separated sum, Cauchy–Schwarz and the
[multiplicative large sieve](https://pub.math.leidenuniv.nl/~evertsejh/Appendix.pdf#page=1)
bound the contribution before normalization, including the two
Fourier costs, by
$$
 \begin{aligned}
 &\ll \frac{L^4}{D}\sqrt{(M+D^2)M(N+D^2)N}\\
 &\ll L^4\left(\frac X D+\frac X{\sqrt Y}+D\sqrt X\right).
 \end{aligned}                                                \tag{8}
$$
Since $D\gg Y$ and there are $O(L^3)$ boxes, this is $o(T_X)$
after summing. The argument even allows an arbitrary common
1-bounded twist in $d$.

### The short interval ending at the square root

Write $\nu(d)$ for the number of distinct prime factors. The part
with $\sqrt X/L^{20}<d\le\sqrt X$ and
$\nu(d)\le0.35\log L$ is $o(1)$ **in absolute value** in (6).
In particular no first-order term remains, since a single old
prime is always smaller than $p\le\sqrt X$.

For $b\mid d$ the number of possible $n$ with $b\mid m$ is
$\ll_v X/(\varphi(b)L)$. Indeed $p>Y$ forces $P^-(n)>Y$.
In the progression $n\equiv a_h\bmod b$ sieve out primes
$\le X^{1/(4v)}$ not dividing $b$ with the ordinary upper
linear sieve of level $X^{1/4}$. The density product is
$\ll_v b/(\varphi(b)L)$ and the $O(X^{1/4})$ rounding cost
is absorbed since $b\le\sqrt X$. For each orientation $n$
specifies $p,r$ uniquely. Also $V(p)\ll_v1/L$. Use
$$
 \left|\prod_{q\mid d} Z_q(m)\right|
 \le\sum_{\substack{b\mid d\\b\mid m}}\frac1{\prod_{q\mid d/b}(q-2)}.
$$
After normalization the bound per $d$ is
$$
 \ll_v \prod_{q\mid d}\left(\frac1{q-1}+\frac1{q-2}\right)
 \le \frac{2^{\nu(d)}}{d}\,L^{o(1)} .
$$
For the last inequality, $\sum_{q\mid d}1/q=O(\log\log L)$
by splitting at $L$ and using $d\le\sqrt X$.

Fix the product of all but the largest prime. The largest lies
above $Y$ in an interval of multiplicative ratio at most $L^{20}$,
so its reciprocal sum is $O_v((\log L)/L)$ by the prime number
upper bound on dyadic intervals. Summing the other factors gives
at most
$$
 L^{-1+o(1)}
 \sum_{j\le0.35\log L}\frac{(2\log L+O(1))^j}{j!}
 \le L^{-1+0.35(1+\log(2/0.35))+o(1)}=o(1).                   \tag{9}
$$
The cutoff on $\nu(d)$ matters for this argument. Dropping it
would lose the saving in (9).

### Beyond the square root using the largest old prime

One can remove an additional region of (6), without a restriction
on the number of factors. Fix constants
$$
 1/v<A<\alpha<\beta_0\le 1/2,\qquad
 B>0,\qquad 2\beta_0+B<1,\quad 2\beta_0+5B<2 .
$$
Then the **signed** contribution of the following region is $o(1)$,
$$
 \boxed{\quad X^\alpha<p\le X^{\beta_0},\quad
 d=q e>\sqrt X,\quad q=P^+(d),\quad
 Y<q\le X^A,\quad e\le X^B .\quad}                            \tag{10}
$$
In particular for $v=6$ we can use
$(\alpha,\beta_0,A,B)=(0.374,0.375,0.373,0.249)$.
Here the product reaches exponent $0.622$. With $\beta_0=3/8$,
$A,\alpha$ approaching $3/8$ from below and $B$ approaching
$1/4$ from below, the upper endpoint approaches $5/8$.
This is a region in several variables, **not** a level of
distribution $5/8$ for all of (6).

To see why the ordering helps, write $C(e)=\prod_{\ell\mid e}(\ell-2)$
and use (5) with the indicated modulus. On the true support
$q>P^+(e)$ and $p>q$, so $n$ is a unit at every factor. We have
$$
 Z_q(m)\prod_{\ell\mid e}Z_\ell(m)
 =\sum_{b\mid e}\frac{\mu(b)\varphi(b)}{(q-2)C(e)}
       \left[\Delta_b(n)-\varphi(q)\Delta_{bq}(n)\right].       \tag{11}
$$
Expand the product on $e$. The two principal terms cancel
exactly since $\varphi(bq)=\varphi(b)\varphi(q)$. The gain is
that the largest old prime can now be an entire modulus group
of size below the current prime, while the other group only
needs room for a divisor of $e$.

We may restrict to $X/L^K\le n<X$ and separate the anchor
rectangles as in Section 3 with sufficiently large fixed $K$
and then sufficiently fine logarithmic mesh. Indeed the sum
of absolute products on the left of (11) over $d\le X$ is
$\ll\tau(m)L^{O(1)}$ per $n$ by the same argument as before
(8). The boundary costs are negligible by divisor moments.
Keep $P^-(r)>X^\alpha$ in external rectangles so (11) still
holds. The coefficient $V(p)$ on the prime variable is monotone
and bounded, so partial summation preserves Siegel–Walfisz.

Separate $q>P^+(e)$ and $qe>\sqrt X$ by the finite Fourier
comparisons of Section 3, with $P^+(1)=1$. For each frequency
the sum over possible $e$ at a fixed $b$ gives a coefficient of
size at most
$$
 \varphi(b)\sum_{\substack{e\le X^B\\ b\mid e}}
            \frac{1}{C(e)}
 \ll L^2 \sum_{j\le X^B}\frac1j\ll L^3 ,
$$
where $e$ is odd and squarefree. The factor
$\varphi(q)/(q-2)$ is bounded. For the $\Delta_b$ part the
sum over $q$ of $1/(q-2)$ costs at most $O(L)$. Thus both
parts are separated with only polylogarithmic losses.

Apply [Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
directly with the prime $p$ in the first sequence and $r$ in
the other. Use modulus groups $(q,b,1)$ for $\Delta_{bq}$ and
$(1,b,1)$ for $\Delta_b$. In dyadic boxes the three requirements
in (4.15) hold with fixed power margins by $A<\alpha$ and the
two strict inequalities on $B$. The upper weights of Section 3
are unnecessary here. The signed error saves arbitrary logarithmic
powers, proving (10). The same proof allows extra separate interval
cuts on $p,q,e$ and hence fixed finite disjoint unions of these
regions.

## 7. A real-variable description of the remainder

At $v=6$ keep only starts for which **both** members have no
prime factor through $Y$. Say a member is active when its least
prime is at most $\sqrt X$. For such a prime put
$w_p=V(p)/V_Y$. Let $\mathcal A_1$ and $\mathcal A_2$ be the
retained starts with exactly one and exactly two active members,
respectively. Then
$$
 \boxed{\quad T_X R_6=
    \sum_{\mathcal A_1}(1-w_p)
   +\sum_{\mathcal A_2}(1-w_p-w_q).\quad}                      \tag{12}
$$
For the two active members the primes $p,q$ cannot coincide
because their common divisor would divide 2. Only the smaller
prime deletes the pair. Both enter the projected loss. This
explains the minus sign in the second sum.

Every retained member at most $X$ has at most five prime factors
counted with multiplicity. On $\mathcal A_2$ write $u=L/\log p$,
$t=L/\log q$. The limiting summand is $1-(u+t)/6$ by Mertens'
theorem. The replacement costs $o(1)$ after normalization since
the ordinary dimension-two upper sieve bounds the retained
population by $O(T_X)$ for fixed $v$. Positive limiting weight
requires $u+t<6$ with $u,t\ge2$. Hence both least primes exceed
$X^{1/4}$, one exceeds $X^{1/3}$, and $pq>X^{2/3}$ by
$1/u+1/t\ge4/(u+t)$. Apart from the negligible primes at most
$\sqrt X$ and endpoint exceptions, one member then has exactly
two prime factors and the other has two or three. These sign
restrictions concern the limiting weights. They need no finite
sign assertion at the boundary $u+t=6$.

Here are the finite values from [the experiment](checks/inverse_projection.py)
on the scale $\widehat T_X=S(\sqrt X)X/L^2$, using the exact
products $w_p$ and both original intervals.

| $X$ | Full | Projected | One active | Two active | $R_6$ |
|---:|---:|---:|---:|---:|---:|
| $10^6$ | −0.0350109 | +0.0010745 | +1.4768263 | −1.5129117 | −0.0360854 |
| $10^7$ | −0.0458754 | −0.0000389 | +1.3990720 | −1.4449085 | −0.0458365 |
| $10^8$ | −0.0394052 | +0.0003405 | +1.4575251 | −1.4972708 | −0.0397457 |
| $10^9$ | −0.0384709 | +0.0000046 | +1.4735809 | −1.5120564 | −0.0384755 |

**Remaining estimate.** By (2)–(3) a sufficient bound would be
$$
                   \liminf_{X\to\infty}R_6(X)\le 0.2585.       \tag{13}
$$
Indeed $0.7068+0.2585=0.9653<0.96530059$. A limsup estimate
in (13) would give the corresponding full limsup bound. By
(6)–(9) one need only consider conductors above $\sqrt X$ and
those in the short interval with more than $0.35\log L$ prime
factors. We can also omit the regions in (10). Alternatively,
one can work directly with the cancellation
in (12). The table gives no asymptotic control of this difference.
Neither (13) nor a sufficient estimate for the full sum is proved.

The [next calculation](LARGEST_PRIME.md) sums (11) over the
smaller primes first. It extends the ranges of cancellation and
gives $0.6102-o(1)\le R_6+\pi_2(X)/T_X\le1.3119+o(1)$.
This raises the sufficient liminf threshold in (13) to $0.6100$.

## 8. Verification

[InverseProjection.lean](BitstringSieve/InverseProjection.lean)
checks the local unit count, product expansion, omitted subsets,
largest-prime cutoff, removal of the local principal character,
two-active identity, inequalities for positive pair weights, and
decimal comparison given an enclosure for $c$. The analytic bounds
in Sections 2–6 and asymptotic interpretations are paper arguments.

Run from this directory with Python and NumPy.

~~~sh
python checks/projection_bound.py
python checks/inverse_projection.py 1000000 10000000 100000000 1000000000
~~~

The first script uses rational and integer arithmetic. The second
checks the two orientations, actual inverses, subset expansion and
largest-prime separation (11) with fractions on small inputs, then
uses blockwise least-factor histograms and floating-point weights
for the table.
