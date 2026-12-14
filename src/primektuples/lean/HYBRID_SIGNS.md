# Signed and absolute tails in the same gap-two sum

Take the [new weight](THREE_OR_MORE.md) on the first integer
and the [original complementary weight](EVEN_PAIRS.md) on
the second. What happens when we try to truncate the first
list by its number of prime factors?

I get two different answers for this **same arithmetic sum**.
After the contributions with any fixed number of factors
are evaluated, the signed tail tends to zero as the cutoff
grows. The absolute tail above **every fixed cutoff** tends
to infinity in the same units. This provides a concrete
obstruction to extending the absolute truncation of the
earlier weight. It also gives an example where a signed
truncation is possible even in the presence of that obstruction.

Use $L=\log X$, $w=10^{-3}L^{-1/2000}$, $P$ the prime indicator,
$H=P+E$ from [the first comparison](EVEN_PAIRS.md#1-the-transfer),
and $B=B_w$ from [the second](THREE_OR_MORE.md#1-the-weight).
Put
$$
 B_r=B\mathbf1_{\omega=r},\qquad
 \langle f,g\rangle_X=\frac{L^2}{\mathfrak S X}
                         \sum_{1\le n\le X}f(n)g(n+2).
$$
All the limits below keep the gap fixed. For $r\ge3$ let
$$
 J_r=\begin{cases}
  (-1)^{(r+1)/2}\pi^{r-1}/r! & r\text{ odd},\\
  0 & r\text{ even}.
 \end{cases}
$$
My results are
$$
 \boxed{\langle B,H\rangle_X\longrightarrow 2,\qquad
        \langle B_r,H\rangle_X\longrightarrow 2J_r
                       \quad(r\ge3\text{ fixed}).}              \tag{1}
$$
In particular $\sum_{r\ge3}J_r=1$ by the sine series at
$\pi$, and
$$
 \begin{aligned}
 \lim_{m\to\infty}\lim_{X\to\infty}
      \langle B\mathbf1_{\omega>m},H\rangle_X&=0,\\
 \lim_{X\to\infty}
      \langle |B|\mathbf1_{\omega>m},|H|\rangle_X&=+\infty
            \qquad(m\text{ fixed}).                            \tag{2}
 \end{aligned}
$$
The second conclusion uses a lower bound of order
$(4/\pi)^r/\sqrt r$ on the absolute coefficient at odd $r$.
Its proof uses a bounded oscillatory test on the logarithms
of the prime factors.

These are paper arguments for review. The [Lean file](BitstringSieve/HybridSigns.lean)
checks the signed series, the two limit transfers given
their inputs and positivity of two kernels. It does not
prove the prime distribution or integral estimates. The
corresponding sum with $H$ replaced by $P$ is still open.

## 1. Why the whole signed sum is accessible

On $X<n\le2X$ the [short moments](THREE_OR_MORE.md#2-first-keep-the-semiprime-strip)
with one $H_{1/2}=H$ and a ramp $A_w$ give
$$
    \sum A_w(n)H(n+2)\ll w^{-1}X/L^{2+1/500}
$$
in absolute value. Indeed the terms from the two
triangles have the same main term after multiplication
by their respective cutoff exponents. On the semiprime
strip use the [short interval count](THREE_OR_MORE.md#32-supply-the-short-interval-on-the-other-side)
with the individual weight $H$ on the second side. This
costs $O(wX/L^2)$ even in absolute mass. Thus
$T_w=P-B$ satisfies $\langle T_w,H\rangle_X=o(1)$,
summing dyadically with $w$ kept fixed at the endpoint.
Now $\langle P,H\rangle_X\to2$ by the
[prime and complementary moment](EVEN_PAIRS.md#12-returning-to-the-exact-midpoint).
This gives the first part of (1). There is no truncation
in this argument.

## 2. Transfer for a fixed number of factors

On the open simplex $\Delta_{r-1}$ of positive $x_i$
with sum one put
$$
 b(x)=-\sum_{I\subseteq\{1,\dots,r\}}(-1)^{|I|}
                   \mathbf1_{\sum_{i\in I}x_i<1/2},\qquad
 d\sigma(x)=\frac{dx_1\cdots dx_{r-1}}{x_1\cdots x_r}.
$$
Values on the finitely many splitting planes are
immaterial. I claim the limits
$$
 \boxed{\begin{aligned}
 \langle B_r,H\rangle_X&\to \frac{2}{r!}\int b\,d\sigma,\\
 \langle |B_r|,H\rangle_X&\to \frac{2}{r!}\int |b|\,d\sigma .
 \end{aligned}}                                                \tag{3}
$$
The absolute value in the second line is only on the
first side. This is what allows the same prime distribution
argument to give both results.

### 2.1. The small-factor edge with a signed second weight

First use $X<n\le2X$ and write $x_i=\log p_i/\log n$
for the distinct prime factors of $n$. Suppose the least
$x_i$ is in $(u/2,u]$ for $u\le\epsilon<10^{-4}$. Pair
subsets that differ by the least factor. For a nonzero
$B_r$ one of the subset sums without that factor must
lie between $1/2-w-u$ and $1/2$. For the sharp $b$
the same holds with $w=0$. All first weights are at most
$2^r$.

For either weight the absolute product mass against $H$
on this piece is
$$
        \ll_r (u+w)(1+\log(1/u))^r X/L^2+O_r(X^{0.97}).         \tag{4}
$$
Here and below use only nonempty pieces, so $uL$ is
bounded below by an absolute positive constant. We give
the details since the first member need not be a semiprime.

Use the [two-sided rough count](EVEN_PAIRS.md#3-counting-pairs-with-two-factorizations)
with the same parameter $j=\omega(n)+\omega(n+2)$ and
$T=10^{-4}L/(j+1)$. Fix the part $a$ of $n$ on primes
through $Y=e^T$ and the subset of these primes in the
specified near-half divisor. Its remaining part lies
in $O(1+(u+w)L)$ log bins of length one. Both variables
after removing $a$ are rough, in $[X^{0.49},X^{0.51}]$.
The sum of $V(a)/a$ is $\ll_r(1+\log(1/u))^r$ since
$a$ is squarefree with at most $r$ factors, all at least
$X^{u/2}$. There are at most $2^r$ subset choices. This
side costs the displayed harmonic factor times
$O_r((u+w)L/T^2)$.

On the other side the [small-part summation](EVEN_PAIRS.md#5-finish-the-absolute-estimate)
costs $(j+1)^{O(1)}/L$, including the exponential weight
$1.03^{\omega(n+2)}$. At fixed $r$ this allows geometric
summation over $j$. For clarity, if the second member
has an exceptionally large repeated part, use the
square-divisor error $O(X^{1-10^{-4}/2+o(1)})$ of that
argument once for the whole sum. Equivalently, (4) is
stated off this global exceptional set. All bin and sieve
errors left over fit $O_r(X^{0.97})$ as before.

Summing over dyadic $u$ from $\epsilon$ down to
$\asymp 1/L$ costs in normalized units
$$
 \ll_r \epsilon(1+\log(1/\epsilon))^r+
                  w(1+\log L)^{r+1}+o(1).
$$
Thus the edge can be removed in the indicated order of
limits. The corresponding sharp simplex integral is
absolutely convergent. Indeed on the same small-coordinate
piece there must be a near-half subset crossing. Two
coordinates, one on each side other than the smallest,
are at least $1/(4r)$. Fixing the other coordinates, the
two remaining ones have prescribed sum and a free interval
of length $O(u)$. Their reciprocals are bounded, the
smallest coordinate costs $\log 2$, and the other
integrations cost at most powers of $\log(1/u)$.

### 2.2. The interior

Fix $\epsilon$ and require $x_i\ge\epsilon$ throughout.
For fixed $r$ the difference between $B_r$ and the sharp
weight can be dropped, even against $|H|$. A change
requires a divisor in the strip of width $w$. Use the
proof of (4) with $O(1+wL)$ bins and all small-part
harmonic costs bounded in terms of $\epsilon,r$.
The error is $O_{\epsilon,r}(w+1/L)+o(1)$ in normalized
units. The absolute value on the first entry changes by
no more than its argument does.

On this interior replace $H(n+2)$ by the short odd
Möbius triangle $G(n+2)$ with $D=\sqrt X/L^C$ and
$C$ an arbitrarily large fixed constant. Here is why the
[absolute comparison](EVEN_PAIRS.md#12-returning-to-the-exact-midpoint)
works with the first entry replaced by this interior
indicator. Choose the small-prime parameter in the proof
of that estimate at most $\min(10^{-4},\epsilon/2)$.
The first side is then unsplit with small part 1, all
prime factors above $Y$, and weight bounded by $2^r$.
Its marks and exponential factor cost $O_{\epsilon,r}(1)$.
Thus the same exponential and marked bounds hold on the
second side. The exclusions, pointwise change and
remaining rough-pair count of that comparison apply
unchanged. This costs $o(X/L^2)$.

It remains to evaluate the first moment of $G$ on an
ordered product of $r$ primes in fixed interior regions.
Divide the answer by $r!$. For any fixed log saving,
subdivide each prime variable into cells of ratio
$1+L^{-J}$ with $J$ sufficiently large. Discard cells
crossing the product endpoints, the $x_i=\epsilon$
planes or the subset splitting planes. For specificity
their integer volume is $O_r(X L^{r-1-J})$ or less.
Indeed enlarge each by one integer at either endpoint,
which is harmless since all sides grow as powers of $X$.
In coordinates $t=\prod_i p_i$ and $x_1,\dots,x_{r-1}$
the volume element is $(\log t)^{r-1}dt\,dx$. Each
boundary has thickness $O_r(L^{-J})$ in $\log t$ or
the simplex. Products of $r$ primes have at most $r!$
ordered representations. Cauchy with
$\sum_{m\le3X}\tau(m)^2\ll XL^3$ makes these errors
negligible, say with $J=10r+20$. Repeated primes have
a square divisor with base at least $X^{\epsilon/2}$
and are negligible by the same argument.

In one remaining box let $N$ be the product count and
$N(d)$ count products congruent to $-2\bmod d$. Then
for any fixed $A$, for sufficiently large $C$,
$$
       \sum_{\substack{d\le D\\d\ {\rm odd}}}
          |N(d)-N/\varphi(d)|\ll_{r,\epsilon,A} X/L^A.          \tag{5}
$$
To justify the extension of the [two-prime large sieve](MIXED.md#3-divisibility-of-the-partner-in-a-rectangle),
split off the first prime and group the other $r-1$.
The two coefficient lists lie below $U,V$ with $UV\ll X$,
$U,V\ll X^{1-\epsilon/2}$ and squared norms $O_r(U),O_r(V)$
by ordered multiplicity. On replacing characters by
their primitive inducers, products sharing a prime with
$d$ cost in total
$\ll_r X\sum_{p\ge X^{\epsilon/2},\ p\le D}p^{-1}
\sum_{d\le D,\ p\mid d}1/\varphi(d)\ll X^{1-\epsilon/2}L^2$.
The conductor-one term is the stated main term.
Small nonprincipal conductors through $L^M$ use
[Siegel–Walfisz](https://kskedlaya.org/ant/chapter-11.html)
on the first prime. For larger conductors in $[R,2R)$
the [multiplicative large sieve](https://kskedlaya.org/ant/chap-bombieri2.html)
and Cauchy give
$$
 \ll_r L^2\left(X/R+\sqrt X(\sqrt U+\sqrt V+R)\right)
$$
including the sum over multiples of the conductor.
Taking $M,C$ sufficiently large proves (5). They can
absorb all polynomially many cells in $L$, since $J$
is chosen first.

Consequently the second weight gives a common multiplier
$\mathfrak S/\log D+O(L^{-3})$ by the
[one-variable convolution](EVEN_PAIRS.md#11-a-slightly-shorter-weight).
The prime number theorem in the individual boxes gives
the first count with its bounded signed or absolute weight.
The product of prime measures is
$dt\,d\sigma(x)/\log t$ after the above change of
coordinates. This proves (3) on the interior, since
$L/\log D\to2$. Remove the edge by Section 2.1 and
sum dyadic intervals as before. All estimates use the
same endpoint width throughout, and are uniform for
widths comparable to the indicated log power.

## 3. Small signed coefficients and large absolute coefficients

The integral of $b$ vanishes for even $r$ by pairing
complements. For odd $r\ge3$ define
$$
          K_r=\frac1{r!}\int |b|\,d\sigma.
$$
I obtain
$$
 \boxed{\frac1{r!}\int b\,d\sigma=J_r,\qquad
                   K_r\gg (4/\pi)^r/\sqrt r .}                  \tag{6}
$$

### 3.1. A factorized test on the positive orthant

Put $S=\sum y_i$ and $x_i=y_i/S$ for $y_i>0$.
Choose any real function $f$ with $|f|\le1$ and
$f(y)=O_f(y)$ at zero. Consider
$$
 I(f)=\frac1{r!}\int b(y/S)\, S e^{-S}
                 \prod_i f(y_i)\frac{dy_i}{y_i}.
$$
The radial measure becomes $e^{-S}dS$ times $d\sigma(x)$.
In particular $|I(f)|\le K_r$. The factor $S$ in the
integrand is needed here.

Define
$$
 U(t)=\int_0^\infty e^{-y} f(y)\sin(ty)\frac{dy}{y},
 \qquad
 V(t)=\int_0^\infty e^{-y} f(y)\sin(ty)\,dy .
$$
For the tests below,
$$
 I(f)=\frac{(-1)^{(r+1)/2}2^r}{\pi(r-1)!}
           \int_0^\infty U(t)^{r-1}V(t)\frac{dt}{t}.           \tag{7}
$$
Indeed, the subset condition is the positive sign of
$S-2\sum_{i\in I}y_i$. The half constant cancels from
the indicators. Use the damped sign formula
$\int_0^\infty e^{-\lambda t}\sin(tc)\,dt/t=\arctan(c/\lambda)$.
The alternating exponential sum factors as
$(2i)^r\prod_i\sin(ty_i)$. Taking the imaginary part and
the minus sign in $b$ gives the sign in (7).
Expanding $S$ gives $r$ identical terms with one $V$.
For positive damping the interchange is absolute, using
the condition at zero on $f$, the small-$t$ sine bound
and the exponential weights. On the spatial side the
damped arctangents are bounded and
$\int e^{-y}|f(y)|dy/y$ is finite. On the frequency side
the following tests have nonnegative $U,V$, so monotone
convergence removes the damping. These justifications
are at fixed $r,f$.

### 3.2. Removing the test

First take $f(y)=1-e^{-ay}$ for $a>0$. Then
$$
 U(t)=\arctan t-\arctan(t/(1+a)),\qquad
 V(t)/t=(1+t^2)^{-1}-((1+a)^2+t^2)^{-1}.
$$
Let $a$ tend to infinity. Domination on the spatial side
uses the integrability of $|b|$ already proved. On the
frequency side the integral becomes
$\int_0^\infty(\arctan t)^{r-1}dt/(1+t^2)=(\pi/2)^r/r$.
This proves the signed formula. In particular
$J_3=\pi^2/6$, $J_5=-\pi^4/120$ and $J_7=\pi^6/5040$.
The earlier single-side coefficient at three factors
is the first term of this series.

### 3.3. A bounded test detecting large absolute mass

Take the degree $r$ Fejér mean of $\operatorname{sgn}(\sin y)$,
evaluated at $Ty$ where $T=e^{r-1}$ in this section only:
$$
 f(y)=\sum_{\substack{1\le k\le r\\ k\ \rm odd}}
  \frac4{\pi k}\left(1-\frac{k}{r+1}\right)\sin(kTy).
$$
The bound $|f|\le1$ follows by convolution with the
nonnegative kernel $(r+1)^{-1}|\sum_{j=0}^r e^{ijv}|^2$
of mean one. All sine coefficients are positive.
For a single sine $\sin(ay)$ the kernels in (7) are
$$
 U_a(t)=\frac14\log\frac{1+(t+a)^2}{1+(t-a)^2},\qquad
 V_a(t)=\frac12\left(\frac1{1+(t-a)^2}
                         -\frac1{1+(t+a)^2}\right).
$$
These follow by multiplying the two sines and integrating
the cosine difference, or differentiating the first
formula in the damping parameter. Both are nonnegative
for $a,t\ge0$. Thus we can retain **just the first
harmonic** in a lower bound for $|I(f)|$.

On $T\le t\le T+1$, $U_T(t)\ge(\log T)/2$ and
$V_T(t)\ge1/8$. Write $c_r=4r/(\pi(r+1))$ for the
first coefficient. By (7),
$$
 K_r\ge |I(f)|\gg
 \frac{2^r c_r^r}{(r-1)!}\frac{((\log T)/2)^{r-1}}{T}
 \gg \frac{(4/\pi)^r}{\sqrt r}.
$$
The last step uses Stirling's formula and
$(r/(r+1))^r\ge e^{-1}$. This proves (6).
The oscillatory test is a device for bounding one
simplex integral. It is not imposed on the arithmetic
sample in (3).

## 4. Consequences at the fixed shift

Equation (3) and the signed evaluation prove the fixed
classes in (1). For the signed tail subtract their
finite sum from the whole signed limit. The limit at
cutoff $m$ is $2-2\sum_{3\le r\le m}J_r$, of size
$O(\pi^{m+1}/(m+1)!)$ for large $m$. For the absolute
tail choose **one** odd $r>m$. At every endpoint
$$
     \langle |B|\mathbf1_{\omega>m},|H|\rangle_X
           \ \ge\ \langle |B_r|,H\rangle_X .
$$
The right side tends to $2K_r$. By (6) we may choose
this limit arbitrarily large before sending $X$ to
infinity. This proves divergence, with no uniformity
in $r$ required.

There is a related one-sided statement on actual integers.
The same simplex integral gives
$$
           \frac{L}{X}\sum_{X<n\le2X}|B_r(n)|\to K_r .
$$
Use the single-side prime integral of Section 2.2 without
the second weight. At the edge in Section 2.1 the first
side alone costs $O_r((u+w)(1+\log(1/u))^r X/L)$.
Indeed fix the part on primes through $X^{10^{-4}/(r+1)}$
and use the same near-half bins, now just counting the
two remaining rough variables independently. Each
enclosing interval of size $U\asymp$ its lower endpoint
contains $O_r(U/L)$ such numbers, by the one-variable
upper sieve (or by fixing all but the largest of the
boundedly many prime factors and using prime counting).
This proves the single-side assertion.

### 4.1. A quantitative lower bound without interchanging limits

For the specific $w$ in this note one can take a growing
odd count in the single-integer lower bound. Let
$u=\log(1/w)$ and choose an odd integer $r=u/4+O(1)$.
Then
$$
 \frac L X\sum_{X<n\le2X}|B_r(n)|
      \gg \frac{w^{-\log(4/\pi)/4}}{\sqrt{\log(1/w)}}.           \tag{8}
$$
Here no uniform large sieve bound for prime products is
needed. We give details to distinguish this estimate
from the fixed-$r$ argument at the prescribed shift.

Restrict the sharp integral to all $x_i>2w$ and all
subset sums at distance $>2w$ from $1/2$. The loss in
$K_r$ is
$$
      \ll \frac{r^{O(1)}4^r w(1+u)^{r}}{r!}=o(1).
$$
For the splitting strips with all coordinates above $2w$,
choose the subset in at most $2^r$ ways and two coordinates
of size at least $1/(4r)$ on opposite sides in at most
$r^2$ ways. Integrate the one free large coordinate
over an interval of length $4w$, pay $O(r^2)$ for their
two reciprocals, and bound the other log integrals by $u$.
Use $|b|\le2^r$. For a least coordinate $v\le2w$ use
the crossing argument of Section 2.1 with width $v$,
choose the least coordinate in $r$ ways, and integrate
$dv/v$ times $O(v)(\log(1/v))^{r-3}$. Its integral is
$O(w(1+u)^{r-3})$, by substituting $v=2we^{-s}$ and
using $r\le u/3$ for large $u$. This proves the claimed
bound, since $-1+(1+\log16)/4<0$ by Stirling.

On the retained region restrict the product to
$[1.1X,1.9X]$. Cover by the cells of ratio $1+L^{-2}$
meeting this region. For large $X$ they remain inside
$[X,2X]$ in the product and keep every subset at distance
$>w$ from the boundary, because the total log change is
$O(r/L^2)$. The sharp and ramp weights agree throughout
each cell. All prime variables exceed $X^w$. The prime
number theorem in each interval gives its prime integral
with relative error $O(L^{-5})$ uniformly, using any
sufficiently large fixed log saving since $wL\gg L^{0.99}$.
Multiply the estimates for the $r$ intervals and sum
nonnegative contributions, which costs only a relative
$O(rL^{-5})$. After division by $r!$ the repeated-prime
cost is bounded by $2^r O(X/X^w+\sqrt X)$ by square
divisors. Applying (6) to the retained integral proves (8).

## 5. The part that still sees the twin discrepancy

There are two natural second weights whose sum is $H$.
Their difference is $\mu H$, since $E-P=\mu H$.
Consequently (1) and the [zero mixed moments](THREE_OR_MORE.md#3-the-strip-against-a-second-ramp)
give
$$
 \begin{aligned}
 \langle B,P\rangle_X &= \langle P,P\rangle_X+o(1),\\
 \langle B,E\rangle_X &= 2-\langle P,P\rangle_X+o(1),\\
 \langle B,\mu H\rangle_X &= 2-2\langle P,P\rangle_X+o(1).
 \end{aligned}
$$
This singles out the remaining question. Does the
correlation in the last line vanish? The large-sieve
calculation in Section 2 evaluates the **sum** of the
first two lines at each fixed factor count. It gives
no such estimate for the difference. Moreover $|\mu H|=|H|$
on this support, so the absolute tail in the last line
diverges by (2). This obstruction applies to the actual
remaining test as well.

The [comparison using smooth divisor weights](COMPOSITE_TUPLES.md#2-finite-cancellation)
relates this signed test to a sum supported on pairs of
composites whose normalized absolute mass stays bounded.
That comparison also extends to larger patterns.

## 6. Numerical and formal checks

The [calculation](checks/hybrid_signs.py) uses the same
two segmented divisor sums and the [archive](checks/hybrid_signs.csv)
uses a fixed width $0.001$ for comparison. At $10^8$,
with the earlier normalization and numerical truncation
of $\mathfrak S$, the first weight has the following
breakdown. The last column is the signed asymptotic
coefficient for a shrinking width, included as a reference.

| $r$ | $\langle B_r,H\rangle$ | $\langle \lvert B_r\rvert,H\rangle$ | $\langle \lvert B_r\rvert,\lvert H\rvert\rangle$ | $\langle B_r,P\rangle$ | $2J_r$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 2.987185 | 2.987185 | 3.660442 | 1.494948 | 3.289868 |
| 4 | 0.004854 | 0.031647 | 0.036548 | 0.002471 | 0 |
| 5 | −0.731383 | 1.522515 | 1.699806 | −0.367248 | −1.623485 |
| 6 | −0.001237 | 0.005331 | 0.005745 | −0.000583 | 0 |
| 7 | 0.014052 | 0.015431 | 0.016187 | 0.006983 | 0.381504 |
| All | 2.273470 | 4.562108 | 5.418727 | 1.136572 | 2 |

In particular the first side already has both signs at
five factors. The large-$r$ lower bound uses the limit
in $X$ for one fixed $r$ at a time. This table is too
small to illustrate that limit for large $r$.

Run from the Lean directory.

```text
python -B checks/hybrid_signs.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_hybrid_signs.py) use direct small
divisor sums, the sine series and kernel differentiation
and reproduce the archive. [HybridSigns.lean](BitstringSieve/HybridSigns.lean)
derives the series from the sine expansion at $\pi$, checks
the kernel signs and treats the signed and unsigned limits
separately. The analytic input to (3) and (6) remains
outside Lean.
