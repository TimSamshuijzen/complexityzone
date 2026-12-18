# Joint bounds for two and three factors

The [sixth-root question](ROUGH_CHANGES.md#7-what-remains)
concerns primes $m-2$ for which $m$ is squarefree with two or
three prime factors, all greater than $X^{1/6}$. The results
below are unconditional analytic arguments, using the
[distribution estimates of Pascadi](https://arxiv.org/abs/2505.00653).
The requested upper bound $2.8029$ remains open.

* The upper bound for $B_6$ drops from $3.625$ to **3.5412**.
* The sufficient upper threshold rises from $2.8029$ to
  **2.8637**. The remaining distance between the bounds is
  $0.6775$ in units of the predicted twin count.
* A comparison construction gives $B_6\to 2\log 5>3.2187$
  even with very accurate divisor counts and no twins. It
  explains a limitation of optimizing the two counts using
  the divisibility of $m$ alone.

## 1. Keeping both counts

Use $L=\log X$, $S=2C_2$, $\mathcal N=SX/L^2$, and divide
all pair counts by $\mathcal N$. Restrict $\sqrt X\le m\le X$.
The prime test is always on $m-2$. Let $D_j(s)$ count, in these
units, those with $m$ a squarefree product of exactly $j$
primes exceeding $X^{1/s}$. Write
$$
 A=D_2(6),\qquad B=D_3(6),\qquad B_6=A+B,\qquad
 \tau=\tau_X .
$$
Here $\tau$ is the normalized twin count from the previous
note. Define $N_s$ as there, imposing only the size and prime
tests and the exclusion of primes through $X^{1/s}$ from $m$.
For $4\le s\le6$,
$$
 N_s=\tau+D_2(s)+D_3(s)+D_4(s)+D_5(s)+o(1).                  \tag{1}
$$
This uses the strict cutoff, the negligible initial interval
for twins and the $O(X^{1-1/s})$ bound on the repeated factors.

The following inequalities hold together, up to $o(1)$.
$$
 \boxed{\begin{aligned}
 \tau+A+B+D_4(6)+D_5(6)&\le 3.5412,\\
 \tau+A+B&\ge 2.8637,\\
 \tau+A+\tfrac12 B&\ge 1.7242,\\
 \tau+A+\tfrac14 B&\ge 1.2017,\\
 \tau+A&\ge 0.8215 .
 \end{aligned}}                                               \tag{2}
$$
In particular, under a shortage $\tau=o(1)$, the semiprime
count alone is at least $0.8215-o(1)$. For any observed
value of $A$ the triple count must satisfy
$$
 \max(0,2.8637-A,3.4484-2A,4.8068-4A)-o(1)
 \ \le B\ \le 3.5412-A+o(1).                                  \tag{3}
$$
There is also a separate upper bound $B<2.2791+o(1)$
from Section 4. Each lower line of (2) gives a sufficient test
for infinitely many twins if its left side **with $\tau$
omitted** falls below the stated constant by fixed slack
along an unbounded sequence.

## 2. Count the loss at the least prime

Take the sequence $\mathcal A$ of $m$ in the given interval
with $m-2$ prime. Let $S_p$ count $p\mid m$ with no prime
smaller than $p$ dividing $m$, still in units of $\mathcal N$.
The first prime to divide $m$ is unique. Thus when $s_1>s_2$,
$$
 N_{s_2}=N_{s_1}-\sum_{X^{1/s_1}<p\le X^{1/s_2}}S_p .          \tag{4}
$$
This subtraction accounts for both types of products
simultaneously. In particular a triple whose two smaller
primes lie in the band loses only one unit.

Write $a=\log p/L$. We use the following two bounds on fixed
subintervals $I$ of the indicated ranges. Endpoint conventions
do not affect them. The estimates control the **sum** over $p$.
$$
 \begin{aligned}
 \sum_{a\in I}S_p
 &\le \int_I\frac{4\,da}{a(1-a)}+o(1),
                      && I\subset[1/7,1/4],\\
 \sum_{a\in I}S_p
 &\ge \int_I\frac{2\log(\ell(a)/a-2)}{a(\ell(a)-a)}\,da-o(1),
                      && I\subset[2/15,1/6],\\
 \ell(a)&=\min\left(\frac{3a+8}{14},\frac{7-6a}{10}\right).
 \end{aligned}                                                \tag{5}
$$
Section 3 checks the level of distribution. To see the
constants, for a total level exponent $\theta$ the remaining
level after extracting $p$ is $\theta-a$. The density of the
class $m-2\equiv-2\bmod p$ is $1/(p-1)$ and the product
through the smaller primes is asymptotic to
$S e^{-\gamma}/(aL)$. Partial summation over $p$ contributes
$da/a$. Hence the linear sieve gives the integrand
$e^{-\gamma}/a^2$ times $F$ or $f$ at $(\theta-a)/a$.
For the upper sign take $\theta=(1+a)/2$ so the parameter is
in $[1,3]$. For the lower sign take $\theta=\ell(a)$ so the
parameter is in $(2,4)$. Use
$uF(u)=2e^\gamma$ and $uf(u)=2e^\gamma\log(u-1)$ on the
respective ranges. All limiting levels are approached from
below.

### Lower bound from the seventh root

At the seventh root the usual lower sieve at level $4/7$
gives $N_7\ge(7/2)\log3-o(1)$ by the
[fixed-residue calculation](ROUGH_CHANGES.md#2-sieve-the-neighbor-of-a-prime)
at parameter 4. Use the first bound of (5) in (4) to obtain
$$
              N_s\ge M(s)-o(1),\qquad
 M(s)=\frac72\log3-4\log\frac6{s-1}\qquad (4\le s\le 7).
                                                               \tag{6}
$$
At $s=6$ this gives $3.11585$ in place of $3.10555$ before
removing the products with at least four factors.

### Upper bound from the three largest factors

The upper sieve at level $3/5$ directly at the sixth root gives
$3.546$ with the coarse bound used in Lean. For a further gain
start instead at $s=15/2$.
The upper sieve parameter is $9/2$, and $uF(u)$ has derivative
$f(u-1)$ for $u>3$. By (4) and the second bound of (5),
$$
 \begin{aligned}
 N_6 \le\
 &\frac{10}{3}\left(1+\int_0^{3/2}
                  \frac{\log(1+b)}{2+b}\,db\right)\\
 &-\int_{2/15}^{1/6}
       \frac{2\log(\ell(a)/a-2)}{a(\ell(a)-a)}\,da+o(1)
 <3.5412+o(1).
 \end{aligned}                                                \tag{7}
$$
Replacing $\ell$ by the constant $3/5$ recovers precisely
the direct sixth-root bound, by the differential equation.
The improvement uses the distribution available for a
specific largest factor of the sieve modulus.

## 3. Checking the distribution input

We give details because a bound for unrestricted well-factorable
weights at level $3/5$ would be stronger than the quoted result.
We use [Pascadi, Propositions 4.4, 5.2 and 5.5](https://arxiv.org/pdf/2505.00653#page=20),
including the actual placement of the prime factors. The direct
upper sieve is covered by Theorem 1.3(ii) for Iwaniec's weights.
The details below allow ordinary Rosser weights separated at a
small power of $X$ for all three applications.

### The two ranges of the largest factor

For a fixed small margin $\delta>0$ take a finite partition
of the range of $a$ into intervals $[l,r]$ of width at most
$\delta$. On each, set
$$
 H=X^{\min_{[l,r]}\theta-r-100\delta},\qquad
 w_0=X^\nu,\qquad H_0=X^{\delta/4},
 \qquad 0<\nu<\delta/4 .
$$
Here $\theta$ is the relevant level function in (5).
Only use sufficiently small $\delta$. For the remaining
primes $w_0\le p_i<p$ use upper or lower Rosser weights
of level $H$, as appropriate. For a decreasing squarefree
list $p_1,\ldots,p_k$ use the sign $(-1)^k$ when
$p_1\cdots p_{i-1}p_i^3\le H$ at every odd index for the
upper weight and at every even index for the lower weight.
For the lower weight $p_1^2\le H$ is automatic here.
Include the empty list. See
[Pascadi, Definition 5.1](https://arxiv.org/pdf/2505.00653#page=23).
Write $b=\prod p_i$ and put the larger prime $p$ in front.

For the **first** estimate of (5), the full product $pb$
is in the well-factorable support at level $pH$.
Indeed $p^2\le pH$ and subsequent square tests follow
from the upper support on $b$. With $a\le1/4$,
$\vartheta(a)=\min((1+a)/2,(2-3a)/2)=(1+a)/2$.
Thus [Proposition 5.5, first part](https://arxiv.org/pdf/2505.00653#page=28)
applies with room for the margin.

For the **second** estimate of (5), the full product $pb$
is in the **upper** support at level $pH$. The first test
$p^3\le pH$ holds, and prefixing $p$ changes the parity of
the remaining tests. If the list including $p$ has at most
two slots, even with the small weight its modulus is below
$X^{1/2-\delta}$, so Bombieri–Vinogradov suffices.
Otherwise denote its largest three exponents by $a\ge b_1\ge c$.
Put $\ell=\ell(a)$, $u=(2-2\ell)/3$, $v=2\ell-1$.
Then
$$
 a+b_1+3c\le\ell,\quad
 2v-u\le a\le u-v/2,\quad 2a+u\le\ell<3u-a,\quad
 a<v,\quad 2a<1-\ell .                                       \tag{8}
$$
The first inequality is the third-slot test. The next two
bounds on $a$ give the two branches of $\ell$. All remaining
inequalities are linear on either side of $a=3/19$.

Here is the verification of
[the placement cases (i)–(iv) on page 31](https://arxiv.org/pdf/2505.00653#page=31).

* If $c\le u-v$, use (iv).
* Otherwise $a+c\ge v$ since $a\ge 2v-u$. If $a+b_1\le u$
  use (i) with $a+b_1$.
* If $a+b_1>u$ and $a+c\le u$, use (ii) with $a+c$.
  Indeed $a+2b_1+c\le u+2a\le\ell$.
* If $a+c>u$, then $b_1+c\ge2c>2(u-a)\ge v$.
  Should $b_1+c>u$ as well, $a+b_1+3c>3u-a>\ell$.
  Thus use (iii) with $b_1+c$, since $2a+b_1+c\le2a+u\le\ell$.

For the margin in (ii) and (iii), $2a+u=\ell$ only at
$a=1/6$. One can first drop a fixed small interval at that
end in the lower bound by positivity, then take $\delta$
small enough for the remaining compact interval. Finally
send the omitted length to zero. Alternatively the constant
level $3/5$ on that interval follows from Proposition 5.2.
The strict margin in (iv) is uniform. Thus Proposition 5.5
applies at exponent $\ell-O(\delta)$, with the displayed
support actually at most $X^{\ell-100\delta}$.

### From placement to a signed prime estimate

Here are the details of how we use the distribution results
for these weights. Write $\Delta(q)$ for the discrepancy
of the primes through $X-2$ at residue $-2$ modulo odd $q$,
relative to $\pi(X-2)/\varphi(q)$. The needed error is the
signed sum of $\Delta(q_0pb)$ with $q_0$ the small-prime
weight below, summed also over $p$ in its interval. The
large factor $p$ and the small part $q_0$ are recovered
uniquely from each modulus. In particular the unseparated
coefficient is bounded by one.

Use the proof of [Pascadi, Theorems 1.3 and 5.4](https://arxiv.org/pdf/2505.00653#page=23)
with the following details on the extra restrictions.
For a dyadic prime scale $x$ with $X/L^{C}\le x\le X$,
each required convolution length $N$ in
$[x^{2\delta},x^{1/3+\delta}]$ admits a placement of the
large slots in three groups, of sizes $q_1,q_2,q_3$, with
$$
 q_1\le Nx^{-\delta},\qquad N^2q_2q_3^2\le x^{1-\delta},
 \qquad N^2q_2^5q_3^2\le x^{2-\delta}.                       \tag{9}
$$
This is (5.3) of that paper. The changes from $\log X$ to
$\log x$ in the exponents are $o(1)$, absorbed in the margins.
At equality in a membership condition of (8), shrinking the
level by a further $O(\delta)$ enlarges $[v,u]$ and $u-v$.
The room in the auxiliary inequalities (ii)–(iv) was
reserved above. The direct upper sieve without a prescribed
factor uses Proposition 5.2 instead with level $X^{3/5-100\delta}$.

Apply [the separation argument for the signed errors](HIT_SPLITS.md#4-the-signed-error-in-a-box)
to the **labelled list including $p$**. With $O_\nu(1)$
slots, fix dyadic boxes meeting the support. Use a single
placement from one admissible tuple throughout each box.
Append $q_0\le H_0$ to the first group. This costs at most
a factor $2^{O_\nu(1)}X^{\delta/4}$ in the first inequality
of (9) and only constant factors in the other two. Thus
(4.15) of Pascadi holds with $\epsilon=\delta/100$.
The exact order tests and cutoff monomials separate by
finite Fourier expansion of intervals in sums of discretized
logs, with total absolute coefficient cost $L^{O_\nu(1)}$
as in the linked proof. This includes $p>p_1$.
The three resulting coefficient sequences have bounded
multiplicity by unique factorization. The placement can
depend on $N$ because the separation is performed **after**
choosing the convolution in the prime decomposition.

For specificity, the passage from convolutions to primes
uses [Maynard's proof with the order-three Heath–Brown
identity](https://arxiv.org/pdf/2006.07088#page=8)
with Pascadi's cutoff $x^{1/3+\delta}$ in place of
$x^{2/5}$. Retain the restriction to factors with least
prime at least $x^{1/(\log\log x)^3}$. Proper powers cost
$X^{1/2+o(1)}$ by the divisor bound. For a variable of
length $N$ in (9) use Pascadi's Proposition 4.4. The single
variable has rough support and the required Siegel–Walfisz
property as in the prime decomposition. In detail the
coefficients are $1,\log n$ or $\mu(n)$ on a rough interval.
For polylogarithmic moduli one may expand the small-prime
exclusion for $1,\log n$ by the fundamental lemma. For
$\mu$ convolve $\mu$ with the indicator of integers supported
on the excluded primes. Truncate this latter variable at
$N^{1/2}$ using Rankin's bound with exponent
$1-1/\log(x^{1/(\log\log x)^3})$, saving every power of $L$.
Apply Siegel–Walfisz for $\mu$ to the rest. Coprimality with
the auxiliary integer in Definition 4.3 can be included
in the excluded primes. It suffices to treat divisor count
$\le L^{O(1)}$ for that integer, by the trivial estimate
otherwise. The additional Euler factors for primes above
the roughness cutoff are then bounded. For larger moduli
use the trivial progression bound. Divide log coefficients
by $O(L)$.

The grouped variable has coefficients bounded by a fixed
divisor power times $O(L)$. One can truncate it at a large
logarithmic power before the separation, since the discarded
tuples have arbitrarily small logarithmic density by divisor
moments. The discrepancy cost obeys the same type of bound
by Cauchy–Schwarz with the divisor count of the shifted
integer and the polylogarithmic sum of reciprocal totients.
Likewise subdivide variable intervals at ratio $1+L^{-C'}$
to remove product endpoints before applying Proposition 4.4.
Boundary tuples cost arbitrarily small logarithmic density by
choosing $C'$ large. These reductions are on the original
bounded modulus weights. For short subintervals the
Siegel–Walfisz estimate is still relative to the original
dyadic length.

If there is no such variable, at most two long unweighted
or log-weighted variables remain. The others have product
at most $x^{10\delta}$ up to constants. The one-variable
case uses Maynard's fundamental lemma estimate. For two
use [Maynard's divisor estimate](https://arxiv.org/pdf/2006.07088#page=7),
since the largest limiting level in (5) is $5/8$, all
moduli are below $x^{0.63}$ and
$(1-10\delta)(2/3-3\delta)>0.63$ for small $\delta$.
These cases use the original coefficients. The initial
range below $X/L^C$ is negligible by the trivial progression
bound summed over these moduli, on taking $C$ large.
This gives an error $O_R(X/L^R)$ for any fixed $R$.
Restricting to $m\ge\sqrt X$ similarly has negligible cost.

### Small primes and the main terms

Take the ordinary upper Rosser weight of level $H_0$ on odd
primes below $w_0$. For upper bounds use the product of the
two upper weights. The ratio of the upper main term to the
local product can only decrease on deleting primes, by
[the first failed prefix identity](HIT_SPLITS.md#3-two-upper-sieve-weights).
For the lower main term on the large primes the direction
reverses. The first failure has even length, and the same
positive corrections are now subtracted. There is no
square-test failure at the first prime. Thus for either
direction comparison to the full interval gives the usual
linear sieve bound, with density $1/(p_i-1)$.
We use the [Rosser main term](https://arxiv.org/pdf/2109.02851#page=17)
and the [linear sieve functions](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
For the lower version one can also start from the recursion
$R^-_H(z)=1-\sum_{p<z}g(p)R^+_{H/p}(p)$ when $z^2\le H$,
where $g(p)=1/(p-1)$ for odd primes and $g(2)=0$.

For a lower bound, first multiply the lower large-prime
weight by the **exact** small-prime test. Replacing the latter
by the upper weight can introduce positive error. Each $m$
has at most eight choices for the prescribed factor here,
and the absolute large-prime weight is at most $2^{1/\nu}$.
Thus the unnormalized error is bounded by $8\cdot 2^{1/\nu}$
times the sum of the small upper weight minus the exact test
over the original prime starts. By Bombieri–Vinogradov and
the two linear sieve bounds this sum, in units of $\mathcal N$,
is at most
$$
 \frac{e^{-\gamma}}{\nu}
       \big(F(s_0)-f(s_0)+o(1)\big),\qquad s_0=\delta/(4\nu).
$$
The error tends to zero after $X\to\infty$ then $\nu\downarrow0$
at fixed $\delta$. Indeed $s(F(s)-f(s))$ is $2e^\gamma$
times the Dickman function at $s-1$, by the delay equations,
so has factorial decay by its integral recursion.
This step avoids assuming that an upper weight times a
lower weight automatically gives a lower bound.

Finally send the exponent partition mesh and $\delta$ to zero.
The upper small-prime factor tends to one relative to its
local product. Main terms on a small interval can be bracketed
at the endpoints by monotonicity of the sieve bounds or by
using the extreme cutoffs for the remaining primes. The
Rosser estimates are uniform on the compact parameter ranges
in use. This proves (5) and justifies the direct upper
sieves in Section 2.

## 4. A family of dependent lower bounds

Use [the product densities](ROUGH_CHANGES.md#3-which-products-must-be-subtracted)
$$
 h_1(s)=1\ (s\ge1),\qquad
 h_j(s)=\int_{j-1}^{s-1}h_{j-1}(v)\frac{dv}{v}\ (s\ge j),
 \qquad h_j(s)=0\ (s<j).
$$
For $3\le j\le5$ and $4\le s\le6$ we have
$$
                       D_j(s)\le \frac{10}{3}h_j(s)+o(1).      \tag{10}
$$
This is where having at least three factors helps. The
smallest factor of $m$ lies between $X^{1/6}$ and $X^{1/3}$.
Switch to sieving $m-2$ on the product sequence, using this
factor as the short variable in
[the convolution upper bound](HIT_SPLITS.md#2-why-the-short-factor-matters).

More explicitly, discard $m<X/L^{20}$ and cover the
ordered exponent region by boxes of multiplicative ratio
$1+\eta$. The first coefficient is the prime indicator in
the smallest interval, the second counts ordered products of
the remaining factors within their respective intervals. It
has multiplicity at most $j!$. Enlarging boxes across ties
costs $o(X/L)$ in the unsieved mass since the logarithmic
simplex has no mass on a tie. Repetitions cost
$O(X^{1-1/s})$. Enlarging the upper product endpoint to
$(1+\eta)^j X$ changes the limiting mass by $O(\eta)X/L$.
The number of boxes is polylogarithmic for fixed $\eta$.

On each box use the upper sieve with fixed residue $2$,
level $X^{3/5-100\delta}$ and cutoff the square root of
that level. Every prime being counted exceeds this cutoff.
The placements of Proposition 5.2 and the separation
described above apply directly to these two variables,
with Proposition 4.4 at the box scale. For a product $m$
the principal term can use the full mass because
$\sum_{d\le X,\,(d,m)>1}1/\varphi(d)\ll L^{O(1)}X^{-1/6}$.
The level parameter is 2, so $F(2)=e^\gamma$ gives $10/3$
as $\delta,\eta$ tend to zero. This proves (10).
No use is made of such a short factor for balanced semiprimes.

For any $0\le t\le1$ and $4\le s\le6$, (1), (6), (10) and
the nesting $D_j(s)\le D_j(6)$ give
$$
 \boxed{\quad \tau+A+tB\ \ge\
 M(s)-\frac{10}{3}\big(h_4(s)+h_5(s)+(1-t)h_3(s)\big)-o(1).\quad}
                                                               \tag{11}
$$
Only the fraction $1-t$ of the triple mass is charged at the
switched upper bound. The other fraction participates in
the same survival estimate as the semiprimes. For example,
the following outward bounds suffice for (2).

| $s$ | $M(s)$ above | $h_4+h_5$ below | $h_3$ below | $t$ | Lower bound in (11) |
|---|---:|---:|---:|---:|---:|
| 4.92 | 2.14246 | 0.012100 | 0.384180 | 0 | 0.8215 |
| 5.5 | 2.69441 | 0.039328 | 0.544633 | 0.25 | 1.2017 |
| 6 | 3.11585 | 0.075644 | 0.683699 | 0.5 | 1.7242 |
| 6 | 3.11585 | 0.075644 | 0.683699 | 1 | 2.8637 |

In particular the bounds for intermediate $t$ are available
without an assumption of independence or an asymptotic for
either count. For the [marked changes](ROUGH_CHANGES.md#6-an-unconditional-alternative-using-only-neighboring-counts)
the constant $c_6$ in (21) there can be replaced by $2.8637$.
The corresponding separation from the comparison mean below
$2.2932$ is now $0.5705$.

## 5. How far can divisor counts alone go?

The following test includes divisibility at a **single
specified modulus** almost as large as $X$, even when its
prime factors are prescribed. It concerns a set of labels
for the $m-2$ position. The factors of $m$ are always its
actual integer factors.

Fix $0\le r\le1$. For each large $X$ there exists a set
$\mathcal P_X\subset[1,X-2]$ satisfying all the following
properties simultaneously.

1. Its members have no prime divisor through
   $y=\exp((\log L)^2)$. No two members are at distance two.
2. For every fixed $\epsilon,R>0$ and all odd $d\le X^{1-\epsilon}$,
   $$
   \#\{n\in\mathcal P_X:d\mid n+2\}
    =\frac{\pi(X-2)}{\varphi(d)}\big(1+O_{\epsilon,R}(L^{-R})\big).
                                                               \tag{12}
   $$
3. With the prime condition at $m-2$ replaced by membership,
   the limits of $A$ and $B$ are
   $$
                    (1+r)\log5,\qquad(1-r)h_3(6).              \tag{13}
   $$

At $r=1$ the construction excludes even a label with $n+2$
an actual prime. It has $B_6\to2\log5>3.2187$.
At $r=3/4$ both counts have positive limiting size and
their sum exceeds $2.987$. This last example forbids twins
of labels but can have a label next to an actual prime.
We do not claim these artificial sets match the earlier
neighboring-pair or marked-change statistics.

### Constructing the labels

Let $\lambda(m)=(-1)^{\Omega(m)}$ be Liouville's function,
counting multiplicity. Put
$$
 U_y(n)=\prod_{p\le y}(1-1/p)^{-1}
           \mathbf1_{(n,\prod_{p\le y}p)=1},\qquad
 P(n)=\frac{\pi(X-2)}{X-2}\,U_y(n)(1+r\lambda(n+2)).
$$
The probabilities are $O(\log y/L)$. Apply the
[odd parity construction for the pair](NEIGHBOR_CORRELATIONS.md#forbidding-exactly-the-prescribed-configuration)
with independent thinning probability $4P(n)$ at eligible
sites. Each marginal is $P(n)$, and sites in any class
modulo 3 are independent since their distances cannot be two.

For the expectation in (12), put $m=dk$, $Y=X/d$.
The elementary local density for $dk-2$ to avoid the primes
through $y$ is
$\prod_{p\le y,\,p\nmid d}(1-1/p)$. Indeed all factors
shared with odd $d$ impose no condition. After multiplication
by the normalizing product in $U_y$ this gives
$d/\varphi(d)$ with relative error $O(L/y)$ from the
larger prime divisors of $d$.

The oscillating part has the extra factor
$\lambda(d)\lambda(k)$. We use the estimate
$$
 \sum_{q\le Y^{1/4}}\max_{(c,q)=1}
   \left|\sum_{\substack{k\le Y\\ k\equiv c\bmod q}}\lambda(k)\right|
       \ll_R Y/(\log Y)^R .                                   \tag{14}
$$
For clarity, [Granville and Shao, Theorem 1.1(b)](https://arxiv.org/pdf/1706.05710#page=2)
applies to the completely multiplicative function $\lambda$.
On primes it is $-1$, so ordinary Bombieri–Vinogradov supplies
the prime hypothesis. Siegel–Walfisz follows from the
corresponding Möbius estimate by
$\lambda(n)=\sum_{b^2\mid n}\mu(n/b^2)$, truncating $b$
at a sufficiently large logarithmic power. For moduli
larger than the desired logarithmic saving use the trivial
progression bound. To remove the coprime main term from that
theorem, convolve $\lambda$ with the coefficients of
$\prod_{p\mid q}(1+p^{-s})$. These coefficients are supported
on squarefree divisors of $q$ and cancel the Euler factors
at $p\mid q$. Use the ordinary Liouville sum estimate at
$Y/b\ge Y^{3/4}$, then
$\sum_{b\mid q}1/b\ll\log(2q)$ and
$\sum_{q\le Y}1/\varphi(q)\ll\log Y$. This proves (14).

One detail at 2 matters. Since $d$ is odd, $dk-2$ must be
odd, so $k$ must be odd. In inclusion–exclusion use this
condition from the start. For a squarefree product $q$ of
odd primes through $y$ coprime to $d$, the simultaneous
requirements $k$ odd and $dk\equiv2\bmod q$ give **one
reduced class modulo $2q$**. Thus (14) applies.
Use the two Bonferroni bounds at consecutive orders near
$\lceil\log L\rceil$ on the nonnegative weight
$1+r\lambda(d)\lambda(k)$. All moduli are $X^{o(1)}$,
hence below $Y^{1/4}$ for fixed $\epsilon$. The total
rounding errors are $X^{o(1)}$. The gap of the unweighted
main terms at order $j$ is at most
$Y(\sum_{p\le y}1/p)^j/j!$, smaller than $Y/L^R$ for every
fixed $R$. Each modulus occurs at most once in each expansion.
Restoring the normalizing factors proves (12) in expectation,
including the harmless endpoint corrections.

For (13), on the two product sets $\lambda(m)$ is exactly
$+1$ and $-1$, respectively. The average of $U_y(m-2)$
on either set tends to $S$. To check this, use
[the product distribution bound (8)](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
and the same two Bonferroni orders. At 2 all products
are odd. At each odd prime through $y$ exactly one of
the $p-1$ unit classes is removed. Thus the product is
$2\prod_{2<p\le y}(1-1/(p-1)^2)$. As in the previous note
the cost of removing repetitions over all these moduli is
$X^{1-1/6+o(1)}$. Multiplication by the marginal and
normalization give (13).

Finally, for each divisor test split the random count into
three sums modulo 3, with independence within each class. Hoeffding's
inequality with error $(X/d)^{2/3}$ per class and a union
bound give simultaneous concentration for all $X/d\ge
\exp(\sqrt L)$ with probability tending to one. The same
argument with error $X^{2/3}$ covers the two product counts.
This single choice works for every fixed $\epsilon,R$ in
the asymptotic statement.

## 6. A remaining sum supported on two composites

There is a way to ask for the missing cancellation without
counting any starts with a prime on either side. Use
$\mathcal H_6$ of the previous note, the actual union of
the two product sets before imposing the prime test.
For any fixed $0<\epsilon<1/2$ let $D=X^{1/2-\epsilon}$
and define
$$
 \mathcal E_X(D)=\frac{L}{SX}
   \sum_{\substack{de+2\in\mathcal H_6\\ d>D,\ e\ge2}}
                         \mu(d)\log e .
$$
Then
$$
 \boxed{\quad A+B=h_2(6)+h_3(6)+\mathcal E_X(D)+o(1).\quad}     \tag{15}
$$
In particular all factorizations here retain $de+2$ as a
product of **exactly two or three primes**. Both $de$ and
$de+2$ are composite. The single coefficient $\mu(d)$
keeps the signs across both families.

To prove this, use the von Mangoldt function at $m-2$ with
normalization $L/(SX)$. Proper powers cost $o(1)$ and the log
replacement on primes costs $o(1)$ by (7), discarding
$m<X/L^{10}$. Expand
$\Lambda(n)=\sum_{d\mid n}\mu(d)\log(n/d)$. The term $d=n$
is zero. For $d\le D$ use the product progression estimate
[(8) of the previous note](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
in the class $2\bmod d$ for odd $d$. Even $d$ are impossible.
The estimate is uniform for a moving upper endpoint of the
product by the same Perron argument, so partial summation
allows the weight $\log(m-2)$. In using ordered products,
terms with repetitions in the summed divisor expression
cost $O(X^{5/6+o(1)})$ before normalization by the divisor
bound. Hence the small-divisor contribution equals
$$
 \frac L{SX}\sum_{m\in\mathcal H_6}
 \sum_{\substack{d\le D\\2\nmid d}}
      \frac{\mu(d)}{\varphi(d)}(\log(m-2)-\log d)+o(1).
$$
The Dirichlet series of the latter coefficients is
$$
 \prod_{p>2}\left(1-\frac{p^{-s}}{p-1}\right)
   =\frac{J(s)}{\zeta(1+s)},\qquad J(0)=S .
$$
Indeed the correction factor at 2 is
$(1-2^{-1-s})^{-1}$ and the other factors are
$(1-p^{-s}/(p-1))/(1-p^{-1-s})$. The correction series
converges absolutely with a power margin at zero.
By the prime number theorem with logarithmic savings for
the Möbius function and convolution with this series,
the sum of the coefficients through $D$ is $O_R(L^{-R})$
for every fixed $R$. Their sum weighted by $-\log d$ is
$S+o(1)$ by differentiation, with the tails controlled by
the same partial summation. The product densities now give
(15).

The certified upper bound $h_2(6)+h_3(6)<2.2932$ gives two
distinct targets for the **limsup** of $\mathcal E_X(D)$.

| Sufficient bound | Consequence |
|---:|---|
| $0.5097$ | $\limsup B_6<2.8029$, the original target |
| $0.5705$ | $\liminf\tau>0$ using (2) |

For infinitely many twins alone, the second test can use a
liminf instead. The unconditional upper estimate (7) only
gives $\limsup\mathcal E_X(D)<1.2482$ using the lower
density bounds below. Thus the remaining sum needs a
one-sided improvement. Its divisors all exceed the level
used to derive the main term. In particular (12) is a
warning against replacing this signed sum by another
estimate for the divisors of $m$ alone.

The [signed Möbius tail calculation](MOBIUS_TAIL.md#2-cancellation-with-a-specified-divisor)
proves cancellation with an extra divisor mark on $de$.
It also gives two different restrictions on the remaining
sum and refines the numerical enclosure to $1.24799$.
A [second Buchstab subtraction](ACTIVE_PAIRS.md#6-a-numerical-improvement)
then improves (7) to $3.53933+o(1)$ and the bound on the signed
sum to $1.24622$. The [wider integration ranges](ADAPTIVE_BUDGET.md#7-widening-the-second-buchstab-integral)
then give $3.52686$ and $1.23375$ respectively.
A [third subtraction](OVERLAPPING_PRODUCTS.md#6-a-third-buchstab-subtraction)
improves these to $3.51162$ and $1.21851$. The
[comparison of the two complete lists](OVERLAPPING_PRODUCTS.md#5-a-limitation-of-estimates-for-unions-of-marked-products)
explains a limitation of applying the linear sieve to overlapping
divisor products on the composite neighbors.

## 7. Verification

[JointCounts.lean](BitstringSieve/JointCounts.lean) checks
19 finite lemmas, including least-factor partition, the
residual level, short factor, interpolation, rational
thresholds and the parity contrast. Its upper-budget
lemma uses the coarser constant $3.546$.
[Independent checks](checks/test_joint_counts.py) use
outward integer arithmetic. For (7) they take a right sum
for the increasing upper integrand and a lower sum for the
subtraction, bounding its numerator and each denominator
factor separately. The resulting upper enclosure is less
than $3.541123$. The checks also enclose the densities by
the monotone recurrence on a mesh of width $10^{-5}$.
The divisor expansion in (15) is checked with exact prime
exponent vectors, including the exclusion of $e=1$.
In particular $h_2(6)>1.6094$ and $h_3(6)>0.6836$.
The analytic estimates, probabilistic construction and
limiting arguments are outside Lean.
