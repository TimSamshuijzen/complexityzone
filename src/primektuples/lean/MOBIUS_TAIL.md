# Cancellation in the signed Möbius tail

We study [equation (15) of the joint count calculation](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites).
The target $\limsup\mathcal E_X(D)\le0.5705$ remains open.
There are three unconditional results here.

* The original sum with an extra divisor $s>1$ prescribed on
  $de$ cancels. The errors can be summed in **absolute value
  over the marks**. With $D=X^{1/4}$ the mark can run almost
  to $X^{1/4}$.
* Two close cutoffs give a signed product. For an upper bound
  we can keep only integers $de$ with more than
  $0.37\log\log X$ distinct prime factors and a squarefree
  divisor in a specified narrow interval. There is also an
  integer version requiring two such divisors of equal sign.
* A different weighting confines the calculation to
  $de$ with **no prime factor through $X^{1/221}$**, with
  limiting error below $10^{-6}$. The resulting signed
  weight has bounded absolute mass on the normalized scale.

The second and third conclusions are alternatives. In
particular, the two restrictions on the number and size
of the prime factors cannot be imposed together. Section 7
records a small numerical tightening of the old upper bound.
It comes from the earlier sieve integrals, independently of
the new cancellations.

The [active prime calculation](ACTIVE_PAIRS.md) continues the
third approach with the factors of both composites. It removes
all positive terms with at most three active factors from an
upper bound. A separate improvement of the sieve integral
lowers the bound in (17) to $1.24622$.

## 1. Normalization

Write $L=\log X$, $S=2C_2$, $n=de$, $m=n+2$, and
$$
 \langle G\rangle=\frac{L^2}{SX}
                \sum_{n+2\in\mathcal H_6}G(n),\qquad
 H=h_2(6)+h_3(6).
$$
Here $\mathcal H_6$ consists of squarefree $m\in[\sqrt X,X]$
having exactly two or three prime factors all above $X^{1/6}$.
The densities $h_j$ are the
[prime product integrals](ROUGH_CHANGES.md#3-which-products-must-be-subtracted).
Use $P$ for the prime indicator, $C=1-P$ for the composite
indicator on these starts, and $\mu$ for the Möbius function.
Thus $\langle P\rangle=B_6$. Define
$$
 \begin{aligned}
 F_D(n)&=\sum_{\substack{d\mid n\\d\le D}}\mu(d)(1-\log d/L),&
 M_D(n)&=\sum_{\substack{d\mid n\\d\le D}}\mu(d),\\
 T_D(n)&=\frac1L\sum_{\substack{de=n\\d>D}}\mu(d)\log e .
 \end{aligned}                                                  \tag{1}
$$
The original signed sum is $\langle T_D\rangle$.
For any fixed $0<t<1/2$, $D=X^t$, the earlier result gives
$$
 \mathcal E_X(D)=B_6-H+o(1).
                                                               \tag{2}
$$
This independence of $t$ is for the full sum. When proving a
statement about its marked parts we specify the cutoff again.

## 2. Cancellation with a specified divisor

Fix $\beta>0$ small and put $Y=\exp(L^\beta)$. Let
$D=X^t$, $t$ in a fixed compact subset of $(0,1/2)$.
Suppose
$$
       R\le D/Y,\qquad DR\le X^{1/2-\delta}
                                                               \tag{3}
$$
with fixed $\delta>0$. For every fixed $A,j>0$ and each
$G=T_D,F_D,M_D$ we have
$$
 \boxed{\quad \sum_{1<s\le R}\tau_0(s)^j
             |\langle\mathbf1_{s\mid n}G(n)\rangle|
                 \ll_{A,j,\delta,\beta} L^{-A} .\quad}          \tag{4}
$$
Here $\tau_0$ is the divisor function. The implied constant
may also depend on the compact interval. At $s=1$ the
corresponding means for $F_D,M_D$ are $H+o(1)$ and
$O_A(L^{-A})$. Estimates (3) and (4) also hold for
$D=X^{t+o(1)}$ within that compact range.

### Reduction to a harmonic sum

For odd $r$ write $g(r)=1/\varphi(r)$, and set it to zero
for even $r$. Use
[the product distribution estimate (8)](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
on $m\equiv2\bmod [s,d]$, where brackets denote least common
multiple. All moduli are at most $DR$, and the even ones
give no starts. There are at most $\tau_0(q)^2$ ways to
obtain $q=[s,d]$. Arbitrary fixed extra divisor powers are
allowed in that estimate. Indeed the discrepancy at $q$
is trivially $O((X/q)L^{O(1)})$ for these moduli. Apply
Cauchy–Schwarz with one copy of the absolute discrepancy
sum and the other estimated trivially with twice the
divisor power. The loss is polylogarithmic by the Euler
product for divisor moments. As in the original (15),
one removes repetitions in the summed expression by
the divisor bound and can insert $\log n$ by partial
summation with a moving product endpoint.

This reduces the two short sums to
$$
      \sum_{d\le D}\mu(d)g([s,d])(\log d)^i,\qquad i=0,1 .
                                                               \tag{5}
$$
For $T_D$ use the exact identity
$$
 T_D(n)=\Lambda(n)/L-F_D(n)+(1-\log n/L)M_D(n).
$$
When $s>1$ divides $n$ here, $n>s$ so $\Lambda$ is supported
only on proper powers. Even with the summed divisor powers
their contribution is $X^{-1/2+o(1)}$ in our normalization.

### The extra zero at a marked prime

For odd $s$ the series in (5), before truncation and
differentiation, factors for $\Re z>0$ as
$$
 \sum_d\frac{\mu(d)g([s,d])}{d^z}
 =g(s)\prod_{p\mid s}(1-p^{-z})
      \prod_{p\nmid 2s}\left(1-\frac{p^{-z}}{p-1}\right).
                                                               \tag{6}
$$
The last product has a simple zero at zero. Each prime
dividing $s$ supplies one more zero. In particular the
first derivative also vanishes when $s>1$.

Here are uniform truncation details. Write the last product
as $J_s(z)/\zeta(1+z)$. In $J_s$ the factors for $p\mid 2s$
are $(1-p^{-1-z})^{-1}$ and the others have numerator
$1-p^{-z}/(p-1)$ over the same denominator. If $j_s$ is
its coefficient sequence, at $\sigma=1/\log L$ we have
$$
 \sum_k |j_s(k)| k^\sigma\ll L^{O(1)}
$$
uniformly for $s\le X$. Indeed the unexceptional corrections
are $1+O(p^{-2+\sigma})$ in absolute series norm. For primes
dividing $2s$ through $L^2$ use $p^\sigma\le e^2$ and
Mertens, treating the first few factors separately. There
are $O(L)$ prime divisors above $L^2$, each costing
$1+O(L^{-2+2\sigma})$.

After expanding the finite product in (6) the remaining
cutoffs are $D/b$ for $b\mid\operatorname{rad}(s)$, all
at least $Y$. For $k>\sqrt Y$ the preceding absolute
bound saves every log power, even with one log weight,
by Rankin's trick. For $k\le\sqrt Y$ use
$$
 \sum_{v\le Z}\mu(v)/v\ll_A L^{-A},\qquad
 \sum_{v\le Z}-\mu(v)\log v/v=1+O_A(L^{-A})
           \qquad(\sqrt Y\le Z\le X)
$$
by the classical prime number theorem with its zero-free
region and partial summation. The error in (5) after
replacing the series by its value or derivative is therefore
$O_A(g(s)\tau_0(s)L^{-A})$. This is summable with the
stated losses. At $s=1$ the negative derivative is
$J_1(0)=S$. Together with $|\mathcal H_6|\sim HX/L$
this proves (4) and the two unmarked means.

## 3. Two nearby cutoffs

For concreteness use
$$
 D=X^{6/25},\qquad W=\exp(L^{1/500}),\qquad U=D/W,\qquad
 y=\exp(L^{1/1000}).
$$
The separation can be subpolynomial because of (6).
Let $G_D,G_U$ be either the two $F$ weights or the two
$M$ weights from (1). Expand the second divisor sum and
apply (4) with $\beta=1/600$. This gives
$\langle G_D G_U\rangle=\langle G_D\rangle+O_A(L^{-A})$.
More generally we may prescribe another divisor $b>1$
through $\exp(2L^{1/1000}(\log L)^2)$ at the same time.
Indeed the new mark is $[b,s]\le bU\le D/Y$, and
$D bU\le X^{0.49}$. The multiplicities again cost only
fixed divisor powers. None of the new marks is 1.

Consequently one may require $n$ to have no prime
factor through $y$. For the signed weight, truncate
inclusion–exclusion at $J=\lceil(\log L)^2\rceil$.
The absolute pointwise error in the indicator is at most
$\binom{\omega_y(n)}{J+1}$, where $\omega_y$ counts the
distinct prime factors through $y$. Its second moment over
all integers through $X$ is $O_A(X/L^A)$ for each $A$.
Indeed bound the square by $4^{\omega_y(n)}$ on
$\omega_y(n)>J$, then use $2^{-J}8^{\omega_y(n)}$ and
expand the latter in squarefree divisors. Its mean is
bounded by $\prod_{p\le y}(1+7/p)=L^{O(1)}$.
Cauchy–Schwarz against the divisor moments of $G_DG_U$
absorbs this error. The remaining nonsquarefree $n$ are
also negligible by Cauchy–Schwarz, since some $p>y$
has $p^2\mid n$ and there are $O(X/y)$ such integers.

Let $R(n)$ be the indicator of squarefree $n$ with no
prime factor through $y$. On primes in this sample both
cutoffs are one. Subtracting these starts gives
$$
 \boxed{\begin{aligned}
 \mathcal E_X(D)&=-\langle C R F_D F_U\rangle+o(1),\\
 B_6&=-\langle C R M_D M_U\rangle+O_A(L^{-A}).
 \end{aligned}}                                                \tag{7}
$$
The first line uses (2), and so applies to the original
tail at any fixed allowed exponent up to $o(1)$. The
product change is made on the sum. There is no claim of
an identity at each composite.

## 4. A restriction on the positive part

Let $K=(37/100)\log L$, and let $\omega(n)$ count distinct
prime divisors. Define
$$
 J(n)=\#\{d\mid n:U<d\le D,\ \mu(d)\ne0\}.
$$
For either weight $G$,
$$
 4\max(0,-G_D(n)G_U(n))\le (G_D(n)-G_U(n))^2\le J(n)^2 .
                                                               \tag{8}
$$
This uses the actual interval for the difference and the
unit bound for each coefficient. For $M$ an opposite sign
requires a jump of at least two, hence **two distinct divisors
of equal Möbius sign** in this interval. If their gcd is $g$
they are $gu,gv$ with $u,v$ coprime and $1/W<u/v<W$.

We prove the second-moment bound
$$
             \left\langle \mathbf1_{\omega(n)\le K} J(n)^2
                  \right\rangle \ll L^{-0.002}.                \tag{9}
$$
In particular, put $\mathcal B=\{n:\omega(n)>K,\ J(n)>0\}$.
Let $\mathcal B'$ impose the additional two-divisor
condition for $M$. The following upper bounds keep
**both signs** on the remaining sets.
$$
 \begin{aligned}
 \mathcal E_X(D)&\le
   -\langle C R\mathbf1_{\mathcal B} F_D F_U\rangle+o(1),\\
 B_6&\le
   -\langle C R\mathbf1_{\mathcal B'} M_D M_U\rangle+o(1).
 \end{aligned}                                                 \tag{10}
$$
One may instead retain the negative terms outside these
sets too. They can be substantial. No separate boundedness
of the positive and negative masses in (7) is assumed.
In particular a shortage of twins would force the signed
quantity on the right of the first line to be at least
$2.8637-H-o(1)$, by the [joint lower bound](JOINT_COUNTS.md#1-keeping-both-counts).

### Proof of (9)

Take $z=0.185$, $\beta_0=1/500$. For odd squarefree
$r\le D^2$ we first bound
$$
 \sum_{\substack{n+2\in\mathcal H_6\\r\mid n}}
         z^{\omega(n)}
 \ll \frac Xr z^{\omega(r)} L^{-2+z+o(1)}
                                                               \tag{11}
$$
uniformly. Write $n=rk$. Outside primes dividing $2r$
sieve $rk+2$ at primes through $X^{1/100}$, and independently
at each such prime also sieve $k$ with probability $1-z$.
The expected survivor indicator majorizes the remaining
weight $z^{\omega(n)-\omega(r)}$ on our sample.
The two residues are distinct. For every choice of sieve
the Selberg upper bound is at most a constant times $X/r$
times its density product, plus $O(X^{1/5+o(1)})$.
Indeed take divisors through $X^{1/10}$ in
[the finite sieve calculation](ROUGH_CHANGES.md#4-the-actual-summands-of-the-centered-difference).
The mean log divisor before truncation is at most
$(0.02+o(1))L$. The error is negligible since $X/r\ge X^{0.52}$
and $z^{\omega(r)}=X^{-o(1)}$. Taking expectations in the
local product gives factors $1-(2-z)/p$. Omitting primes
dividing $2r$ costs $L^{o(1)}$, by Mertens up to $L^2$
and the elementary bound for the larger divisors of $r$.
This proves (11).

Expand the ordered pairs in $J^2$ as $gu,gv$.
Here $g,u,v$ are pairwise coprime and squarefree, and
$r=guv$ is their least common multiple. In (11) use
$\mathbf1_{\omega(n)\le K}\le z^{-K}z^{\omega(n)}$.
Retain $\omega(r)\le K$ since otherwise the original
restricted count is zero. It remains to estimate
$$
 \sum_{\substack{U<gu,gv\le D\\\omega(guv)\le K}}^{*}
       \frac{z^{\omega(g)+\omega(u)+\omega(v)}}{guv}.
                                                               \tag{12}
$$
The star denotes the preceding support. For upper estimates
we may drop coprimality after separating the weights. We
retain squarefreeness and at most $K$ prime factors on each
variable. Write $b(j)=z^{\omega(j)}/j$ on this support,
zero otherwise. We use
$$
 \sum_{j\le e^h} b(j)\ll(1+h)^z,\qquad
 \sum_{e^h/W<j\le e^h} b(j)
          \ll K\log W\,h^{z-1}\qquad(h\ge 2\log W).
                                                               \tag{13}
$$
The first follows from the Euler product. In the second,
select a largest prime of $j$, of log at least $h/(2K)$.
With the remaining product fixed its log lies in an
interval of length $\log W$. By summing the elementary
prime upper bound on dyadic blocks the reciprocal prime
mass is $O(K\log W/h)$. Apply the first bound to the
remaining product. The same proof allows intervals of
twice the width with $h\ge4\log W$.

If $g\le\sqrt D$, use the second bound twice with
$h=\log(D/g)\asymp L$ and sum $g$ by the first. This costs
$L^{3z-2+2\beta_0+o(1)}$. If $g>\sqrt D$, fix $u,v$,
necessarily $u,v\le\sqrt D$ and $|\log u-\log v|\le\log W$.
The sum over $g$ costs $L^{z-1+\beta_0+o(1)}$.
The sum over the close $u,v$ costs only
$L^{2z\beta_0+o(1)}$. Indeed for both logs $O(\log W)$
use the first bound. On a dyadic scale $h$ for the larger
log above $4\log W$ use the first bound for its variable
and the second for the other. The result is
$O(K\log W\,h^{2z-1})$, summable from the bottom scale
since $2z<1$.

After normalization (11) costs an additional
$L^{z+0.37\log(1/z)+o(1)}$. Both resulting exponents are
strictly below $-0.002$ since $\log(1/z)<1.688$.
This proves (9), including the repeated-divisor diagonal.

## 5. A bounded alternative on integers with no small factors

For an estimate of bounded absolute mass use a different
divisor weight. Put
$$
 f(t)=20(6/25-t)_+-19(1/5-t)_+,\qquad
 V(n)=\sum_{d\mid n}\mu(d)f(\log d/L).
$$
Here $x_+=\max(x,0)$. Thus $f(t)=1-t$ through $1/5$,
then it drops linearly to zero at $6/25$.
The main term and second moment are
$$
 \langle V\rangle=H+o(1),\qquad
 \langle V^2\rangle=(81/5)H+o(1).                              \tag{14}
$$
Also (4) holds for $V$ for $s\le X^{0.1995}$. Indeed
each of the two truncated logs has a power margin over
the mark and their slopes at zero combine to $-1$.
This proves the first assertion by (5)–(6).

### Second moment

Let $V_a$ use $(a-t)_+$ in place of $f$. For
$a,b\in\{1/5,6/25\}$ one has
$\langle V_a V_b\rangle=H\min(a,b)+o(1)$.
Apply the product distribution estimate at moduli through
$X^{12/25}$ as in Section 2. The required local quadratic
form on odd squarefree divisors is
$$
 \sum_{d,e} w_a(d)w_b(e)g([d,e]),\qquad
 w_a(d)=\mu(d)\log_+(X^a/d).
$$
Here $\log_+ x=\max(\log x,0)$. Its prefactor in the
normalized mean is $(H+o(1))/(SL)$.
Use $g([d,e])=g(d)g(e)/g((d,e))$ and expand the reciprocal
at the common primes. The form becomes
$$
  \sum_{r\le X^{\min(a,b)}} h(r) T_r(X^a/r) T_r(X^b/r),
  \quad h(r)=\prod_{p\mid r} g(p)(1-g(p)),\qquad
  T_r(Z)=\sum_{\substack{k\le Z\\ (k,2r)=1}}
            \mu(k)g(k)\log(Z/k)
$$
over odd squarefree $r$. By the coprime series in (6),
$T_r(Z)=J_r(0)+O_A(L^{-A})$ for $Z\ge\exp(\sqrt L)$,
where $J_r(0)=S\prod_{p\mid r}(1-g(p))^{-1}$.
For smaller $Z$ the bound $T_r(Z)\ll L^{o(1)}$ suffices.
Indeed $\sum_{v\le t}\mu(v)\log(t/v)/v$ is uniformly
bounded by the prime number theorem, and the absolute
coefficient sum for $J_r$ at zero is at most a constant
times $r/\varphi(r)\ll\log L$.

The end strip where either argument is small costs
$O(L^{1/2+o(1)})$ since $h(r)\le g(r)\ll(\log L)/r$.
For the full main term use
$$
 h(r)J_r(0)^2=S^2\prod_{p\mid r}\frac1{p-2}.
$$
The last product on odd squarefree integers has partial
sum $(\log Z)/S+O(1)$ through $Z$. Its series divided
by $\zeta(1+s)$ converges absolutely with a power margin,
with value $1/S$ at zero by the Euler factors. This proves
the mixed moment. Combining the three moments gives
$20^2(6/25)-(2\cdot20\cdot19-19^2)/5=81/5$, proving (14).

## 6. Removing the small prime factors

Put $Z=X^{1/221}$ and let $I(n)$ be the indicator that
$n$ has no prime factor through $Z$. Define
$$
             Q_X=-\langle C I V\rangle .
$$
We claim
$$
       \boxed{\quad\limsup|\mathcal E_X(D)-Q_X|<10^{-6}.\quad}    \tag{15}
$$
This differs from the method of Section 4. In (15) the remaining
$n$ have at most 220 factors with multiplicity. There is no
requirement that $n$ have a divisor in the narrow band.
In particular
$$
                   \limsup Q_X\le0.570499
       \quad\Longrightarrow\quad\limsup\mathcal E_X(D)<0.5705 .
$$
By (14) and a one-dimensional upper sieve on the product
sequence, $\langle I |V|\rangle=O(1)$. The proof below also
gives that upper sieve bound.

### A polynomial supported on short divisors

Divide the odd primes up to $Z$ into intervals
$(Z^{2^{-j-1}},Z^{2^{-j}}]$, $j\ge0$, stopping before
the lower endpoint would fall below $\exp(\sqrt L)$.
Treat all leftover primes as a single final group.
For a regular group use even order $k_j=20+2j$ and for
the final group use $2\lceil(\log L)^2\rceil$.
If $N_j$ counts the distinct prime divisors of $n$ in
a group, use
$$
 U_j=\sum_{i=0}^{k_j}(-1)^i\binom{N_j}{i},\qquad
 D_j=\binom{N_j}{k_j+1},\qquad U_*=\prod_j U_j .
$$
Then $U_j=1$ at $N_j=0$ and otherwise equals
$\binom{N_j-1}{k_j}$. Bonferroni and telescoping give
$$
  U_*-\sum_j D_j\prod_{i\ne j}U_i\le I\le U_*,\qquad
                 (U_*-I)^2\le U_*^2-I .                       \tag{16}
$$
Here $n$ is odd because $m$ is odd.
The largest divisor in $U_*$ has exponent at most
$$
 \frac1{221}\sum_{j\ge0}(20+2j)2^{-j}+o(1)
      =44/221+o(1)<0.1995 .
$$
Thus $\langle U_* V\rangle=H+o(1)$ by (4) and (14).
All divisors in $U_*^2$ or the lower polynomial in (16)
lie below $X^{0.41}$. In the latter polynomial just one
group gains a single extra prime. The coefficients after
taking least common multiples are bounded by a fixed
divisor power times a log factor. The product distribution
estimate therefore evaluates these averages by replacing
prime divisibility events with independent Bernoulli
variables of probabilities $g(p)=1/(p-1)$, times
$\langle1\rangle$, with additive error $O_A(L^{-A})$.
This replacement is made on polynomials with the displayed
support. We use both inequalities in (16) for $I$.

### Error budget

In this independent model let $P_j$ be the probability
of no hit in group $j$. For regular groups
$\lambda_j=\sum g(p)<0.7$ and $P_j>0.4$ for large $X$,
uniformly by Mertens. For order $k=k_j$ the excess in
the second moment of $U_j$ above $P_j$ is at most
$$
 E_k=\sum_{s\ge0}\binom{k+s}{k}^{\!2}
               \frac{0.7^{k+1+s}}{(k+1+s)!}.
$$
Indeed, the probability of exactly $i$ hits is bounded
by the expected number of $i$-subsets of hits, at most
$\lambda_j^i/i!$. The same $E_k$ bounds the mean of $D_j$.
Since $\binom{k+s}{k}\le(5/4)^{k+s}4^s$, the resulting
majorant has successive ratio at most $17.5/(k+2)<4/5$.
Thus
$$
 E_k\le 5(25/16)^k\frac{0.7^{k+1}}{(k+1)!}.
$$
The right side is below $4.2\cdot10^{-19}$ at $k=20$ and
drops by a factor at least 20 for each unit increment.
For the final group the sum of probabilities is $O(\log L)$.
The same series with this sum in place of $0.7$ is smaller
than any inverse power of $L$, even divided by the final
$P_j\gg L^{-1/2}$, by factorial decay.

Let $b$ be the sum over groups of these error bounds
divided by $P_j$. Then $3b<10^{-17}$ for all sufficiently
large $X$. Relative to $\prod P_j$, the upper second
moment is at most $\exp(b)$, and the lower polynomial
for $I$ has mean at least $1-b$ by independence and
$\mathbb E U_j\ge P_j$. Since $\exp(b)-1+b\le3b$ here,
using $\prod P_j\sim 221 S e^{-\gamma}/L$ gives
$$
 \limsup\langle(U_*-I)^2\rangle
                \le 10^{-17}\cdot221 H e^{-\gamma}.
$$
By Cauchy–Schwarz and (14) the resulting absolute error
in $\langle I V\rangle$ is at most
$H\sqrt{(81/5)\,221\cdot10^{-17}}+o(1)<10^{-6}$.
Every prime $n$ in the sample has $I(n)V(n)=1$.
Subtract those prime starts and apply (2) to prove (15).

### Which composites can supply positive weight?

Only distinct prime factors $p\le X^{6/25}$ enter $V$.
With no such factor the contribution to $Q_X$ is negative.
With just one the weight is $f(\log p/L)-1\le0$.
With two or more, if the product of **all** those distinct
primes is at most $X^{1/5}$, the weight vanishes. All subset
products are in the linear part of $f$, so the alternating
sum of the constant and of each individual logarithm is zero.
In particular the positive part requires at least two active
primes whose combined product over the active set exceeds
$X^{1/5}$. Apart from negligible repeated factors, there must
be at least three primes in $n$ since $2\cdot6/25<1/2$.

## 7. Numerical status and verification

The [upper integral (7)](JOINT_COUNTS.md#upper-bound-from-the-three-largest-factors)
at 160,000 subdivisions gives $N_6<3.5411+o(1)$. The
same monotone lower sums for $h_2(6),h_3(6)$ on a mesh
of width $1/500000$ give $H>2.29311$. Hence (2) gives
$$
               \limsup\mathcal E_X(D)<1.24799 .                 \tag{17}
$$
This improves the previous rounding of $1.2482$. It does
not supply the signed cancellation still required on the
sets in (10) or (15). In particular (9) removes a part
of the positive contribution after changing weights.
Treating all remaining terms by absolute values could
lose the cancellation that makes (7) bounded.

[MobiusTail.lean](BitstringSieve/MobiusTail.lean) checks
21 finite lemmas, including the mark expansion, removal of
prime starts, changes between cutoffs, the two-jump condition,
the numerical exponent implications and the ramp identities.
[Independent checks](checks/test_mobius_tail.py) cover
these calculations, the diagonalized local quadratic form,
the sieve polynomials and the outward numerical bounds.
The prime distribution, asymptotic estimates and numerical
quadratures are outside Lean.
