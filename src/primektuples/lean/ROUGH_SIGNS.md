# Opposite signs at two roughness cutoffs

There is a large signed effect even **before** the primes down to
$Y=\exp(\sqrt{\log X})$ are admitted. It happens when the log of
the least allowed prime is comparable with $\log(T/B)$, the
separation of the two Möbius cutoffs. The same weight changes
sign in the mean when we halve that minimum log.

The [previous lower bounds](LOW_POSITIVE.md) for positive and
negative mass on two members with many prime factors were both
of order at least $X/(\log X)^{8/5}$. We obtain **order at least
$X$ for each sign**, with a signed asymptotic on each of two
nested samples. We can also identify which divisor interval
produces the large negative part on these samples.

## 1. Statement

Use the [moving sharp cutoffs](LOW_POSITIVE.md#1-the-weight).
Thus $h>0$ is fixed and even, $X<n\le 2X$, $v,w$ are $n,n+h$
in either order, and
$$
 L=\log X,\quad W=X^{0.62},\quad \log T=L^{4/5},\quad
 \log(T/B)=L^{3/5},\quad k=\lfloor(\log L)/100\rfloor .
$$
High means more than $k$ distinct prime factors. Recall
$$
 \begin{aligned}
 C(m)&=\tfrac12\#\{xy=m:\ x,y\le W\},\\
 S_b(m)&=\sum_{d\mid m,\ d\le b}\mu(d),\qquad
 D(m)=\sum_{d\mid m,\ dW<m}\mu(d),\\
 E(m)&=\sum_{d\mid m,\ d\le T}(\mu*\mu)(d)C(m/d),\\
 K(m)&=(P(m)-D(m)+E(m))S_B(m),\\
 J(m)&=C(m)S_B(m)S_T(m).
 \end{aligned}
$$
$P$ is the prime indicator. The low-count replacement $H$ of
the preceding note equals $K$ on high members. For fixed $a>0$
write
$$
 Z_a=\exp(L^{3/5}/a),\qquad R_z(m)=\mathbf1_{P^-(m)>z},
 \qquad K_a(m)=R_{Z_a}(m)K(m)
$$
and similarly for $H_a,J_a$. The star still requires $vw$
squarefree with no prime through $Y$. Eventually $Y<Z_a<T$.

Define $f(x)=0$ for $x<0$, $f(x)=1$ on $[0,1]$ and continue
it continuously to the right by $xf'(x)=-2f(x-1)$ for $x>1$.
Set
$$
  R(a)=\int_0^\infty f(x)f(x+a)\,dx,\qquad
  d_a=\frac{0.24\,e^{-4\gamma}}{2}\,a^3 R(a).
$$
Here $\gamma$ is Euler's constant. Then
$$
           R(1)\ge1/4,\qquad R(2)\le-1/24 .                     \tag{1}
$$
In particular $Z_1=T/B$ and $Z_2=\sqrt{T/B}$ give opposite signs.

For any fixed $a,b>0$,
$$
 \boxed{\quad
   \sum_{\substack{*\\v,w\ \mathrm{high}}} H_a(v)H_b(w)
            =\mathfrak S_h\,d_a d_b X+o(X).
 \quad}                                                         \tag{2}
$$
One can omit either high restriction, and independently use
$K$ or $J$ at either position instead of $H$. Here $\mathfrak S_h$
is the singular series for the gap.

Let $G=P$ or the [balanced triple](LOW_POSITIVE.md#4-both-signs-at-high-counts-against-a-balanced-triple)
$\mathcal A$, and let $g=1$ or $A_0$, respectively, so that
$\sum_v G(v)\sim g X/L$. In either orientation,
$$
 \boxed{\quad
   \sum_{\substack{*\\w\ \mathrm{high}}}G(v)H_a(w)
            =\mathfrak S_h\,g d_a X/L+o(X/L).
 \quad}                                                         \tag{3}
$$
Again one can drop the high restriction or use $K$ or $J$.

The error in replacing $H_a$ by $J_a$ here is small **in
absolute sum**, as made precise in Section 5. Consequently
on $Z_2$-rough high members the positive and negative masses
in (2) are each $\asymp_h X$, and those in (3) are each
$\asymp_h X/L$. On the larger original starred sample these
give lower bounds. They count weighted mass, with no such lower
bound asserted for the number of starts.

At these orders the signs are determined by $S_B S_T$. In
particular, under the $Z_2$ restriction the negative mass from
pairs with **neither** member having a divisor in $(B,T]$ is
$o(X)$, and the corresponding negative mass in (3) is $o(X/L)$.
The argument controls the error caused by the other interval
even when the two conditions occur together. It does not show
that the other interval is rarely hit.

The [full signed sum](LOW_POSITIVE.md#6-the-open-estimate)
is still needed at precision $o(X/L^2)$ to evaluate prime pairs.
The estimates in (2) and (3) do not have this precision.

## 2. A harmonic calculation on the small prime factors

Fix $a$, abbreviate $Z=Z_a$, $D_0=\log Z$ and put
$s=\log T/D_0=a L^{1/5}$. Write $V_z=\prod_{p\le z}(1-1/p)$.
For a squarefree $Z$-rough member $m$, write $m=u r$, with
$u$ the product of its primes through $T$. Then $R_T(r)=1$.
All sums over $u$ below, unless otherwise restricted, are over
the squarefree products of primes in $(Z,T]$, including $1$.
Use the weights
$$
 h_0(u)=\tau(u)/u,\quad M=\sum_u h_0(u)=
        \prod_{Z<p\le T}(1+2/p)\sim s^2,\quad
 g_0(u)=\prod_{p\mid u}\frac{2}{p+2}.
$$
The following estimates are central to the proof:
$$
 \begin{split}
 \sum_u h_0(u) S_B(u)S_T(u)&=e^{-2\gamma}s^3 R(a)+o(s^3),\\
 \sum_u h_0(u) \big(S_B(u)^2+S_T(u)^2\big)&\ll s^3 .            \tag{4}
 \end{split}
$$

### 2.1. Diagonal expansion

For $b_1,b_2$ equal to $B$ or $T$ we have exactly
$$
 \sum_u h_0(u)S_{b_1}(u)S_{b_2}(u)=
 M\sum_q \frac1{h_0(q)}
    \prod_{i=1}^2\left(
       \sum_{\substack{d\le b_i\\q\mid d}}\mu(d)g_0(d)\right),    \tag{5}
$$
where $q,d$ range over the same products as $u$. Indeed the
probability of $[d,e]\mid u$ under $h_0/M$ is $g_0([d,e])$.
This equals $g_0(d)g_0(e)\sum_{q\mid(d,e)}1/h_0(q)$ by
the local identity $1+1/h_0(p)=1/g_0(p)$.

Put $M_Z=\mu R_Z$ and define
$$
    m_Z(x)=\sum_{j\le \exp(D_0 x)}(M_Z*M_Z)(j)/j .
$$
After division by $M$, (5) equals
$$
 \sum_{q\le\min b_i}\frac{R_Z(q)\tau(q)}q\,
   m_Z\left(\frac{\log(b_1/q)}{D_0}\right)
   m_Z\left(\frac{\log(b_2/q)}{D_0}\right)
          +O_N(L^{-N})                                        \tag{6}
$$
for every fixed $N$. To see this write $d=qj$ in each sum.
Replace $g_0(d)$ by $h_0(d)$ with relative error $O(L/Z)$,
then use $\mu(j)\tau(j)=(\mu*\mu)(j)$ on squarefree $j$.
Dropping squarefree and within-copy coprimality conditions
costs a fixed log power times $\sum_{p>Z}p^{-2}$ by Euler
products with absolute coefficients. All factors are at most
$T$. No coprimality between the two independent $j$'s is needed.

### 2.2. The signed partial sums and their decay

Uniformly for $0\le x\le s$,
$$
                      m_Z(x)=f(x)+O_N(L^{-N}).                  \tag{7}
$$
For details, omit repeated primes as above. Write the answer
as an ordered sum over $j$ primes with coefficient $(-2)^j/j!$.
Restoring repeated primes to these ordered sums has the same
negligible cost. Replace the prime measure $1/p$ at $\log p/D_0$
on $(1,s]$ by $dy/y$. By the prime number theorem with the
classical error and partial summation, the discrepancy on every
interval is $O_N(L^{-N})$. With the other variables fixed, the
sum constraint gives just an interval. Telescoping costs at
most a constant times $\sum_{j\ge1} 2^j j(\log s+O(1))^{j-1}/j!$,
a fixed log power. Thus the continuous answer is
$$
 f(x)=\sum_{j\ge0}\frac{(-2)^j}{j!}
   \int_{\substack{y_i\ge1\\\sum y_i\le x}}\prod_i\frac{dy_i}{y_i}
                       \qquad (x\ge0).
$$
This has the claimed delay equation. In the derivative of
the $j$-fold integral, multiply by $x=\sum y_i$ on its upper
face. Each of the $j$ terms cancels one denominator and gives
the $(j-1)$-fold integral at $x-1$.

Here is a decay proof independent of (7). Define $\rho$ by
the same series with $-1$ instead of $-2$, zero at negative
arguments. Then $\rho=1$ on $[0,1]$, $x\rho'(x)=-\rho(x-1)$
for $x>1$, and $x\rho(x)=\int_{x-1}^x\rho(y)\,dy$ for $x>0$
by differentiation. The integral identity excludes a first
zero. Thus $\rho$ is positive, nonincreasing and
$\rho(x)\le 1/\lfloor x\rfloor!$. For additive convolution
on the half-line, $f=(\rho*\rho)'$. Indeed, each series
is the cumulative of a convolution exponential of the
measure $\mathbf1_{y\ge1}\,dy/y$ with the respective coefficient.
Multiplying two such exponentials for $-1$ gives the one for
$-2$ by the binomial theorem, with only finitely many terms on
each compact interval. Equivalently
$$
            f(x)=\rho(x)+\int_0^x\rho(y)\rho'(x-y)\,dy .
$$
This gives faster than exponential decay by splitting at $x/2$.
All the correlations and integrations by parts below converge.

### 2.3. The positive measure at the upper endpoint

For fixed $0\le c<d$, writing $b=B$ or $T$,
$$
 \sum_{c\le\log(b/q)/D_0<d}
        \frac{R_Z(q)\tau(q)}q
                 \sim e^{-2\gamma}s(d-c).                       \tag{8}
$$
Here are details to handle this short interval. Write $q=ij$,
both factors $Z$-rough. On intervals with lower endpoint
above $\exp(sD_0/5)$, the harmonic sum of $R_Z$ equals
$V_Z$ times the log length with error $O_N(L^{-N})$.
Expand through at most $\lfloor(\log L)^2\rfloor$ marker primes,
as in [the harmonic sum](INTEGER_MARKS.md#3-vanishing-of-the-separate-harmonic-models).
The marker length is $\exp(o(sD_0))$ and the reciprocal tail
is negligible by the factorial bound. This also gives
$\sum_{i\le U}R_Z(i)/i=V_Z\log U+o(s)$ for $\log U\sim sD_0/2$:
start the expansion above $\exp(D_0(\log L)^3)$ instead,
bounding the initial part by $O((\log L)^3)$ by the Euler
product over primes above $Z$.

Write $A=b e^{-dD_0}$ for the lower endpoint in (8).
For $i\le\sqrt A$ the inner $j$ sum gives $V_Z D_0(d-c)$
to the stated precision. Double this for the other orientation.
When both factors exceed $\sqrt A$ each lies within log length
$(d-c)D_0$ of that threshold and the contribution is $O(1)$.
This proves (8) since $V_Z D_0\to e^{-\gamma}$. Endpoint
conventions cost negligible errors here.

For unit intervals in the new variable up to $s/2$ the same
proof gives $O(s)$ uniformly (the lower endpoint for the long
factor still exceeds $\exp(sD_0/5)$). The total mass through
$T$ is $O(s^2)$ by Euler products. Therefore (7), the decay
of $f$ and (8) applied to (6), normalized by $s$, give the
limit $e^{-2\gamma}R(a)$ for $b_1=B,b_2=T$, and
$e^{-2\gamma}R(0)$ on either diagonal. Restore $M\sim s^2$
to obtain (4).

### 2.4. The two signs

Integrating the derivatives of $xf(x)^2$ and $xf(x)f(x+1)$
on the positive half-line gives respectively
$$
 R(0)=4R(1),\qquad R(1)=2R(2)+2\int_0^\infty
                                  \frac{x}{1+x} f(x)^2\,dx .
$$
In the second formula the term containing $xf'(x)$ gives
$-2R(2)$ after translation. There is no boundary term at one
since $f$ is continuous there. We have $R(0)\ge1$, and
$$
 f(x)^2\le\mathbf1_{0<x\le1/2}
                  +3\frac{x}{1+x} f(x)^2 \quad (x>0).
$$
Hence the last integral is at least $(R(0)-1/2)/3\ge R(0)/6$.
This proves (1), including $R(2)\le-R(0)/24$.

## 3. Counts with the complete small part fixed

We give details of the transfer from reciprocal sums, since
the large main term in (4) makes it important to retain both
roughness factors.

Take $N_0=\lfloor(\log L)^2\rfloor$. We may limit $u$ to products
of at most $N_0$ primes, hence to $u\le T^{N_0}=X^{o(1)}$.
Here and below $\simeq$ allows $O_N(X/L^N)$ for every fixed $N$.
The omitted starts are negligible in this sense even with
fixed divisor powers. Use the
[marker argument](LOW_POSITIVE.md#41-a-family-with-positive-weight)
at $T$, since $\sum_{p\le T}1/p=O(\log L)$. The same truncation
in a harmonic sum with weight $\tau(u)^j/u$ for fixed $j$
saves every log power by the exponential series tail.
We can also restrict to squarefree residuals or drop that
restriction in a count, at a negligible cost for primes above
$T$. The restriction to the specified $u$ is always retained.

For a real weight $b(u)\ll\tau(u)^j$ and an interval
$\mathcal I_u\subset[1,W]$ define a test supported on
$Z$-rough members by
$$
       F(m)= b(u)\sum_{\substack{l\mid r\\l\in\mathcal I_u}}1,
       \qquad
       \mathcal D(F)=V_T\sum_u\frac{b(u)}u
                  \sum_{l\in\mathcal I_u}\frac{R_T(l)}l .          \tag{9}
$$
Sums over $u$ here use the truncation, and $F$ may be set
to zero on the exceptional starts. The letter $l$ denotes
an integer divisor, possibly composite. Allow also sums over
divisor-boundedly many choices of intervals per $u$ with
these coefficients. We will use the estimates
$$
 \begin{aligned}
    \sum_* F(v)F'(w)&\simeq
             \mathfrak S_h X\,\mathcal D(F)\mathcal D(F'),\\
    \sum_* G(v)F(w)&\simeq
             \mathfrak S_h \mathcal D(F)\sum_v G(v) .             \tag{10}
 \end{aligned}
$$
Different $Z_a,Z_b$ are allowed. The sums on the right in
the second line are over the original starts. Here $G$ can
also be the indicator of squarefree $Z_b$-rough integers.

### 3.1. Justification of (10)

For the first line apply the
[two small parts calculation](INTEGER_MARKS.md#4-two-divisor-expressions)
with the following changes. The small-prime markers on the
two residuals now run through $T$. The fixed small parts
are the $u_i$ above, coprime to one another and to $h$.
The selected modulus on each residual is $l_i\le W$,
explicitly $T$-rough. For clarity, in a root assignment of
the joint marker $z$, with the second divisor fixed, the
variables $l_1,r_1/l_1$ have a prescribed product modulo
$u_2 z l_2$. The class is a unit modulo $l_2$. Keep
$(l_1,u_2 z l_2)=1$ and expand $R_T(l_1)$ by another short
marker. The [inverse rectangle estimate](DOMINANT_DIVISOR.md#31-a-rectangle-estimate)
and [its interval argument](DOMINANT_DIVISOR.md#32-applying-the-estimate)
now cost at most
$$
 X^{o(1)}\sum_{l_2\le W}\sqrt{l_2}(1+W/l_2)
                   \ll X^{0.93+o(1)} .
$$
All $u_i$, marker and assignment counts and relative meshes
are absorbed here. Endpoint strips after the rectangle
approximation are negligible to any prescribed log precision
using divisor moments as there. This works also for an interval
beginning at one. The multiplicity at a given start is bounded
by fixed divisor powers throughout, including after relaxing
the small-prime tests.

The main term has reciprocal factors $1/(u_i l_i)$.
At primes through $T$ which divide neither $u_i$, the
residual sieve density is $1-\nu_h(p)/p$ with
$\nu_h(p)=\#\{0,-h\}\bmod p$ denoting the number of distinct
roots. At $p\mid u_1u_2$ only one residual has a root, giving
$1-1/p$. Such primes exceed $\min(Z_a,Z_b)$, so replacing
the joint product by $\mathfrak S_h V_T^2$ has negligible
cost after multiplication by all absolute harmonic masses.
Removing shared-prime restrictions in the independent
harmonic sums costs at most a log power times
$\sum_{p>\min(Z_a,Z_b)}p^{-2}$. These statements give the
first line, including absolute summability of model errors
over the $u_i$.

For the second line use
[Fouvry and Tenenbaum, Theorem 1.5](https://arxiv.org/pdf/2004.04766#page=7)
as in [the transfer proof](TWO_LARGE_COUNTS.md#22-the-free-sum-and-its-mean).
The weights $G$ here are multiplicative or fixed linear
combinations of such weights for the purposes of that theorem.
For $P(v)$ allow only primes above $X$ on this interval of
$v$. For $\mathcal A$ allow the three prime intervals and
extract one prime in each by interpolation, since four such
primes would exceed $3X$. For the rough indicator just forbid
primes through $Z_b$. Set the values on higher prime powers
to zero. These partitions have the required spacing, and all
the weights are supported on integers prime to $h$.

Write $w=u l r'$ and expand roughness of $l,r'$ by markers
$c,e$ respectively. Omit primes dividing $h$, retaining
coprimality with $h$. The progression modulus is
$u c e q$, $q=l/c$, in the fixed class $v-w=\pm h$.
The outer factor $u c e$ is $X^{o(1)}$, the free prefix
is $\le W$ and the product is at most $X^{0.62+o(1)}$.
Thus the outer exponent is below $1/105$ with a fixed
margin. Approximate the interval endpoints by a common
relative grid of spacing $L^{-j'}$. Keep integer endpoints
exact below $L^{2j'}$. On longer prefixes the changed
reciprocal sums cost $O(L^{-j'})$ per choice before the
outside harmonic factors. In unweighted counts one can
count multiples of $u c e q$ with the same relative loss
and at most $X^{0.62+o(1)}$ rounding cost, then use Cauchy
and divisor moments. As in the transfer proof truncate
multiplicities at a large log power. They are divisor
bounded at fixed $u c e$, so tails are negligible by
higher divisor moments on starts and harmonic sums.
Take the accuracy in the theorem large after fixing the
grid. In particular there is no sign choice on individual
$q$ inside a free prefix.

In the reduced-residue mean, coprimality of $v$ to the
modulus can be dropped at negligible cost by the reciprocal
sum argument in that proof, since primes of $v$ exceed $Y$.
Restoring $R_T(l)$ leaves $1/\varphi(u e l)$.
The $l$ factor is $1/l$ up to negligible relative error,
and the primes of $u$ are large enough that $1/\varphi(u e)$
can be replaced by $1/(u\varphi(e))$ with the same accuracy,
even when $(u,e)>1$. The product on $e$ is
$\prod_{p\le T,\ p\nmid h}(1-1/(p-1))=
\mathfrak S_h V_T(1+O_h(1/T))$. This proves (10).

### 3.2. Applying the count to the central divisors

For $J_a$ take $x\mid u$ and count $l\mid r$ on
$$
                \frac{m}{Wx}\le l\le\frac W x
$$
with weight $S_B(u) S_T(u)/2$ for each $x$. To keep the
test fixed, first replace $m$ in the lower endpoint by
$X$. The absolute error is majorized by the same count
on $[X/(Wx),3X/(Wx)]$ with absolute coefficients.
This is also a test in (9). All endpoints exceed
$X^{0.37}$ eventually, so harmonic summation through $T$
on these intervals gives $V_T$ times their log lengths
to arbitrary log accuracy by the same short markers.
By (4) and Cauchy the error test has density
$O(V_T^2 s^3)=O(1/L)$. The fixed main test with absolute
coefficients has density $O(V_T^2 Ls^3)=O(1)$.
The signed density of that test with the original signs is
$$
 \frac{V_T^2}{2}\log(W^2/X)
       \sum_u h_0(u) S_B(u) S_T(u)+O_N(L^{-N})
                =d_a+o(1).                                    \tag{11}
$$
Indeed $V_T^2 Ls^3\sim e^{-2\gamma}a^3$. Thus (10) gives
(2) and (3) for $J$ without high restrictions. Section 5
will justify the changes of weights and counts.

## 4. An absolute bound for the other divisor interval

Write $m=u r$ as above. Define
$$
 F_T(v)=\sum_{d\mid v,\ d\le T}(\mu*\mu)(d),\qquad
 A(u)=\frac1{\tau(u)}\sup_{y\in\mathbb R}
          \left|\sum_{\substack{x\mid u\\\log x>y}} F_T(u/x)\right|.
$$
The following bound allows the cutoff $y$ to depend on
the actual residual divisor:
$$
                    \sum_u h_0(u) A(u)^2
                              \ll s^4(\log L)^4 .                \tag{12}
$$

### 4.1. The Fourier estimate

We give details about the two discontinuous tests. Fix a
large integer $j$ and put $\eta=L^{-j}$. Discard the $u$
with two different divisors within $4\eta$ in log, or
with a divisor within $4\eta$ of $\log T$ in log. Also
discard the $u$ with more than $N_0$ primes. Their
contribution to (12) can be made $O(1)$, or smaller than
any prescribed log power by choosing $j$ first for that
accuracy. Indeed $A(u)\le\tau(u)$ by summing the absolute
weights of the three roles (the double Möbius role has
absolute weight two). For two close divisors cancel their
gcd. The remaining factors $d<e$ are coprime, $de\mid u$,
$d>Z$ since the unit cannot have a close partner. Sum over
the remaining primes of $u$ at a fixed log-power cost by
the Euler product. In the double reciprocal sum the
unweighted mass with $d<e\le e^{4\eta}d$ is
$O(L(\eta+1/Z))$ since $u\le T^{N_0}<X$.
Use Cauchy with higher harmonic divisor moments on $d,e$.
The single-divisor exception costs the same way using
$O(\eta+1/T)$ for its unweighted reciprocal mass.

On a retained $u$, the set of divisors with $\log x>y$
is an interval in log coordinates whose endpoints can
be chosen at distance at least $\eta$ from all divisors,
uniformly in $y$. Use midpoints of gaps and outer endpoints
$-1,2L$ as needed, treating an empty interval separately.
Likewise for $\log d\le\log T$. Smooth each interval
by convolution with a smooth probability density supported
in $[-\eta,\eta]$. Its Fourier coefficients on the real
line, with the normalization constants absorbed, have
the common envelope
$$
           O\big(\min(3L,1/|\xi|)(1+\eta|\xi|)^{-2}\big)
$$
of integral $O_j(\log L)$. One can truncate to
$|\xi|\le L^{j'}$ for a sufficiently large fixed $j'>j$,
at negligible cost in (12) by the same divisor moments.

For fixed frequencies $\xi,\zeta$ for $x,d$ respectively,
the normalized local product after Fourier inversion is
$$
                 \prod_{p\mid u}
                   \left(\frac{1+p^{i\xi}}2-p^{i\zeta}\right).
$$
Indeed $p$ goes to $x$, to $d$, or to the remaining factor
of $u/(xd)$, and $\tau(u)=2^{\omega(u)}$. The squared norm
of this product with weights $h_0(u)$ is bounded by
$$
 \exp\left(\sum_{Z<p\le T}
  \frac{3+\cos(\xi\log p)-2\cos(\zeta\log p)
                         -2\cos((\zeta-\xi)\log p)}{p}\right)
                 \ll s^4 .
$$
For each frequency $\theta$ in this expression,
$\sum_{Z<p\le T}\cos(\theta\log p)/p$ is bounded below
by an absolute negative constant. Partial summation with
the prime number theorem replaces it by the integral of
$\cos(\theta x)/x$ from $\log Z$ to $\log T$ with $o(1)$
error uniformly up to the fixed log power. Below
$|\theta|x=1$ the integral is nonnegative, and above it
integration by parts gives a uniform bound. For the positive
cosine term use the upper bound $\log s+O(1)$. Take absolute
values against the two common envelopes **before** the
supremum in $y$ and use the triangle inequality in the
weighted Euclidean norm. This gives (12).

### 4.2. The exact error and its two majorants

Writing $x$ for the part of the first free factor made
from primes of $u$ gives
$$
 \sum_{x\mid u} F_T(u/x)
       =\sum_{d\mid u,\ d\le T} (\mu*\mu)(d)\tau(u/d)
       =\tau(u) S_T(u).
$$
In the ordered factor count for $E$, the two free factors
cannot both exceed $W$ since $W^2>m$. Hence the factor
one half cancels when subtracting the two equal counts
of lost assignments. Subtract the analogous expansion
of $C S_T$ to obtain the exact identity
$$
 E(m)-C(m) S_T(m)=
   \sum_{\substack{l\mid r\\ W/u<l\le W}}
       \ \sum_{\substack{x\mid u\\ x l>W}}
              (S_T(u)-F_T(u/x)).                                \tag{13}
$$
For $l>W$ the full inner sum vanishes. For $l\le W/u$
it is empty. This also handles $u=1$.

Two nonnegative tests of type (9) now majorize
$|K_a-J_a|$ on the retained $Z$-rough sample:
$$
 \begin{aligned}
 U(m)&=4\tau(u)|S_B(u)|
                          \sum_{l\mid r,\ l\le\sqrt{3X}}1,\\
 V(m)&=\tau(u)|S_B(u)|\big(|S_T(u)|+A(u)\big)
                          \sum_{l\mid r,\ W/u<l\le W}1 .
 \end{aligned}
$$
Give both tests the same roughness restriction. The first
bounds $|(P-D)S_B|$ by $|D|\le\tau(m)$ and complementary
pairing on $r$. The second bounds (13) after multiplication
by $|S_B|$. For $U$ the harmonic sum of $R_T(l)/l$ through
$\sqrt{3X}$ is $O(L V_T)$ by the Euler product. For $V$
it is $O(V_T N_0\log T)$ by the interval estimate, with the
empty interval for $u=1$ removed. By (4), (12) and Cauchy,
$$
 \begin{aligned}
 \mathcal D(U)&\ll V_T^2 L\,s^{5/2}
                      \ll L^{-1/10},\\
 \mathcal D(V)&\ll V_T^2 N_0\log T
                   \left(s^3+s^{7/2}(\log L)^2\right)
                      \ll L^{-1/10}(\log L)^4 .                 \tag{14}
 \end{aligned}
$$
In the first line we used $\sum h_0=M=O(s^2)$.
The exponent $-1/10$ in the second line uses
$s=a L^{1/5}$, so it matters that (12) is strong enough
after the supremum. Simply expanding (13) with all
coefficients made positive would lose that saving.

## 5. Absolute errors, high counts and the location of the signs

By (10), (11) and (14), for fixed $a,b>0$ we have
$$
 \begin{aligned}
 \sum_* |K_a(v)-J_a(v)|\big(|K_b(w)|+|J_b(w)|\big)
           &\ll_{a,b,h} X L^{-1/10}(\log L)^4,\\
 \sum_* G(v)|K_a(w)-J_a(w)|
           &\ll_{a,h} (X/L)L^{-1/10}(\log L)^4                  \tag{15}
 \end{aligned}
$$
for $G=P,\mathcal A$. Indeed the absolute main test of
Section 3.2 and its endpoint test bound $|J|$, and adding
$U,V$ bounds $|K|$. Discarded starts above $N_0$ small primes
have negligible cost with all the absolute weights.

On every low member $|K|+|H|+|J|\ll8^k\le L^{0.021}$.
To estimate a low slice in the first line, bound its weight
by this constant times the squarefree $Z_a$-rough indicator.
That indicator sums to $O(X/\log Z_a)$ by short markers.
Use the second line of (10) with this indicator and the
nonnegative tests for the other member. This costs
$O(X L^{0.021-3/5})$. Two low weights can also be handled
by just one roughness restriction, at cost
$O(X L^{0.042-3/5})$. In the second line of (15) both
$P$ and $\mathcal A$ are supported on integers prime to
all primes through $Z_a$. Requiring $Z_a$-roughness of
the other member costs a factor $O_h(1/\log Z_a)$ relative
to their count. Indeed the marker expansion gives moduli
$\le Z_a^{N_0}=X^{o(1)}$, so the [short progression estimate](TWO_LARGE_COUNTS.md#21-the-short-modulus)
applies and the prime factors in the modulus are disjoint
from the primes of the selected member. The marker product
is $\prod_{p\le Z_a,\ p\nmid h}(1-1/(p-1))$.
These costs are smaller than the displayed errors.
Thus (15) holds also for $H$ and with either low part set
to zero. This proves (2) and (3) by expanding differences
of products and using both orientations of (15).

To see the mass assertion, work on the $Z_2$-rough sample
on both sides with high counts. Its total absolute mass is
$O_h(X)$ by the same majorants. On the subset with both
members $Z_1$-rough, (2) has positive coefficient
$\mathfrak S_h d_1^2$. On the subset with just the first
required to be $Z_1$-rough and the second still required
to be $Z_2$-rough, (2) has negative coefficient
$\mathfrak S_h d_1d_2$. These statements force the two
absolute lower bounds there. Use (3) at $a=1,2$ for the
two lower bounds against the fixed triple or prime.
All the implied constants may depend on the fixed triple
intervals. On the part where $J(v)J(w)\ge0$ the negative
part of $H(v)H(w)$ is bounded by the absolute difference
of the products, so it is $o(X)$ there by (15). The
analogous error in (3) is $o(X/L)$. A negative proxy
requires opposite signs of $S_B$ and $S_T$ on a member,
which forces a divisor in $(B,T]$.

## 6. What remains

The first-strip cancellation on the full sample has to
survive much finer subtraction. For example, on high
members [the total signed estimate](LOW_POSITIVE.md#5-both-members-high)
is $O_h(X/L^{1.85})$, although the two signs are each
at least of order $X$. Even (15) leaves an absolute
error far larger than the prime-pair count sought.
In particular the dominance of $J$ at the scale of (2)
cannot justify replacing $H$ by $J$ at prime-pair precision.

[Lean](BitstringSieve/RoughSigns.lean) proves the integral
inequality for (1) and the sign conclusions **given** the two
integration identities. It also checks local factors, the
loss-of-assignments algebra, the wrong-sign bound and exponent
arithmetic. The delay equation analysis and the arithmetic
estimates remain outside Lean. The [checks](checks/test_rough_signs.py)
compare (5) and (13) to direct enumeration, verify the local
Fourier product and test the delay equation numerically.
