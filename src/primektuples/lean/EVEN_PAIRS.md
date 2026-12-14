# A direct comparison with pairs of even numbers of prime factors

The [complementary divisor weight](COMPLEMENT.md) was designed
for one partner of a mixed pair. Applying it on **both** sides
of the gap gives a direct test for the twin-prime case of the
paper. This argument is independent of the intervening
finite-field correlation problems.

Here is the result I obtain, as a mathematical argument for
review. For $n>1$ odd and squarefree put
$$
 H(n)=\sum_{d\mid n}\mu(d)\left(1-\frac{2\log d}{\log n}\right)_+,
 \qquad
 E(n)=\mathbf1_{2\mid\omega(n)}H(n).
$$
Set both to zero elsewhere, with the single exception $H(2)=1$.
Let $P$ denote the prime indicator, $L=\log X$ and
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ over primes.
Write $[f,g]_X=\sum_{1\le n\le X}f(n)g(n+2)$.

**Comparison.** With the actual shift two,
$$
 \boxed{[E,E]_X=[P,P]_X+O\left(\frac{X}{L^{2+1/500}}\right).}       \tag{1}
$$
In particular the twin asymptotic is equivalent to
$[E,E]_X\sim\mathfrak S X/L^2$. Both members contributing
to the left side are squarefree composites. If either has
at least four factors, *all* its factors are below its own
square root. The sign of the product matters.

**Absolute truncation.** Define
$$
 j(n)=\omega(n)+\omega(n+2),\qquad
 M_L(n)=1+\sum_{\ell\mid n(n+2)}(L/\log\ell)^{1/40}
$$
with primes in the sum. Then
$$
 \boxed{\sum_{X<n\le2X}(1.01)^{j(n)} M_L(n)
           |H(n)H(n+2)|\ll X/L^2.}                              \tag{2}
$$
Thus the absolute cost of $j>m$ or a prime factor at most
$X^\epsilon$ is $O(((1.01)^{-m}+\epsilon^{1/40})X/L^2)$
on this dyadic interval. The constants are large. This is
a way of taking limits with **bounded** numbers of factors
and all of them above a fixed positive power. Neither bound
computes the resulting signed correlation.

The [second comparison](THREE_OR_MORE.md) removes semiprimes
from both sides using nearby divisor cutoffs. The uniform
truncation in (2) is stronger than what I get there.

[EvenPairs.lean](BitstringSieve/EvenPairs.lean) checks the finite
identity, support, an exponential tail inequality, exponent
comparisons and the equivalence with `HardyLittlewood {0,2}`
given the three first moments below. The analytic proofs of
those moments and (2) are outside Lean.

## 1. The transfer

By the [complement involution](COMPLEMENT.md#2-why-the-odd-terms-vanish),
$H=P+E$. For at least two prime factors the affine part of
the positive part disappears under differencing. The absolute
value part is invariant under complementation, so cancels
for odd factor count. With at least three factors, taking a
dominant factor last gives zero if that factor is at least
the square root. At two factors the weight is twice the
smaller log fraction. Consequently
$$
 [E,E]_X-[P,P]_X=[H,H]_X-[P,H]_X-[H,P]_X.                      \tag{3}
$$
I get respectively $4,2,2$ for the three coefficients on
the right, in units of $\mathfrak S X/L^2$, each with
error $O(L^{-1/500})$ in these units.

### 1.1. A slightly shorter weight

First work on $X<n\le2X$ and denote this sum by brackets
without a subscript. Choose $D=\sqrt X/L^B$ for a sufficiently
large fixed $B$ and put $c=(\log D)/L$,
$$
 G(n)=\mathbf1_{n\ {\rm odd}}\sum_{d\mid n}\mu(d)
                  \frac{\log^+(D/d)}{\log D}.
$$
The sum includes repeated-factor integers. For large $X$,
$G$ is one on primes here. Direct expansion gives
$$
 \begin{aligned}
 [G,G]&=\mathfrak S X/(\log D)^2+O(X/L^3),\\
 [P,G],\ [G,P]&=\mathfrak S X/(L\log D)+O(X/L^3).               \tag{4}
 \end{aligned}
$$

For the first line the Chinese remainder theorem gives
$X/(2de)+O(1)$ for odd coprime divisor pairs and zero for
the other pairs in the odd sum. The accumulated rounding
error is $O(D^2)$. In each mixed sum use
[Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf)
in the reduced classes $\pm2$ for odd $d\le D$. Prime
powers in the von Mangoldt version cost $O(D\sqrt X L^2)$
or less, absorbed by the choice of $B$. Partial summation
gives the common prime integral $X/L+O(X/L^2)$ times
$1/\varphi(d)$ with summed errors $O(X/L^4)$, allowing
the endpoint shifts by two.

For clarity, the unnormalized logarithmic divisor sums
have limits
$$
 \begin{aligned}
 \sum_{d,e\ {\rm odd},\, (d,e)=1}
 \frac{\mu(d)\mu(e)}{de}\log^+(D/d)\log^+(D/e)&=2\mathfrak S+O(L^{-2}),\\
 \sum_{d\ {\rm odd}}\frac{\mu(d)}{\varphi(d)}\log^+(D/d)
     &=\mathfrak S+O(L^{-2}).
 \end{aligned}
$$
Indeed, remove one $1/\zeta(1+s)$ per variable from the
Dirichlet series. At odd $\ell$ the original factors are
$1-\ell^{-1-s}-\ell^{-1-t}$ and $1-\ell^{-s}/(\ell-1)$.
The residual products converge absolutely with a small
power to spare, by expanding the geometric denominators.
At zero they give $4\prod_{\ell>2}(1-1/(\ell-1)^2)$ and
$2\prod_{\ell>2}(1-1/(\ell-1)^2)$, including the factor
at two. In the convolution the removed factors each give
$\sum_{m\le U}\mu(m)\log(U/m)/m=1+O_A((\log U)^{-A})$
for $U\ge2$ by the [classical Mertens function estimate](https://arxiv.org/abs/2208.06141)
and the simple zero of $1/\zeta$ at one. Use the bounded
version for all $U$ on the tail where a residual divisor
exceeds $\sqrt D$. This proves (4).

### 1.2. Returning to the exact midpoint

The proof of (2) below covers $G$ in either or both positions
as well. It is important that the bound be uniform as $c$
approaches $1/2$. Apply it to the two lists separately.
Outside
$$
 j\le(\log L)/4,\qquad P^-(n(n+2))>X^{L^{-1/4}}
$$
the cost for each list is
$\ll (L^{-\log(1.01)/4}+L^{-1/160})X/L^2$.
This also works for the mixed sums because $P\le |G|,|H|$
on this interval. Both exponents save more than $1/500$.

Of the remaining starts those with a square factor on either
side cost $O((X/X^{L^{-1/4}}+\sqrt X)L^{(\log 2)/4})$ by
summing multiples of prime squares. On the squarefree remainder
the change in each divisor coefficient is $O_B(\log L/L)$
by the Lipschitz bound for the positive part. The total change
per start is $\ll 2^j\log L/L$. There are
$O(X/L^{3/2})$ starts by the elementary upper sieve on
$n(n+2)$ through $\exp(L^{3/4})$, also the unsplit case of
Section 3. This costs $o(X/L^{2+1/500})$ since
$(\log 2)/4+1/500<1/2$.

Now $c^{-1}=2+O_B((\log L)/L)$. This proves the claimed
three moments on dyadic intervals. Sum down to $\sqrt X$
and bound the smaller starts by the divisor bound. Replacing
the local inverse log squares by $L^{-2}$ in this summation
costs $O(X/L^3)$ by the geometric series with weights
$1+i$ on interval $i$. This proves (1) subject to (2).

## 2. Split off the small primes on both sides

We prove (2) with either entry equal to $G$ or $H$.
Only odd $n$ matter. Throughout Sections 2–5 use
$$
 \delta=10^{-4},\quad z=1.03,\quad \eta=1/40,\quad
 j=j(n),\quad T=\frac{\delta L}{j+1},\quad Y=e^T .
$$
Work separately at each integer $j$. It suffices to bound
the sum with $z^j$ by $(j+1)^{O(1)}X/L^2$ uniformly, then
sum with the extra geometric factor $(1.01/z)^j$.
The product of $r$ distinct primes is at least $r!$,
so $j\ll L/\log L$ and $T$ tends uniformly to infinity.

Drop either member $m$ for which $m/\operatorname{rad}(m)>X^\delta$.
Such an $m$ has a square divisor $>X^\delta$ by taking the
largest even exponent at each prime. The total weighted cost
is $O(X^{1-\delta/2+o(1)})$ by the divisor bound. For either
remaining member write $m=a u$ where $a$ is its whole part
supported on primes at most $Y$. Then
$a\le X^{2\delta}$, since $\operatorname{rad}(a)\le Y^j$.
Write $b$ for the other small part. The two parts are odd
and coprime. We can drop the squarefree test of $H$ in an
upper bound by using the same ordinary Möbius formula on
all integers and taking absolute values after summation.

For a given side put $h=\log D$ or $h=(\log m)/2$ according
to the weight, and $h_0=\log D$ or $L/2$, respectively.
Thus $0\le h-h_0\le1$ for large $X$. Set
$$
 F_a(x)=\sum_{s\mid a}\mu(s)(x-\log s)_+ .
$$
The weight before any squarefree test is exactly
$$
 \frac1h\sum_{d\mid u}\mu(d)F_a(h-\log d).                       \tag{5}
$$
This order of summation is essential. We use absolute
values over the large divisors $d$, keeping all small
divisors together.

* If $\omega(a)=0$ or $1$, use the bound $C 2^{\omega(u)}b_a$
  where $b_1=1$ and $b_{\ell^v}=(\log\ell)/T$. The
  one-prime difference is bounded by $\log\ell$. Call this
  side unsplit.
* If $\omega(a)\ge2$, $F_a$ is supported on
  $[0,\log\operatorname{rad}(a)]\subset[0,jT]$, since two
  differences kill an affine function. Use one term for
  each factorization $u=d r$, with both factors free of
  primes $\le Y$. For each integer bin $i=\lfloor h_0-\log d\rfloor$
  bound its weight by
  $C L^{-1}\sup_{i\le x\le i+2}|F_a(x)|$. We need only
  $-2\le i\le jT+1$. The first factor lies in a fixed
  interval of log length one. Both factors are in
  $[X^{0.49},X^{0.51}]$ for all sufficiently large $X$.
  Call this side split.

In particular **both** sides may be split. For such pairs
we need the saving from four simultaneous roughness tests.

## 3. Counting pairs with two factorizations

Here is the counting input. Use either one or two factors
on each side and let $k,l\in\{1,2\}$ be their numbers.
Each split side has its first factor in one of the specified
bins. Impose that all factors are free of primes through $Y$.
Allow additional required odd divisors made of primes $>Y$,
assigned to the individual factors, with products $D_1,D_2$
on the two sides at most $X^\delta$ each. In this application
they are squarefree and coprime across the sides. Put
$A=aD_1$, $B=bD_2$. With $V(m)=\prod_{\ell\mid m}(1+C/\ell)$
for a sufficiently large absolute $C$, the number of tuples
in a fixed choice of bins is
$$
       \ll \frac{X}{AB}\,\frac{V(a)V(b)}{T^{k+l}}+O(X^{0.95}).
                                                                    \tag{6}
$$
The extra divisors may be 1. We prove (6), including the
composite moduli that occur in the two-split case.

### 3.1. A rectangle modulo an odd integer

If $q$ is odd, $(c,q)=1$, and $U,V_0$ are the lengths of
two intervals, the count $xy\equiv c\bmod q$ in them is
$$
 \frac{\varphi(q)}{q^2}UV_0+
 O\left(q^{3/4+o(1)}(1+U/q+V_0/q)\right).                     \tag{7}
$$
The following extends the [prime fourth moment](QUADRATIC.md#3-a-rectangle-estimate-by-an-elementary-fourth-moment).
Let $S(h,k)=\sum_{x\bmod q}^*e_q(hx+k/x)$ on the units.
The fourth moment summed over both frequencies is $q^2$
times the number of ordered pairs of unit pairs with the
same sum and the same sum of inverses. At common sum $t$
write the pairs as $(u,t-u),(v,t-v)$. Then
$$
 (u-v)(t-u-v)\equiv0\pmod{q/(q,t)} .
$$
The two linear factors are invertible coordinates modulo
$q$ since $q$ is odd. For modulus $m$ there are at most
$m\tau(m)$ pairs with product zero, by summing $\gcd(x,m)$.
Lifting back and summing $t$ gives at most
$q\tau(q)\sum_t(q,t)\le q^2\tau(q)^2$ pairs.

For $(h,k,q)=1$ the orbit $(\lambda h,k/\lambda)$ has
$\varphi(q)$ distinct pairs of frequencies giving the same
sum. Thus $|S(h,k)|\ll q^{3/4+o(1)}$ there. Removing the
common gcd $d$ reduces the modulus to $q/d$ with at most
$d$ lifts of each unit, giving $q^{3/4+o(1)}d^{1/4}$.
In completing two intervals of length at most $q$, the
sum of absolute interval transforms on nonzero frequencies
divisible by $d\mid q$ is $O((q/d)\log(2q))$ by the geometric
sum. For pairs other than $(0,0)$ at least one such saving
is available. Sum over divisors with weight $d^{1/4}$,
include the zero pair separately and divide by $q^2$.
This proves (7) for short intervals. Full blocks against
full blocks are exact, and full blocks against remainders
cost $O(\tau(q))$ each by counting units. This proves (7).

### 3.2. The main terms before sieving

After taking out the specified divisors, impose more
divisibilities on individual factors, now supported on odd
primes through $Y$. We will need products at most $X^{0.002}$
**per factor**. Absorb them as well into the two coefficients
and write $A',B'$ for the results. They are at most $X^{0.005}$
each. A common odd prime makes the count zero. Otherwise
count in the resulting scaled boxes. For an upper bound
we can omit the parity test except that, when there is a
split, we require the first variable on the first split side
to be odd. All scaling divisors are odd. We impose this
same convention throughout the sieve, including its initial
count. In the case of one split, put it first, allowing the
sign of the gap to reverse.

The following main terms have a common prefactor
$C_0 X/(A'B')$ with $C_0$ bounded and independent of all
the added sieve divisibilities. We use fixed enclosing
boxes as detailed below. The error is $O(X^{0.93})$ per
specification. The remaining factors in the main terms are
$$
 \begin{array}{c|c}
 (k,l)&\text{factor}\\ \hline
 (1,1)&1\\
 (2,1)&\varphi(B')/B'\\
 (2,2)&\displaystyle\prod_{\ell\mid A'B'}\ell/(\ell+1).
 \end{array}                                                     \tag{8}
$$

* For $(1,1)$ this is the Chinese remainder theorem on the
  interval of starts.
* For $(2,1)$ write $A'd r\pm2=B'u$. Keep the fixed log bin
  for $d$ scaled by its specified divisors. Use an enclosing
  interval for $r$ given by $X/2\le A'dr\le 3X$ and the
  two bin endpoints. Thus the product of the two interval
  lengths is a fixed constant times $X/A'$, unchanged in
  this formula by how the divisors are assigned. For each
  odd $d$ coprime to $B'$ count $r$ in one class modulo
  $B'$. Summing the rounding errors and counting such $d$
  by inclusion-exclusion gives the middle factor of (8).
* For $(2,2)$ write $A'd r+2=B'e s$. Keep the scaled first
  bins for $d,e$ and use the same enclosing rule on the
  second side for $s$. Leave $r$ determined by the equation.
  These enlargements are made **before** testing divisibilities.
  In particular the unscaled boxes do not change with a
  sieve index. Take $d$ odd, $(d,B')=1$, and count $e,s$
  by (7) modulo $q=A'd$. The first bins all have log length
  one. The scaled variables in the boxes are between
  $X^{0.48}$ and $X^{0.52}$ for large $X$, and the modulus
  is between $X^{0.48}$ and $X^{0.53}$. More precisely
  $d\le X^{0.51}$, $q\le X^{0.515}$, and $e,s\ll X^{0.51}$
  by the bin ranges in Section 2. Hence the summed errors
  are $\ll X^{0.51+0.515(3/4)+0.03+o(1)}=O(X^{0.93})$.
  For the main term sum
  $$
    \frac{1}{A'}\sum_{\substack{d\ \mathrm{odd},\ (d,B')=1\\d\ \mathrm{in\ bin}}}
                \frac1d\frac{\varphi(A'd)}{A'd}.
  $$
  Apart from $1/A'$ this is
  $$
    \frac12\frac{\varphi(A')}{A'}\frac{\varphi(B')}{B'}
       \prod_{\ell\nmid 2A'B'}(1-\ell^{-2})+O(X^{-0.47}).
  $$
  Indeed expand $\varphi(A'd)/(A'd)$ using divisors of $d$
  coprime to $A'$, count multiples coprime to $2B'$ by
  inclusion-exclusion and use the harmonic sum on the bin.
  For lower endpoint $D_0\ge X^{0.48}$ the error is
  $O(\tau(2B')\log(2D_0)/D_0)$ including the series tail.
  The area of the other rectangle is a constant times
  $X/B'$. Absorb $\tfrac12\prod_{\ell>2}(1-\ell^{-2})$
  into $C_0$ to obtain (8).

### 3.3. The upper sieve

A prime $\ell$ is forbidden if it divides at least one of
the remaining variables. The densities $g(\ell)$ for these
events are given by inclusion-exclusion from (8), relative
to the main term before the extra sieve divisibilities.
For $\ell\nmid AB$ they have the form
$$
 g(\ell)=c_1(1-(1-1/\ell)^k)+c_2(1-(1-1/\ell)^l).
$$
Here $(c_1,c_2)$ equals $(1,1)$, $(1,1-1/\ell)$ or
$(\ell/(\ell+1),\ell/(\ell+1))$ in the three rows of (8).
A prime already in one coefficient can only hit the
variables on that side, and its corresponding $c_i$ is
then 1. These formulas follow because a simultaneous hit
on the two sides is impossible. In particular $0<g(\ell)<1$
for odd primes, and $g(\ell)=(k+l)/\ell+O(1/\ell^2)$
away from $AB$. The formulas multiply for distinct primes.

For detail, use a Selberg square of level $R=X^{0.001}$
on the odd primes through $Y$. Put $h(\ell)=g(\ell)/(1-g(\ell))$
and $J_R=\sum_{m\le R}h(m)$ over squarefree products of
these primes. The main multiplier can be taken to be
$1/J_R$. Indeed the quadratic form for weights $\lambda_d$
supported there is
$$
 \sum_{d,e}\lambda_d\lambda_e g([d,e])
   =\sum_m h(m)^{-1}\left(\sum_{m\mid d}\lambda_d g(d)\right)^2.
$$
Set the inner sum to $\mu(m)h(m)/J_R$. Inversion gives
$\lambda_1=1$ and $|\lambda_d|\le h(d)/g(d)=X^{o(1)}$,
using $g(\ell)\le4/\ell$ and the fixed small-prime bounds.
This majorizes the sifted indicator after squaring.
The full product measure with weights $h$ has mean
$\log m$ at most $4\sum_{\ell\le Y}\log\ell/\ell\le(4+o(1))T$,
less than half $\log R$. Hence
$$
 J_R^{-1}\ll\prod_{2<\ell\le Y}(1-g(\ell))
       \ll T^{-(k+l)}V(a)V(b)
$$
by the prime harmonic sum. Expanding one forbidden product
costs at most $15^{\omega([d,e])}=X^{o(1)}$ specifications.
All per-factor divisors are at most $R^2$, so the total
error is $\ll R^2 X^{0.93+o(1)}$. This proves (6).

## 4. A summable bound for the small parts

We next show, over $a$ with prime factors at most $Y$, that
$$
 \begin{gathered}
 u_\ell=(\log\ell)/T,\qquad
 q_a=\frac{z^{\omega(a)}V(a)}a
       \left(1+\sum_{\ell\mid a}u_\ell^{-\eta}\right),\\
 \sum_{\omega(a)\le1} q_a b_a\ll1,\\
 \boxed{\sum_{\omega(a)\ge2}q_a
     \sum_{-2\le i\le jT+1}\ \sup_{i\le x\le i+2}|F_a(x)|
                    \ll \sqrt{j+1}\,T^2 .}                       \tag{9}
 \end{gathered}
$$
The first bound uses $\sum_{\ell\le Y}u_\ell^{1-\eta}/\ell\ll1$
and geometric summation over prime powers. The second is
a refinement of the [small-block cancellation](COMPLEMENT.md#44-cancellation-from-the-small-blocks).
We need it without a growing logarithmic loss. The key is
to vary the Cauchy weights with frequency.

### 4.1. Fourier bands

For $\omega(a)\ge2$ write $f_a(v)=F_a(Tv)/T$. It is a
compactly supported continuous piecewise linear function.
For $w\ne0$, its Fourier transform is
$$
 \widehat f_a(w)=(iw)^{-2}\prod_{\ell\mid a}(1-e^{-iwu_\ell}),
$$
by taking the second derivative in distributions. On each
interval of length $2/T$, bound the supremum of $|f_a|$
by its root mean square plus the integral of $|f'_a|$.
The intervals have bounded overlap. Cauchy over the
$O((j+1)T)$ intervals gives
$$
 \sum_i\sup_{i\le x\le i+2}|F_a(x)|
 \ll T^2\sqrt{j+1}(\|f_a\|_2+T^{-1}\|f'_a\|_2).                 \tag{10}
$$
Thus by Plancherel and the triangle inequality we need a
summable bound for the $q_a$-weighted sum of the $L^2$
norms of $(1+|w|/T)\widehat f_a$ on each band.

Take $R\le |w|\le 2R$, $R=1,2,4,\dots$, $R_0=\min(R,T)$.
Set $m_\ell=\sqrt2\min(1,Ru_\ell)$, $m_a=\prod_{\ell\mid a}m_\ell$.
In this paragraph $m_a$ is a multiplier, independent of prime
exponents. We claim
$$
 \begin{aligned}
 \sum_a q_a m_a &\ll R_0^{\sqrt2 z+\eta},\\
 \sum_a\frac{q_a}{m_a}\prod_{\ell\mid a}|1-e^{-iwu_\ell}|^2
       &\ll R_0^{\sqrt2 z+\eta}(2+R/T)^{1/4}.                  \tag{11}
 \end{aligned}
$$
For the first line the unmarked Euler product has logarithm
at most $z\sum m_\ell/\ell+O(1)\le\sqrt2 z\log R_0+O(1)$.
For the second, the local multiplier
$|1-e^{-iwu_\ell}|^2/m_\ell$ is $O(\min(1,Ru_\ell))$.
Above $u_\ell=1/R$ its denominator is $\sqrt2$, and the
total log contribution below that threshold is $O(1)$.
Hence the unmarked log is at most
$$
 \sqrt2 z\sum_{\ell\le Y}\frac{1-\cos(wu_\ell)}{\ell}+O(1).
$$
The prime powers and the factors $1+C/\ell$ cost $O(1)$
in these logs because the two local multipliers are bounded.
In either line marking one prime costs a factor at most
$$
 1+O\left(\sum_{\ell\le Y}
  \frac{u_\ell^{-\eta}\min(1,Ru_\ell)}{\ell}\right)
   \ll R_0^\eta .
$$
For example group $u_\ell$ dyadically down to $(\log2)/T$,
using the bounded prime harmonic mass on each such group.

For completeness let $\beta=1+1/T$, $t=w/T$. Then
$$
 \sum_{\ell\le Y}\frac{1-\cos(wu_\ell)}{\ell}
   =\log T-\log|\zeta(\beta+it)|+O(1)
   \le \log R_0+O_\epsilon(1)+\epsilon\log(2+R/T).
$$
The equality follows from the Euler product, since removing
the damping through $Y$ costs $O(T^{-1}\sum_{\ell\le Y}
\log\ell/\ell)=O(1)$, and the damped tail is bounded by
prime counting. Near $t=0$ use the simple pole of $\zeta$.
Elsewhere $1/|\zeta(\beta+it)|\ll_\epsilon(2+|t|)^\epsilon$
by the same Mertens estimate as in Section 1.1. Indeed
truncate the reciprocal series at $\exp((2+|t|)^\epsilon)$,
use the harmonic bound below it and partial summation with
$\sum_{m\le v}\mu(m)\ll_A v/(\log v)^A$ above it for
$A>1+1/\epsilon$. Taking $\epsilon$ small proves (11).

### 4.2. The strict exponent

Apply Cauchy to the sum of norms using $q_a m_a$ in the
first factor and $q_a/m_a$ in the integral of the squares.
Using (11), the band costs
$$
 \ll R^{-3/2}(1+R/T)^{9/8} R_0^{\sqrt2 z+\eta}.
$$
The exponent $-3/2$ includes the square root of the band
length. For $R\le T$ the dyadic series converges uniformly
because
$$
           \sqrt2\,(1.03)+1/40<3/2 .
$$
For $R>T$ the bound at $T$ now gains $(R/T)^{-3/8}$.
On $|w|\le1$ use $m_\ell=\sqrt2 u_\ell$ and retain
$|w|^4$ in the squared product, possible since at least
two distinct primes divide $a$. The residual multipliers
are bounded by $u_\ell/\sqrt2$, so both sums with the
mark are bounded and the pole $w^{-4}$ is canceled.
This proves (9).

## 5. Finish the absolute estimate

We still have to pay for the large primes. On both sides
use the following elementary device for $u\le3X$ free of
primes through $Y$:
$$
 (2z)^{\omega(u)}
 \ll_\delta
 \sum_{\substack{D\mid u,\ D\le X^\delta\\ D\ \rm squarefree}}
                            C_\delta^{\omega(D)}.               \tag{12}
$$
Indeed the product of the smallest
$\lfloor\delta\omega(u)/2\rfloor$ distinct primes divides
$u$ and is at most $(3X)^{\delta/2}$. Take
$C_\delta=(2z)^{2/\delta}$ and allow for the floor.
This pays even the unsplit factor $2^{\omega(u)}$.
When the side is split, assign each prime of $D$ to one
of the two factors it divides in at most $2^{\omega(D)}$
ways. Use (6) on each assignment. The new divisor cost in
the main term is polynomial in $j+1$ since
$$
 \prod_{Y<\ell\le X}(1+2C_\delta/\ell)
       \ll_\delta (L/T)^{2C_\delta}.
$$
Marks on these primes cost at most $j(L/T)^\eta$ for the
original terms before enlargement. Marks from the small
parts are covered by the two $q_a$ factors and $(L/T)^\eta$.

The error terms in (6) are harmless even summed before
any cancellation. There are at most $X^{6\delta}$ choices
of $a,b,D_1,D_2$ together and $O((1+L)^2)$ bin choices.
All remaining weights per specification, including assignments,
are $X^{o(1)}$ by the divisor bound and $j\ll L/\log L$.
Thus the total error is $O(X^{0.96})$ for large $X$.

For the main term the remaining costs separate. Each
unsplit side contributes $O(1/T)$ by (9) with one factor of
$T^{-1}$ from (6). Each split side contributes
$$
 \ll (LT^2)^{-1}\sqrt{j+1}\,T^2= \sqrt{j+1}/L
$$
by (5), (6) and (9). Both are $O((j+1)/L)$ up to an
absolute constant. This gives
$\ll(j+1)^{O(1)}X/L^2$ at fixed $j$ with weight $z^j$,
as required. Summing with $(1.01/z)^j$ proves (2) and
completes the argument for (1).

## 6. What remains at gap two

Put $E_r=E\mathbf1_{\omega=r}$. One sufficient condition
for the twin asymptotic is
$$
 \frac{[E_r,E_s]_X}{\mathfrak S X/L^2}\longrightarrow I_r I_s
                       \quad(r,s\ge2\text{ fixed and even}),     \tag{13}
$$
where $I_r$ are the [single-integer coefficients](COMPLEMENT.md#6-an-exactly-solvable-comparison)
with $\sum_{r\ge2,\ r\ {\rm even}} I_r=1$. Indeed (2)
gives the absolute tail uniformly after summing dyadic
intervals. Thus one may first take the limit in any
fixed triangle $r+s\le m$ and then let $m$ grow. Only
the sum of discrepancies needs to vanish. I do not have
(13), even at $r=s=2$.

In the first term write $n=pq$, $n+2=rs$ with
$p<q$, $r<s$ odd primes. Its exact weight is
$4\log p\log r/(\log(pq)\log(rs))$. It tests
$rs-pq=2$ with both smaller primes allowed to range
over the full interval below the square root. The
predicted coefficient is $4\log^2 2$. The product changes sign when a two-factor member is replaced
by a four-factor member of nonzero weight, by the
[four-block formula](COMPLEMENT.md#3-the-first-two-even-classes).
The four-factor and higher terms cannot just be dropped.

There is also a simple check on any attempt to deduce
(13) from the three moments of Section 1. In units of
$\mathfrak S X/L^2$, put the four products of the two
lists $P,E$ in a matrix. Up to $o(1)$ that matrix has
the form
$$
 \begin{pmatrix}1&1\\1&1\end{pmatrix}+
 \theta_X\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad
 \theta_X=\frac{[P,P]_X}{\mathfrak S X/L^2}-1 .
$$
Each of the three known moments kills the second matrix.
Even assuming nonnegative entries in a limiting matrix
would allow the whole range $-1\le\theta\le1$. This
explains why evaluating another combination needs care.
For example $[H-2P,H-2P]_X$ sees $4\theta_X$ on the
normalized scale. On the squarefree support $H-2P=\mu H$.
A cancellation estimate for this signed product would
give the desired asymptotic.

## 7. Numerical checks

The [calculation](checks/even_pairs.py) factors consecutive
odd starts in segments. It includes the partner beyond the
endpoint for the last start. The residual sum uses no
prime-pair count. The table uses the [archive](checks/even_pairs.csv)
with $\mathfrak S$ truncated through $10^6$ for the
scale only. All entries except $X$ and the raw twin count
are divided by $\mathfrak S X/\log^2 X$.

| $X$ | Twins | $[P,P]$ | $[E,E]$ | $[H,H]$ | $[P,H]$ | $[H,P]$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^5$ | 1,224 | 1.228775 | 1.222837 | 4.956563 | 2.482761 | 2.479739 |
| $10^6$ | 8,169 | 1.180925 | 1.196989 | 4.769529 | 2.370837 | 2.382629 |
| $10^7$ | 58,980 | 1.160518 | 1.162035 | 4.628741 | 2.313786 | 2.313437 |
| $10^8$ | 440,312 | 1.131596 | 1.133715 | 4.529441 | 2.263672 | 2.263651 |

Here is the second sum separated by factor counts. The
last column sums absolute values before any grouping.

| $X$ | $2,2$ | $2,4$ and $4,2$ | $4,4$ | At least one count $\ge6$ | Absolute |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^5$ | 1.505791 | −0.286989 | 0.004035 | 0 | 1.796815 |
| $10^6$ | 1.631549 | −0.453282 | 0.015515 | 0.003207 | 2.103552 |
| $10^7$ | 1.699749 | −0.585121 | 0.033099 | 0.014308 | 2.334074 |
| $10^8$ | 1.741468 | −0.688631 | 0.051487 | 0.029391 | 2.523233 |

For instance $4.529441-2.263672-2.263651$ agrees up to
rounding with $1.133715-1.131596$. This is an exact
identity before rounding. It cannot test the limiting
value of $\theta_X$.

Run from the Lean directory.

```text
python -B checks/even_pairs.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_even_pairs.py) compare the segmented
output with direct divisor sums on small intervals, check
the composite-modulus fourth moment by enumeration and
regenerate the archive. They do not certify the estimates
in Sections 1–5.
