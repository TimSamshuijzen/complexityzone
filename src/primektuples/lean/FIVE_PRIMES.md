# Five specified primes at a fixed gap

The [two marked pairs](THREE_PRIME_REGION.md#5-two-marked-primes-on-each-side)
can be replaced in one direction by a **genuine three-prime member**.
Fix a positive even integer $h$. Consider
$$
     X<n\le 2X,\qquad n=pqr,\qquad n+h=abc,
$$
where $p,q,a,b,c$ are prime and
$$
 \begin{array}{ll}
 X^{0.199}<p\le X^{0.200},& X^{0.301}<q\le X^{0.302},\\
 X^{0.303}<a\le X^{0.304},& X^{0.331}<b\le X^{0.333}.             \tag{1}
 \end{array}
$$
There are $\gg_h X/\log^2 X$ distinct starts for which $r$
has **at most six prime factors**, each at least $X^{0.02375}$.
The estimate also holds in a conditional form for almost every
product $bc$ in the interior of its range, given in Section 5.

There is an exact question about the remaining prime. Section 3
evaluates a weighted count with the predicted leading constant
for **six** primes. The excess over the actual six-prime count
comes entirely from composite $r$. A different choice of weight
moves the six-prime count onto a sum with at least three primes
in $r$. Neither calculation controls the final signed remainder.

The [ordered correction](ORDERED_CORRECTION.md) uses the same
estimate with general coefficients at the upper member to
remove more terms from the signed prime-pair comparison.

The main input is [Maynard, *Primes in arithmetic progressions to
large moduli II*, Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19).
It allows separate coefficients on three factors of the modulus
and on the two variables of a convolution. The residue here is
$+h$, so the three-prime member is placed second throughout.

## 1. Distribution of divisors of the cofactor

Write $L=\log X$, $Y=\exp(\sqrt L)$, $R(d)=\mathbf1_{P^-(d)>Y}$
with $R(1)=1$, $V=\prod_{\ell\le Y}(1-1/\ell)$ over primes,
$\rho=0.095$ and $D=X^\rho$. Here $\mathfrak S_h$ denotes the
singular series of $\{0,h\}$. A star requires $n(n+h)$ to be
squarefree with no prime factors through $Y$.
Write $\simeq$ for an error $O_{h,A}(X/L^A)$ for every fixed
$A$, allowing dependence on fixed divisor bound exponents.

Let $\mathcal A(n+h)$ indicate the prime factorization $abc$
in (1). It is unique since
$$
 X^{0.363}<c\le 3X^{0.366}.
$$
On the other side $X^{0.498}<r<2\sqrt X$.
All the sums on $p,q$ below impose (1). The sums on the sample
count factorizations, so more than one choice of $p,q$ may occur
when $r$ is composite. Set
$$
 \begin{aligned}
 T_X&=\sum_{X<n\le 2X}\mathcal A(n+h),&
 H_X&=\sum_{p,q}\frac1{pq},\\
 C_A&=\int_{0.303}^{0.304}\int_{0.331}^{0.333}
                \frac{dy\,dx}{xy(1-x-y)},&
 H&=\log(0.200/0.199)\log(0.302/0.301).
 \end{aligned}
$$
By [the one-integer calculation](THREE_PRIME_REGION.md#3-how-many-three-prime-members-are-removed)
we have $T_X\sim C_A X/L$ and $H_X\to H$.

Let $\mathcal I\subseteq (X,2X]$ be any interval.
Take $|w_m|,|\eta_p|,|\theta_q|\le1$ and
$|\lambda_d|\le\tau(d)^k$ for fixed $k$. Define
$$
 \begin{aligned}
 A_w(\mathcal I)&=\sum_{n\in\mathcal I,\ n+h=abc} w_{bc},\\
 H_{\eta,\theta}&=\sum_{p,q}\frac{\eta_p\theta_q}{pq},&
 B_\lambda&=\sum_{d\le D}\frac{R(d)\lambda_d}{d}.
 \end{aligned}
$$
The first sum counts only the prime triples in (1). For a function
$F$ on the cofactor write
$$
 \mathcal C_w(F;\mathcal I,\eta,\theta)=
  \sum_{\substack{n\in\mathcal I,\ n+h=abc\\n=pqr}}^*
                 w_{bc}\eta_p\theta_q F(r)
$$
with (1) understood. Omitted arguments mean the full interval and
unit weights. The distribution estimate, uniform in all these
choices, is
$$
 \boxed{\quad
 \mathcal C_w\left(\sum_{d\mid r,\ d\le D}\lambda_d\ ;\
                   \mathcal I,\eta,\theta\right)
     \simeq \mathfrak S_h V A_w(\mathcal I) H_{\eta,\theta}B_\lambda .
 \quad}                                                         \tag{2}
$$
In particular $\mathcal C_1(1)\sim\mathfrak S_h V C_A H X/L$.
Taking signs in $w$ gives a sum of **absolute errors over $bc$**
for each common choice of the other coefficients. One cannot
choose separate coefficients $\lambda_d$ for each $bc$.

## 2. Proof of the distribution estimate

All factors of $abc$ exceed $Y$ and $abc$ is squarefree.
It is coprime to $h$, so $n$ is also coprime to $h$.
Restrict $d$ to $R(d)=1$. On rough starts the squarefree
restriction costs a negligible error to drop, by the
[divisor moment and marker bounds](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
For the remaining roughness condition use
$$
     \sum_{\substack{z\mid n,\ P^+(z)\le Y,\ (z,h)=1\\
                     \omega(z)\le\lfloor L^{1/4}\rfloor}}\mu(z)
$$
including $z=1$. The same bounds justify the replacement for
divisor-bounded weights. Each $z\le X^{o(1)}$. Since $(z,pqd)=1$
the progression is precisely
$$
                    a\cdot(bc)\equiv h\pmod{q\cdot p\cdot dz}.
$$
The restriction on $d$ and the smoothness of $z$ make their
factorization from $dz$ unique.

It suffices first to take $|\lambda_d|\le1$. In fact, for
fixed $d$, the total absolute count after expanding the marker
with unit bounds, and the corresponding totient model, are each
$\ll X L^{O(1)}/d$. Count multiples of $pqdz$ using $pqdz<X^{0.6}$
and uniqueness of the triple. For the model use
$k'/\varphi(k')\ll \tau(k')$ and harmonic divisor moments.
Thus truncating $|\lambda_d|$ at $L^j$ costs at most
$X L^{O(1)-j}\sum_{d\le D}\tau(d)^{2k}/d$ on either side.
Take $j$ sufficiently large and rescale.

On dyadic blocks use the scales
$$
           N:a,\qquad M:bc,\qquad Q_1:q,\quad Q_2:p,\quad Q_3:dz .
$$
Here $NM\asymp X$. A variable equal to one is included via
$(1/2,1]$. The coefficient of $a$ is a prime interval indicator.
The coefficient of $m=bc$ is $w_m$ on the specified products,
zero elsewhere. We may impose the fixed range for $c$ given
above, independently of $a$. The order $b<c$ gives a unique
representation. Thus all five sequences are bounded by one,
and the three modulus variables are coprime to $h$.

The $a$ sequence has least prime factor above
$X^{1/(\log\log X)^3}$ for large $X$ and satisfies
[condition (4.1)](https://arxiv.org/pdf/2006.07088#page=6).
Indeed for a progression modulus $j\le(\log N)^B$ apply
[Siegel–Walfisz for primes](https://wrap.warwick.ac.uk/id/eprint/193926/1/WRAP_Theses_Szabo_2024.pdf#page=26)
at both interval endpoints. For larger $j$ use $N/j+1$ and
$N/\varphi(j)\ll N/\sqrt j$, choosing $B$ sufficiently large
for the required saving. The extra coprimality condition with
an integer $v$ removes at most $\omega(v)$ primes, allowed by
the divisor factor in (4.1).

The [four inequalities of Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19)
are
$$
 \begin{aligned}
 Q_1&< N X^{-\epsilon},&
 N^2Q_2 Q_3^2&< X^{1-8\epsilon},\\
 N^2Q_1 Q_2^4 Q_3^3&< X^{2-15\epsilon},&
 N Q_1 Q_2^5 Q_3^2&< X^{2-15\epsilon}.
 \end{aligned}
$$
The first compares $0.302$ to $0.303$. The other left exponents
are at most $0.998,1.995,1.796$ up to $o(1)$. Thus one can
take $\epsilon=10^{-4}$ or smaller, including the marker and
dyadic rounding. See [convolution](BitstringSieve/ThreePrimeRegion.lean).

To impose $a m-h\in\mathcal I$, subdivide the $a,m$ blocks
into rectangles of relative mesh $L^{-j'}$ and keep the ones
inside the interval condition. Omitted starts lie within
$O(X/L^{j'})$ of an endpoint. Their total contribution is
negligible by Cauchy with divisor moments on taking $j'$ large.
For the model the same strips cost $O((1+X/L^{j'})L^{O(1)})$
by uniqueness of the triple and the harmonic modulus sum.
The proposition allows all resulting interval restrictions
on the individual variables. The fixed log powers in the number
of blocks and in the rescaling can be absorbed in its error.

The model coprimality test $(abc,pqdz)=1$ now holds automatically
since every prime of $abc$ exceeds $X^{0.303}$ and every prime
of the modulus is at most $X^{0.302}$. Its density is
$$
 \frac1{\varphi(pqdz)}
       =\frac{1+O(L/Y)}{pqd\,\varphi(z)} .
$$
Completing the marker sum with the binomial tail bound gives
$\prod_{\ell\le Y,\ \ell\nmid h}(1-1/(\ell-1))
=\mathfrak S_h V(1+O_h(1/Y))$ to arbitrary log accuracy,
as in [the fixed-gap calculation](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).
This proves (2).

## 3. Two ways to isolate the sixth prime

Let $N_1=\mathcal C_1(P)$ with $P$ the prime indicator.
It counts each qualifying start once. Use the two weights
$$
     U(r)=\sum_{d\mid r,\ d\le D}\mu(d),\qquad
     J(r)=\sum_{d\mid r,\ d\le D}\mu(d)\frac{\log(r/d)}{\log r}.
$$
Both equal one on primes here. Write $\mathcal C^{\rm comp}$
for the count restricted to composite $r$. Then
$$
 \begin{aligned}
 N_1+\mathcal C^{\rm comp}_1(U)&\simeq 0,                         \tag{3}\\
 N_1+\mathcal C^{\rm comp}_1(J)&\simeq
   \mathfrak S_h\sum_{X<n\le2X}\mathcal A(n+h)
                      \sum_{p,q}\frac1{pq\log(n/(pq))} .        \tag{4}
 \end{aligned}
$$
In (4) the $p,q$ in the model range freely in (1). The right
side is asymptotic to
$$
        \mathfrak S_h C_A C_{pq}\frac X{L^2},\qquad
        C_{pq}=\int_{0.199}^{0.200}\int_{0.301}^{0.302}
                         \frac{dy\,dx}{xy(1-x-y)} .
$$
Thus the six-prime asymptotic with this constant is **equivalent**
to $\mathcal C^{\rm comp}_1(J)=o(X/L^2)$.

Indeed (3) follows from (2) and the
[signed harmonic estimates](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
$$
       \sum_{d\le D}\frac{R(d)\mu(d)}d=O_A(L^{-A}),\qquad
      -\sum_{d\le D}\frac{R(d)\mu(d)\log d}d=V^{-1}+O_A(L^{-A}).
$$
To use the second, partition $n,p,q$ into intervals of
relative length at most $L^{-j}$ and freeze $L/\log(n/(pq))$
on each box. The derivative in the log coordinates is bounded
since $n/(pq)>X^{0.498}$. The resulting error is
$O(X L^{O(1)-j})$ by divisor moments on the sample and harmonic
sums in the model, with the exponent in $O(1)$ independent of
$j$. Apply (2) to $\mu(d)\log d/L$ in each box and restore
the weight. This gives (4), also with an arbitrary $w_{bc}$
inserted on both sides. Finally the reciprocal prime sums in
the model converge in the exponent coordinates and
$\log n=L+O(1)$ uniformly, proving the displayed asymptotic
for the model.

### 3.1. Support and signs on composite inputs

Let $s=\prod_{\ell\mid r,\ \ell\le D}\ell$ over primes.
On this squarefree sample all divisors through $D$ of $r$
are divisors of $s$. Thus $U=1$ for $s=1$, and $U=0$
for $1<s\le D$ by summing over all the divisors of $s$.
Since $r>D^2$, the case $s>D$ requires at least three
primes in $r$, at least two of which are at most $D$.
Removing the largest prime still leaves a product greater
than $D$, whether that prime exceeds $D$ or not.
Consequently (3) has the stronger form
$$
        \boxed{\quad \mathcal C_1(\mathbf1_{s=1})
            \simeq -\mathcal C_1(\mathbf1_{s>D} U).\quad}          \tag{5}
$$
The left includes the desired six-prime count, along with
every composite $r$ having no prime through $D$.
For exactly two primes through $D$ with product greater than
$D$ the weight on the right is $+1$. It can also be negative.
For three primes through $D$ whose pairs are all at most $D$
but whose product exceeds $D$, the weight on the right is
$-(1-3+3)=-1$. Both examples allow a further prime above $D$.

For (4), Möbius inversion on squarefree composite $r$ gives
$$
             J(r)=-\sum_{\substack{d\mid r\\D<d<r}}
                         \mu(d)\frac{\log(r/d)}{\log r}.
$$
See also [the finite split](BitstringSieve/MixedDivisors.lean).
When $r=uv$ with primes $u<v$, $J=\log u/\log r$ for $u\le D$
and $J=1$ for $u>D$. In particular the semiprime terms in (4)
are all positive. Subtracting (3) from (4) evaluates a
composite-only sum with weight $J-U$, which vanishes for $s=1$.
It does not bound the signed excess in (4).

## 4. A lower bound with one cofactor left to sieve

Let $N_6$ count factorizations with $r$ a product of at most
six primes all at least $z=X^{\rho/4}$. Set $K=2 C_A H/\rho$.
Then
$$
   \boxed{\qquad N_6\ge (K/4-o(1))\frac{\mathfrak S_h X}{L^2},
     \qquad N_1\le(K+o(1))\frac{\mathfrak S_h X}{L^2}.\qquad}      \tag{6}
$$
Each such $n$ has at most eight prime factors, so the first
bound gives $\gg_h X/L^2$ distinct starts. For comparison,
[quadrature](checks/three_prime_region.py) gives
$K/4\approx4.765\cdot10^{-9}$, $K\approx1.906\cdot10^{-8}$
and $C_A C_{pq}\approx1.814\cdot10^{-9}$. The lower bound
counts a larger set than the six-prime model.

Use the [one-dimensional Rosser weights](THREE_PRIME_REGION.md#51-linear-sieve-weights)
from [Cai and Lu, Lemmas 4 and 5](https://www.impan.pl/shop/en/publication/transaction/download/product/81949#page=5)
at level $D$ with density $1/\ell$ above $Y$. The upper
weight sifting to $D^{1/3}$ gives the $N_1$ bound by (2)
and Mertens' product estimate. For the lower bound write
$$
  A(r)=\mathbf1_{P^-(r)\ge z},\qquad
  B(r)=\sum_{\substack{\ell\mid r,\ \ell\ {\rm prime}\\
                             z\le\ell<X^\sigma}}
                 \left(1-\frac{\log\ell}{\sigma L}\right),
          \qquad \sigma=0.094 .
$$
On sifted inputs with at least seven primes, squarefreeness
and $r<X^{0.501}$ give $B(r)\ge 7-0.501/\sigma>1.66$.
Thus $A(r)(1-B(r)/1.66)$ is a lower bound for the desired
indicator.

Apply the lower sieve at $z$ to $A$ and upper-bound $AB$ by
using level $D/\ell$ on $r/\ell$ with sifting limit
$\min(z,D/\ell)$, for each prime in $B$. The combined
coefficient is bounded by the divisor function and supported
through $D$, so (2) applies after grouping.
In units of $G V_Y(z)$, where $G=e^\gamma/2$ and
$V_Y(z)=\prod_{Y<\ell<z}(1-1/\ell)$, the lower harmonic
coefficient is at least $\log 3-o(1)$, and the penalty
coefficient is at most
$$
 \int_{\rho/4}^\sigma
       \left(1-\frac{t}{\sigma}\right)\frac{\rho}{\rho-t}\frac{dt}t
             +o(1)\le\log 4+o(1).
$$
These are exactly [the single-cofactor estimates](THREE_PRIME_REGION.md#52-penalizing-cofactors-with-eight-or-more-factors)
with $\rho,\sigma$ replacing $0.097,0.096$. The same uniformity
holds because $\rho-\sigma=0.001$. The difference after dividing
the penalty by $1.66$ exceeds $1.098-1.388/1.66>1/4$.
Now $VG V_Y(z)\sim 2/(\rho L)$, proving (6).

## 5. Fixing the product of two of the primes

Let $m=bc$ with $b$ as in (1) and $c$ prime. Take a dyadic
interval $(M,2M]$ contained in
$$
                 [3X^{0.696},X^{0.697}].
$$
Then $X<am-h\le2X$ automatically places $a$ in its interval
in (1) for large $X$. Write $T_m$ for the number of such
prime $a$, and $N_i(m)$ for the corresponding restricted
counts. Uniformly by the prime number theorem,
$T_m\sim X/(m\log(X/m))$. For every fixed $B>0$, apart from
$O_{B,h}(M/L^B)$ exceptional products $m$ in the interval,
$$
 \begin{aligned}
  N_6(m)&\ge(1/4-o(1))\,\frac{2\mathfrak S_h H T_m}{\rho L},\\
  N_1(m)&\le(1+o(1))\,\frac{2\mathfrak S_h H T_m}{\rho L}.
 \end{aligned}                                                    \tag{7}
$$
There are $\asymp M/L$ eligible products there by counting
$c$ for each $b$ with the prime number theorem and summing
$1/b$. These are distinct since $b<c$.

Indeed apply (2) with the three grouped divisor weights of
Section 4, once for each choice. Taking $w_m$ to be the
corresponding error sign inside the interval and zero
elsewhere bounds the sum of absolute errors for each by
$O_{h,A}(X/L^A)$. Hence the number of products for which
any one error exceeds $X/(M L^3)$ is $O_{h,A}(M/L^{A-3})$.
For all other products the errors are $o(T_m/L)$. The same
argument applies to (3)–(5) with their models restricted to
each product, to any fixed log accuracy by increasing $A$.

The [Lean module](BitstringSieve/ThreePrimeRegion.lean) checks
the convolution inequalities, the small-part identity, the
seven-factor penalty and the numerical lower margin. The
[tests](checks/test_three_prime_region.py) also compare both
Möbius sums on squarefree inputs. The analytic estimates here
are outside Lean. Even for $h=2$, (7) gives no positive lower
bound for $N_1(m)$ and no estimate for the unresolved prime
pair correlation in [the transfer](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight).
