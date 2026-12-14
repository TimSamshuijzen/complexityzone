# Removing a region of three-prime members at fixed gap

The [integer comparison](TWO_COMPOSITE_DIVISORS.md#8-an-integer-weight-without-logarithms)
gives weight two to every surviving three-prime member.
One can remove an open region of those members from
**both** sides, including when only one side lies in
the region. The change is compensated by changing the
weights on products of four or more primes.

For example, the removed region includes members
$m=pqr$ with three primes in increasing order and
$$
     X^{0.188}\le p\le X^{0.197},\qquad
     X^{0.313}\le q\le X^{0.319}.
$$
The third factor has exponent between $0.484$ and
$0.499+o(1)$. The whole region in Section 1 covers
about **6.15 percent** of the previously allowed
triples at one position when the short cutoff there
is $X^{0.099}$. This is a one-integer calculation.
The corresponding frequency at a prescribed gap
is unknown.

There is also a result about the actual pair count.
In [Section 5](#5-two-marked-primes-on-each-side)
both members have two designated primes of exponents
near $0.2$ and $0.3$. There are $\gg_h X/\log^2 X$
starts at each fixed even gap with both remaining
cofactors products of **at most seven primes each**,
all at least $X^{0.02425}$. Requiring both cofactors
to be prime gives only an upper bound here.

A [further estimate](FIVE_PRIMES.md) takes a
different range at one position. There it requires
exactly three primes, and on the other side the
two marked primes leave a cofactor with at most
six prime factors.

The [ordered correction](ORDERED_CORRECTION.md)
also uses a prime of the upper member to remove
additional configurations at the lower member.
There the cofactor of the two largest primes
can be composite.

The analytic arguments are outside Lean. The main
inputs are [Fouvry, equation (1.7) and Corollary 5](https://www.numdam.org/article/ASENS_1987_4_20_4_617_0.pdf#page=6),
the [Deshouillers–Iwaniec estimate](ROUGH_INVERSE.md#3-the-inverse-sum-input)
and [linear sieve weights](https://www.impan.pl/shop/en/publication/transaction/download/product/81949#page=5).
The [Lean module](BitstringSieve/ThreePrimeRegion.lean)
checks the inequalities, some finite support and
transfer steps, and the sieve comparison.

## 1. The region and the new weight

Fix a positive even gap $h$. Write $L=\log X$,
$Y=\exp(\sqrt L)$, $Z=Y^{\lfloor L^{1/4}\rfloor}$,
$W=Z^2\sqrt X$, $T=X^\delta$ with $0<\delta<1/10$.
Use
$$
    [A,B]=\sum_{X<n\le2X}^{*} A(n)B(n+h)
$$
where $n(n+h)$ is squarefree and free of primes
through $Y$. Write $R$ for the indicator avoiding
these primes, $M=\mu R$, $V=\prod_{\ell\le Y}(1-1/\ell)$
over primes and $\mathfrak S_h$ for the singular series
of $\{0,h\}$. As before $\simeq$ allows $O_A(X/L^A)$
for every $A$, with constants also depending on fixed
parameters. Recall the integer weight
$$
 \begin{aligned}
 I(m)&=P(m)-D_0(m)+E_0(m),\\
 D_0(m)&=\sum_{d\mid m,\ d<m/W}\mu(d),\\
 E_0(m)&=\tfrac12\sum_{\substack{sxy=m,\ s\le T\\x,y\le W}}
                       (\mu*\mu)(s).
 \end{aligned}
$$
Here $P$ is the prime indicator. We start from
$[I,I]\simeq[P,P]$ as in
[the fixed-gap proof](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).

Fix $0<g\le0.001$, and put $B=X^{g/10}$. For primes
$p,q$ set $x=\log p/L$, $y=\log q/L$ and select
$$
 \begin{gathered}
     x\le y,\qquad y+3x\le1-g,\qquad x+y\le29/56-g,\\
      4y+x\le403/266-g,\qquad 7y/4+x\le403/532-g.                 \tag{1}
 \end{gathered}
$$
Define
$$
  F(m)=\sum_{\substack{pqr=m,\ p,q\ {\rm prime}\\
                     (1),\ r\le W}}
               \sum_{\substack{b\mid r\\b\le B}}\mu(b),
       \qquad J(m)=I(m)-2F(m).                                  \tag{2}
$$
Here $r$ runs over integers. The result is
$$
    [F,I]\simeq[I,F]\simeq[F,F]\simeq0,\qquad
              \boxed{\ [J,J]\simeq[P,P]\ }.                     \tag{3}
$$
Thus the remaining estimate at the actual gap is
$[J,J]\sim\mathfrak S_h X/L^2$, still open. One
can make this change on just one side as well.

For sufficiently large $X$, $r\le W$ implies
$x+y\ge1/2-g/4$. The inequalities in (1) imply
$$
       0.16<x<1/4<y<0.34,\qquad \log r/L>0.48.
$$
See [shape](BitstringSieve/ThreePrimeRegion.lean).
Every selected member is a product of three groups
$p,q,r>T$, all at most $W$. Every prime factor is
therefore at most $W$ and after removal of any two
primes one group remains intact, giving a residual
product greater than $T$. In particular no new
members outside the original support conditions are
introduced.

On a three-prime member the selected primes can only
be the smallest two. The cofactor $r$ is prime,
exceeds $B$, and its short divisor sum equals one.
Hence on these members $J$ is zero in (1) and agrees
with $I$ elsewhere. The previous weight was two in
(1). Since the two weights agree on primes and
semiprimes, the compensation is entirely on members
with at least four prime factors.

## 2. A counting estimate with two marked primes

We prove (3) by first allowing coefficients on
all three selected variables. Define
$$
  U_f(m)=\sum_{\substack{pqr=m,\ p,q\ {\rm prime}\\(1),\ r\le W}}
       \alpha_p\beta_q\sum_{\substack{b\mid r\\b\le B}} f(b).
$$
The coefficients have modulus at most one. For clarity,
$f$ denotes this whole choice of three coefficients.
We can restrict $f(b)$ to rough inputs. Put
$$
     A_f(t)=\sum_{\substack{p,q\ {\rm prime}\\(1),\ pq\ge t/W}}
                 \frac{\alpha_p\beta_q}{pq}
                    \sum_{b\le B}\frac{R(b)f(b)}b .
$$
Let $G$ denote another such expression with independent
coefficients and $A_G$ the corresponding model, or
one of $D_0,E_0$ with $A_G=0$. The ordinary products
satisfy
$$
      [U_f,G]\simeq\mathfrak S_h V^2
             \int_X^{2X} A_f(t)A_G(t+h)\,dt.                    \tag{4}
$$
For the prime position the estimate is
$$
      [U_f,P]\simeq\mathfrak S_h V
                  \int_X^{2X}\frac{A_f(t)}{\log(t+h)}\,dt.      \tag{5}
$$
Both estimates hold in the reversed orientation with
the arguments of the two models interchanged. All
errors are uniform in the indicated coefficients.

When $f(b)=\mu(b)$ the last harmonic sum in $A_f$
is negligible by [the signed harmonic calculation](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
since $g$ is fixed. The outside sums cost only log
powers. Taking $\alpha_p=\beta_q=1$ now proves the
three cancellations in (3), including the product of
the changes, by (4) and (5). Expand $[J,J]$ to finish.

For $f(b)=\mathbf1_{b=1}$ equations (4) and (5)
also give an evaluated average with $I$ on the other
side, since $[U_f,I]\simeq[U_f,P]$. Taking arbitrary
signs $\alpha_p$ permits summing absolute discrepancies
over $p$ **after** summing over $q$ with any one common
choice of $\beta_q$. There is no arbitrary sign on
each ordered pair of primes.

### 2.1. Endpoint and coefficient details

Drop squarefreeness at negligible cost by the
[one-scale estimates](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
keeping $p,q,b$ rough and $pqb$ a divisor of $m$.
Use the weight on $p,q,b$ exactly as in the defining
factorization even after dropping squarefreeness.
The accumulated multiplicity at a member is bounded
by a fixed divisor power.

First freeze the moving limit $pq\ge m/W$ on start
intervals of length at most $X/L^k$, with $k$ fixed
sufficiently large. A change requires a divisor
$pq\asymp X/W$ in a boundary interval of length
$O(X/(W L^k))$. Counting its multiples in each
piece gives a total of
$O(X/L^k+X/W+W+L^k)$ starts before divisor weights.
Use Cauchy with divisor moments. In the model, use
the same argument with harmonic mass
$O(L^{-k}+W/X)$ in a boundary interval. These bounds
also justify the moving limits in the other factors
$D_0,E_0$. All estimates below allow this fixed power
of $L$ in the number of pieces.

On dyadic blocks every comparison in (1) and the
frozen product cutoff can be separated into weights
on $p$ and $q$ with total coefficient cost a fixed
power of $L$. For example, each is a comparison
of $q$ with an integer threshold depending on $p$,
after rounding and clipping the threshold. On a
cyclic group of length greater than $6X+2$ expand
the indicator of the nonnegative differences.
The normalized coefficients have total absolute
value $O(L)$ by the geometric sum. This handles
ties as well. Split into real and imaginary parts
where a quoted estimate is stated for real weights.

### 2.2. The ordinary products

Sieve starts by the short markers through $Z$ as in
[the ordinary counts](TWO_COMPOSITE_DIVISORS.md#4-counting-the-ordinary-pairs).
One marker root puts the start in one class modulo
$z\le Z$. The selected moduli on the two sides are
rough and coprime to $z$. The first is $d=pqb$.
Use the split $p\cdot(qb)$ with the separate
coefficients of Section 2.1, grouping $q,b$ into
one divisor-bounded coefficient. The opposite modulus
$e$ is at most $3X^{0.6}$, since even for $E_0$ it
is at most $TW$ and $\delta<0.1$.

Here are the exact conditions needed for the
[Type II inverse estimate](ROUGH_INVERSE.md#53-type-ii).
Write $a,x_d,x_e$ for the exponents of $p,d,e$
in a dyadic block and $j=x_d+x_e-1$. Up to $o(1)$
in these exponents,
$$
  x_d\le0.518,\quad x_e\le0.6,\quad
  0.16\le a\le0.25,\quad 2a\le x_d,\qquad
          j<a,\quad 2j+a<\min(x_d,x_e).                          \tag{6}
$$
Indeed the final inequalities have margins at least
$0.042,0.032$ respectively before dyadic rounding.
The split satisfies $p\le q b$ on the selected
terms. These are precisely the lengths for the
factor $\sqrt{H_*/A}+(H_*^2 A/\min(D,E))^{1/4}$
in (12) of the inverse estimate, with the extra
marker and the smoothing loss absorbed by the
strict margins. If $x_e\le0.45$ use ordinary
progression counting instead. In all other blocks
the Fourier argument giving that estimate applies
directly to the indicated convolution. It does not
require extending a result for the Möbius function
to arbitrary coefficients on $d$.

Thus the reciprocal-density model has a power-saving
counting error before restoring the interval endpoints.
Removing common primes between selected rough divisors
costs $O(X L^{O(1)}\sum_{\ell>Y}\ell^{-2})$.
The marker gives the small-prime density
$\mathfrak S_h V^2$ to the required precision.
The two harmonic sums for $D_0,E_0$ vanish to every
log power as in [the unweighted transfer](TWO_COMPOSITE_DIVISORS.md#81-proof-of-the-transfer).
This proves (4).

### 2.3. The prime position

Sieve $m$ when $m+h'$ is prime, $h'=\pm h$.
Use a marker $z\le Z$ with primes through $Y$
coprime to $h$, omitting the primes dividing $h$
since $m$ is automatically coprime to them.
The class of the prime is $h'$ modulo
$$
                     q_1 q_2,\qquad q_1=q b z,\quad q_2=p .
$$
These are two separately weighted variables. Indeed
$q$ is the unique large prime of $q_1$ since $b z<q$.
Of the remaining part, the primes through $Y$ give
exactly $z$ and the rest gives $b$. Thus the weights
after separation are bounded individually by one,
including the marker sign. This matters because the
distribution estimate is stated for bounded weights.

Apply [Fouvry, Corollary 5](https://www.numdam.org/article/ASENS_1987_4_20_4_617_0.pdf#page=7).
It gives arbitrary log saving for the sum of the
prime discrepancies with such weights for fixed
nonzero residue and exponent ceilings $\theta_1\ge
\theta_2$ satisfying
$$
 \theta_1+3\theta_2<1,\quad \theta_1+\theta_2<29/56,\quad
 4\theta_1+\theta_2<403/266,\quad
 7\theta_1/4+\theta_2<403/532.
$$
To use fixed exponents, take a fixed finite grid
of width at most $g/100$ for $x,y$. In every
nonempty cell choose the ceilings slightly above
the upper endpoints, allowing for $B Z$ on the
first variable. Equivalently, relative to a selected
point in the cell they can be chosen in
$[x,x+g/10]$ for $\theta_2$ and
$[y+g/10,y+g/5]$ for $\theta_1$. These bounds
allow all prime-count endpoints comparable to $X$.
The inequalities follow from (1), also checked in
[slack](BitstringSieve/ThreePrimeRegion.lean).
Apply the result to the two endpoints of each
frozen start interval and absorb all fixed log costs.

The density is $1/\varphi(pqbz)$ against the
logarithmic integral. The rough part contributes
$(1+O(L/Y))/(pqb)$ and the marker sum contributes
$\mathfrak S_h V$ up to negligible error, by
[the fixed-gap Euler factors](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).
This proves (5).

## 3. How many three-prime members are removed?

On one position the number of ordered-by-size
members $m=pqr$ in the removed region is
$$
     (C_g+o(1))X/L,\qquad
     C_g=\iint_{\substack{(1)\\ x+y\ge1/2}}
                    \frac{dx\,dy}{xy(1-x-y)} .                  \tag{7}
$$
This counts integers on the full one-position
interval, with **no condition** on the member at
distance $h$. The previously supported three-prime
members have the same formula with domain
$$
         \delta<x\le1/3,\qquad
         \max(x,1/2-x)\le y\le(1-x)/2 .
$$
Indeed the lower boundary $x+y\ge1/2$ comes from
$r\le W$. The $o(1)$ difference in the exponent
and the boundaries enforcing the order of the
primes cost $o(X/L)$. To justify both statements,
first omit fixed thin neighborhoods of the
boundaries. On an interior box of $p,q$ the prime
number theorem counts the last prime in
$(X/(pq),2X/(pq)]$ uniformly with main term
$X/(pq L(1-x-y))$. Reciprocal prime sums in
each coordinate converge to $dx/x,dy/y$. All
three exponents are bounded away from zero in
these domains. The discarded neighborhoods are
bounded by the same prime upper bound on a finite
covering by boxes of total area tending to zero.
The use of strict order omits the repeated-prime
diagonals, which also cost $o(X/L)$.

For $g=0.001$ the [quadrature](checks/three_prime_region.py)
gives $C_g\approx0.03704846$. For $\delta=0.099$
the previous domain gives about $0.60241512$.
Their ratio is about $0.06150$. These numbers
are illustrative. The argument for (3) does not
use a model for the frequency of two such triples.

## 4. A longer sieve on a smaller region

Here use the particular box
$$
   X^{0.199}<p\le X^{0.200},\qquad
   X^{0.301}<q\le X^{0.302}.                                     \tag{8}
$$
It lies inside (1) with $g=0.001$, and $pq>\sqrt X$.
Thus $r\le W$ follows automatically for members in
our interval. Put
$$
       d_0=0.097,\qquad D=X^{d_0},\qquad
       H_X=\sum_{p,q\ {\rm in}\ (8)}\frac1{pq}
          \ \longrightarrow\
       H=\log(0.200/0.199)\log(0.302/0.301).
$$
For any coefficients bounded by a fixed divisor
power put
$$
        U_\lambda(m)=
         \sum_{\substack{pqr=m\\p,q\ {\rm in}\ (8)}}
                      \sum_{b\mid r,\ b\le D}\lambda_b,\qquad
        L_\lambda=\sum_{b\le D} R(b)\lambda_b/b .
$$
Then the **ordinary** estimate extends up to $D$
on both sides simultaneously:
$$
         [U_\lambda,U_\nu]\simeq
             \mathfrak S_h X V^2 H_X^2 L_\lambda L_\nu.           \tag{9}
$$
In this section and the next, the fixed prime gap
is still the only shift. To see the extra room,
in (6) take $a$ between $0.199$ and $0.200$ and
$x_d,x_e$ between $0.500$ and $0.599$ up to $o(1)$.
The worst values satisfy
$$
  j\le0.198<0.199,\qquad
  2j+0.200-\min(x_d,x_e)\le3(0.599)+0.200-2=-0.003 .
$$
This proves (9) by exactly the same inverse estimate
and marker argument. No estimate for a prime opposite
a marked modulus as large as $X^{0.599}$ is used.

In particular, for $\lambda_b=\mu(b)$ the short sum
over $b\mid r$ equals one whenever $P^-(r)>D$.
The signed sum in (9) nevertheless vanishes to
every log power for **any** permitted opposite
coefficient. The compensation must come from
the other cofactors. This observation alone does
not estimate the contribution with $r$ prime.

## 5. Two marked primes on each side

Count pairs of factorizations
$$
                   n=p q r,\qquad n+h=p' q' r'
$$
on the retained starts, with both marked pairs in
(8). Let $N_1$ count the case $r,r'$ prime.
Let $N_7$ count when $r,r'$ each have at most seven
prime factors, all at least $z=X^{d_0/4}$. Set
$$
                   C=\left(\frac{2H}{d_0}\right)^2 .
$$
Then
$$
 \boxed{\quad N_1\le(C+o(1))\frac{\mathfrak S_h X}{L^2},
     \qquad
     N_7\ge(C/25-o(1))\frac{\mathfrak S_h X}{L^2}.\quad}        \tag{10}
$$
The constants $C,C/25$ are about $1.1751\cdot10^{-7}$
and $4.7002\cdot10^{-9}$. The narrow box accounts
for their size. Each member has boundedly many
representations, so the second estimate also gives
$\gg_h X/L^2$ distinct starts. In the first estimate
the three ordered roles are unique. Neither estimate
gives a positive lower bound for $N_1$.

### 5.1. Linear sieve weights

Use [Cai and Lu, Lemmas 4 and 5](https://www.impan.pl/shop/en/publication/transaction/download/product/81949#page=5)
for the Rosser upper and lower weights with
primes $\ell>Y$ and density $1/\ell$. The
dimension-one hypothesis follows from Mertens'
product bound, omitting primes through $Y$.
Write
$$
   V_Y(w)=\prod_{Y<\ell<w}(1-1/\ell),\qquad G=e^\gamma/2 .
$$
Let $l(r),u(r)$ be the lower and upper divisor sums
of level $D$ sifting these primes below $z$.
They bound $A(r)=\mathbf1_{P^-(r)\ge z}$ from
below and above on the rough sample. Call the
harmonic sums of their coefficients $l_0,u_0$,
in the convention of (9). With $s=\log D/\log z=4$,
the linear sieve gives
$$
  \frac{l_0}{G V_Y(z)}\ge\log3-o(1),\qquad
  1\le\frac{u_0}{G V_Y(z)}
   \le 1+\int_2^3\frac{\log(t-1)}t\,dt+o(1).
$$
The lower inequality for the upper sum uses
$u_0\ge V_Y(z)$ and $G<1$. The integral is at
most $\log2-1/2-1/24$ by
$1/(2+t)\le1/2-t/6$ on $[0,1]$ and
$\int_0^1 t\log(1+t)\,dt=1/4$. Thus the lower
and upper constants can be taken as $1.098$
and $1.153$ for large $X$.

To bound $N_1$, take instead the upper weight
sifting to $D^{1/3}$ at the same level. Its
harmonic sum is at most
$V_Y(D^{1/3})(2e^\gamma/3+o(1))$. A prime
cofactor has size at least $X^{0.498}$, so the
product of these nonnegative upper weights
majorizes the desired count. Equation (9) gives
the upper bound in (10), since
$V V_Y(D^{1/3})\sim 3 e^{-\gamma}/(d_0 L)$.

### 5.2. Penalizing cofactors with eight or more factors

Take $b_0=0.096$, $Z_1=X^{b_0}$ and
$$
       B(r)=\sum_{\substack{\ell\mid r,\ \ell\ {\rm prime}\\
                                  z\le\ell< Z_1}}
                      \left(1-\frac{\log\ell}{\log Z_1}\right).
$$
On sifted inputs $A(r)=1$ with at least eight
prime factors this is at least
$$
        8-\frac{\log r}{\log Z_1}
          \ge 8-\frac{0.501}{0.096}>2.78 ,
$$
since $r\le3\sqrt X$ and the inputs are squarefree.
Hence the required pair indicator for $N_7$ is
bounded below by
$$
   A(r)A(r')\left(1-\frac{B(r)+B(r')}{2.78}\right).
$$
For the first product use
$$
    A(r)A(r')\ \ge\
         l(r)u(r')+u(r)l(r')-u(r)u(r').
$$
This follows by expanding the nonnegative product
of the two upper errors and using $u\ge0$. It is
checked by [vector_lower](BitstringSieve/ThreePrimeRegion.lean).

To upper bound a penalty product $A(r)B(r)A(r')$,
apply $u$ on $r'$ and, for each $\ell$, an upper
weight on $r/\ell$ of level $D/\ell$ sifting to
$\min(z,D/\ell)$. This is a majorant since
$\ell\ge z$, and after multiplication by the
divisibility by $\ell$ its level is at most $D$.
The combined coefficient at any divisor is bounded
by its divisor function. Thus (9) applies **after
grouping the penalty weights**, with no loss from
the number of individual primes $\ell$.

Let $B_0$ be the harmonic sum of this combined
majorant on $r$. For $t=\log\ell/L$ set
$s_\ell=(d_0-t)/(d_0/4)$, so $0<s_\ell\le3$.
The upper sieve at the reduced level has harmonic
sum at most
$$
          V_Y(z)\left(\frac{2e^\gamma}{s_\ell}+o(1)\right).
$$
For $s_\ell\ge1$ this is the usual formula.
For $s_\ell<1$ apply the formula at one and use
$V_Y(D/\ell)/V_Y(z)\sim 1/s_\ell$ by Mertens.
The errors are uniform since $D/\ell\ge X^{0.001}$.
It follows by summing reciprocal primes that
$$
 \begin{aligned}
      \frac{B_0}{G V_Y(z)}
        &\le \int_{d_0/4}^{b_0}
           \left(1-\frac t{b_0}\right)\frac{d_0}{d_0-t}
                                         \frac{dt}t+o(1)\\
        &\le \log4+o(1)<1.388 ,
 \end{aligned}
$$
using $b_0<d_0$. Therefore the coefficient in the
lower bound for $N_7$ from (9), before
$\mathfrak S_h X V^2 H_X^2$, is at least
$$
       u_0\left(2l_0-u_0-\frac{2B_0}{2.78}\right)
              > \frac1{25}\big(G V_Y(z)\big)^2.
$$
The strict margin follows from
$2(1.098)-1.153-2(1.388)/2.78>1/25$.
Finally $V G V_Y(z)\sim2/(d_0 L)$. This proves
the lower bound in (10).

## 6. Scope and checks

The [finite checks](checks/test_three_prime_region.py)
include strict endpoints, a small-integer version
of the support change, the signed sieve inequality,
and the integral calculations. The Lean module
checks parts of the finite argument. Neither suite
formalizes the analytic inputs.

The remaining weight in (3) still gives two on
a three-prime member with all exponents close to
$1/3$. Its smallest pair product is then close
to $X^{2/3}$, outside (1). Even inside (1), the
weight transfer absorbs the prime-cofactor cases
by changing the composite-cofactor weights. It
does not determine the true prime-cofactor count.
The gap-two conjecture and the general statement
in [Main.lean](BitstringSieve/Main.lean) remain open.
