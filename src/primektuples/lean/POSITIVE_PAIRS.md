# A positive contribution and two possible sources of a negative sign

For every fixed positive even gap $h$ there are $\gg_h X/\log^2 X$
**actual starts** contributing at least four each to a version of
the [signed integer comparison](ROUGH_BLOCKS.md). One member has
three primes very close to $X^{1/3}$ on the log scale. The other
has between three and five primes. Either orientation works.

A negative contribution requires a divisor in one of two explicit
intervals. Even when these intervals become narrow in log scale,
[Section 5](#5-both-signs-grow-as-the-intervals-shrink) gives
at least a constant times $X/(t\log^2 X)$ starts **of each sign**
as the short exponent $t$ decreases, with $X$ sufficiently large
depending on $t$. The remaining difference between the two signs
is unresolved. In particular **this gives no positive lower bound
on the number of prime pairs**.

## 1. The comparison and the signs

Fix $X<n\le2X$, put $L=\log X$, and write $\lambda(m)=\log m/L$.
Use
$$
     W=X^{0.62},\quad T=X^t,\quad B=X^\beta,\qquad
                   0<\beta<\eta<t\le0.01 .
$$
A star requires $n(n+h)$ squarefree and free of primes through
$Y=\exp(\sqrt L)$. On a squarefree member define
$$
 \begin{aligned}
 S_Z(m)&=\sum_{d\mid m,\ d\le Z}\mu(d),\\
 D(m)&=\sum_{d\mid m,\ dW<m}\mu(d),\\
 C(m)&=\tfrac12\#\{xy=m:\ x,y\le W\},\\
 I(m)&=P(m)-D(m)+\sum_{d\mid m,\ d\le T}(\mu*\mu)(d) C(m/d),\\
 K(m)&=I(m) S_B(m).
 \end{aligned}                                                    \tag{1}
$$
Here $P$ denotes the prime indicator, $x,y$ are ordered,
and $*$ in the coefficient means Dirichlet convolution.
The formulas for $D,C$ keep the same $W$ at every argument.
The parameter $W$ is wider than in (3) of the preceding note.
Write $\simeq$ for errors $O_A(X/L^A)$ at every fixed $A$,
with dependence on fixed parameters allowed.

The three conclusions are as follows.

1. With $\Pi_h(X)=\sum_{X<n\le2X}P(n)P(n+h)$,
   $$
       \boxed{\quad\Pi_h(X)\simeq\sum_* K(n)K(n+h).\quad}          \tag{2}
   $$
   Both members of a nonzero summand have at least three
   prime factors, with all primes at most $W$ and product
   above $T$ after removing the largest two.
2. If $K(m)<0$, then $m$ has a prime at most $T$ and at least
   one of the following must occur:
   $$
       \boxed{\qquad
          \exists d\mid m:\ B<d\le T
          \qquad\text{or}\qquad
          \exists d\mid m:\ \frac{m}{TW}\le d<\frac mW .
       \qquad}                                                   \tag{3}
   $$
   In particular the second interval has log width $t$ in
   units of $L$, independently of the product of the small
   primes. Equality at the left endpoint matters.
3. For each orientation $v,w$ of $n,n+h$ there is a set of
   $\gg_h X/L^2$ starts on which $K(v)=2$, $K(w)\ge2$,
   and all primes exceed $X^{0.0475}$. Section 4 gives a
   constant and the specific factor ranges.

One may impose the true roughness restriction through $X^{1/s}$
in (2) with the additional error of
[the band argument](ROUGH_BLOCKS.md#2-passing-from-individual-divisor-tests-to-a-roughness-condition)
at exponent $\eta-\beta$. The family in conclusion 3 survives
unchanged for $s\ge22$. The constants in the roughness error
can deteriorate as $\eta-\beta$ shrinks.

## 2. Checking the wider cutoff

Use the [marked integer calculation](INTEGER_MARKS.md#7-prescribing-additional-divisors-of-fixed-power-size)
with both original small parts equal to one, and prescribed
$Y$-rough divisors $v_i\le X^\eta$. It gives
$$
 \sum_{v_1,v_2}
 \left|\sum_{\substack{*\\v_1\mid n,\ v_2\mid n+h}} I(n)I(n+h)
          -\mathbf1_{v_1=v_2=1}\Pi_h(X)\right|\ll_A X/L^A .       \tag{4}
$$
Here are the changes in the estimates in
[Section 7.1 of that calculation](INTEGER_MARKS.md#71-changes-to-the-proof).
The short modulus is bounded by $3X/W$ and the longer one by
$U=TW\le X^{0.63}$. The cutoff for the one-variable harmonic
sum is at least $X^{0.38-\eta}$, the two-variable Möbius
cutoff at least $X^{t-\eta}$ and the lower endpoint of the
free variable at least $X^{0.38-t-\eta}$. They are all fixed
positive powers. The central range is nonempty since $W^2>3X$.

* The rounding bound for two short divisors has exponent
  $2(0.38+\eta)+o(1)\le0.78+o(1)$.
* The rectangle error with at least one pair of free factors
  has exponent at most
  $3\eta+t+\tfrac32(0.62+t)+o(1)\le0.985+o(1)$.
* With a prime, the short modulus has exponent at most
  $0.38+\eta+o(1)<1/2$. In the free sum the outer modulus
  factor has exponent at most $t+\eta+o(1)<0.03$, and
  multiplying by the prefix bound $W$ still gives exponent
  below $0.65$. The moving endpoints exceed $X^{0.35}$.
  These margins suffice for the same
  [free-modulus estimate](TWO_COMPOSITE_DIVISORS.md#52-the-free-factor-of-the-longer-modulus).

Thus (4) holds, and (2) follows by expanding the two $S_B$.
The support follows from the
[direct identity](TWO_COMPOSITE_DIVISORS.md#82-direct-proof-of-support)
as $T^2 W<X$.

For the additional roughness assertion, multiply by a further
test $d\mid n(n+h)$ with $d\le X^{\eta-\beta}$ and split it
across the two members. Combine with the $S_B$ indices by least
common multiples. Each resulting index is at most $X^\eta$.
Multiplicity is divisor bounded. Truncate it at a sufficiently
large log power in (4). In the discarded sums the multiplicity
and all absolute weights per start are at most a fixed power of
$\tau(n(n+h))$, and that divisor function must exceed a large
log power. Its moments bound the discarded mass to the required
precision. Only unit indices can give the main term. This gives
the hypothesis of the band argument for $K(n)K(n+h)$, which is
bounded on the sample by a fixed constant to the power
$\omega(n(n+h))$.

## 3. Signs on a single member

### 3.1. No prime through T

Here $S_B=1$. The prime and semiprime cases have weight zero.
For a composite with $k$ primes the
[integer formula](TWO_COMPOSITE_DIVISORS.md#83-weights-on-products-of-a-few-primes)
reduces to
$$
         I(m)=2^{k-1}-2N_+(m),\qquad
         N_+(m)=\#\{d\mid m:\ \mu(d)=1,\ d<m/W\}.                 \tag{5}
$$
There are $2^{k-1}$ subsets of even size. Pair them so their
two products cannot both be below $m/W$. For even $k$ use
complements. For odd $k\ge5$ complement and then toggle the
smallest prime $p$. This permutes the even subsets, and
the two products multiply to at least $m/p\ge m^{4/5}$.
This exceeds $(m/W)^2$ for large $X$ since $W>m^{3/5}$.
Thus $2N_+\le2^{k-1}$. A triple has weight zero or two
by the support rule and (5). This proves nonnegativity
throughout this case.

There is a useful sufficient condition for strict positivity.
Write $m=p q r$, with $p,q$ distinct primes, $q$ the smallest
prime, and
$$
                       m/W\le p q\le W .                         \tag{6}
$$
An even divisor containing $p$ must also contain another
prime at least $q$, so it is too large for $N_+$. Of the four
divisors $d,qd,pd,pqd$ above each $d\mid r$, the sole remaining
candidate is $e(d)=d$ for $\mu(d)=1$ and $e(d)=qd$ otherwise.
Hence
$$
          I(m)=2\#\{d\mid r:\ e(d)\ge m/W\}\ \ge 2,              \tag{7}
$$
as $r\ge m/W$ by (6). This holds for arbitrary factor count.

### 3.2. Exactly one prime through T

For comparison take $m=pR$ with just $p\le T$.
There is an exact negative sign before multiplication by $S_B$:
$$
        I(m)=-2\#\{d\mid R:\ \mu(d)=1,\ R/W\le d<m/W\}.           \tag{8}
$$
Indeed in the general version of (5) there is one correction
$-2C(R)$. By complementary pairing $2C(R)$ equals
$2^{k-1}-2\#\{d\mid R:d<R/W\}$. In $N_+(m)$ the divisors
containing $p$ correspond to odd subsets of $R$ below $R/W$.
Their contribution cancels, leaving (8). If $p\le B$ then
$K(m)=0$.

### 3.3. Any number of primes through T

Suppose there is a prime $p\le T$ but no divisor in
$[m/(TW),m/W)$. Then
$$
                       I(m)=C(m) S_T(m).                         \tag{9}
$$
To see this, pair $d$ with $pd$ in $D(m)$ for $d\mid m/p$.
A change in the cutoff would place $d$ in the forbidden
interval, so $D(m)=0$.

For $s\mid m$, $s\le T$, write an arbitrary divisor of $m$
as $du$ with $d\mid m/s$ and $u\mid s$. Then
$$
      m/(sW)\le d\le W \quad\Longleftrightarrow\quad
                      m/W\le du\le W .                           \tag{10}
$$
In the forward direction the missing interval forces
$d\ge m/W$. Apply the same observation to the complementary
divisor $m/(sd)$ to obtain $sd\le W$. The converse follows
from $1\le u\le s$. Thus $C(m)=\tau(s)C(m/s)$, and
$(\mu*\mu)(s)=\mu(s)\tau(s)$ on squarefree inputs.
This proves (9). When the first interval of (3) is empty
too, $S_B=S_T$, giving $K=C S_T^2\ge0$. This proves (3).

## 4. A lower bound on the actual positive contribution

Write $v=abc$ and $w=pqr$, where **$a,b,c,p,q$ are prime**,
in either orientation. Impose
$$
 \begin{array}{ll}
     0.335<\lambda(a)\le0.336, &0.331<\lambda(b)\le0.332,\\
     0.333<\lambda(p)\le0.334, &0.0475<\lambda(q)\le0.048 .
 \end{array}                                                     \tag{11}
$$
This gives $0.332<\lambda(c)<0.335$ and
$0.618<\lambda(r)<0.620$ for large $X$.
In particular $b<c<a$. Put
$$
 \begin{aligned}
 \rho&=0.231,\qquad z=X^{\rho/4},\qquad \sigma=0.230,\\
 A_0&=\int_{0.335}^{0.336}\int_{0.331}^{0.332}
                            \frac{dy\,dx}{xy(1-x-y)},\\
 H_0&=\log(0.334/0.333)\log(0.048/0.0475),\\
 c_0&=0.03\cdot 2 A_0 H_0/\rho\approx 2.20204\cdot10^{-10}.
 \end{aligned}
$$
Count factorizations on the starred sample with **at most
three primes in $r$, each at least $z$**. With $\mathfrak S_h$
the singular series, the count is at least
$$
                 (c_0-o(1))\mathfrak S_h X/L^2 .                 \tag{12}
$$
The following verifies the necessary distribution and the
small positive margin.

### 4.1. The distribution range

For any coefficients $|\xi_d|\le\tau(d)^k$ with fixed $k$,
write $R(d)=\mathbf1_{P^-(d)>Y}$ including $R(1)=1$,
$V=\prod_{\ell\le Y}(1-1/\ell)$ over primes. Let $A_X$ count
the triples in (11) in the $v$ interval, and
$H_X=\sum_{p,q}1/(pq)$ with those cuts. By the prime number
theorem and partial summation, $A_X\sim A_0 X/L$,
$H_X\to H_0$. With $r$ unrestricted apart from the starred
sample and (11), we have
$$
 \sum_{\substack{*\\v=abc,\ w=pqr}}
          \sum_{\substack{d\mid r\\d\le X^\rho}}\xi_d
   \simeq \mathfrak S_h V A_X H_X
          \sum_{d\le X^\rho}\frac{R(d)\xi_d}{d}.                 \tag{13}
$$

Use the [five-prime distribution proof](FIVE_PRIMES.md#2-proof-of-the-distribution-estimate)
with a different order of the modulus factors. Expand roughness
on $w$ by short markers $j\le X^{o(1)}$ on primes through $Y$
not dividing $h$, and restrict $d$ to $R(d)=1$. Omit
squarefreeness at the usual square-divisor cost. The resulting
condition is
$$
              a\cdot(bc)\equiv v-w\pmod{p\cdot(dj)\cdot q}.
$$
This uses the product modulus even when $p$ or $q$ divides $d$.
The marker and $d$ recover uniquely from $dj$. Apply
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
on dyadic blocks with
$$
         N:a,\qquad M:bc,\qquad Q_1:p,\quad Q_2:dj,\quad Q_3:q.
$$
Both fixed nonzero residues are allowed. The coefficient on $bc$
is bounded by one by the ordering, and the prime coefficient
on $a$ satisfies the required rough support and Siegel–Walfisz
condition by the argument for the five-prime estimate.
Writing $u,x,y',z'$ for the exponents of $N,Q_1,Q_2,Q_3$,
the three bounds with strict margins are
$$
            x<u,\quad 2u+y'+2z'<1,\quad 2u+5y'+2z'<2.
$$
Before marker and rounding losses the comparisons are
$0.334<0.335$, $0.999<1$ and $1.923<2$.
Even changes up to $0.0001$ per exponent allow
$\epsilon=10^{-5}$ in the cited inequalities.

The varying product interval $abc$ is handled by rectangles
of relative mesh $L^{-J}$ in $a,bc$. The discarded strips
contain $O(X/L^J+1)$ possible integers with divisor-bounded
weights and hence are negligible on taking $J$ sufficiently
large by Cauchy and divisor moments. Model strips have the
same bound up to log powers by uniqueness and harmonic sums.
Truncate $\xi_d$ at a large log power before the application
and rescale. The absolute count and model per $d$ cost
$O(XL^{O(1)}/d)$ with unit coefficients by counting multiples
of $pqdj<X^{0.62}$, so higher harmonic divisor moments control
the discarded part.

In the model there is one possible overlap between the
large primes of $v$ and the modulus. The prime $p$ can equal
$c$. For each $v$ this costs $O(X^{-0.333} L^{O(1)})$ in the
reciprocal sums, which is negligible. The primes of $d,j,q$
are smaller than every prime of $v$. Now replace
$1/\varphi(pqdj)$ by $(1+O(L/Y))/(pqd\varphi(j))$.
Summing the markers gives $\mathfrak S_h V$ up to negligible
error as in [the fixed-gap calculation](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).
This proves (13).

### 4.2. The weighted sieve

Use the [linear sieve with a penalty](FIVE_PRIMES.md#4-a-lower-bound-with-one-cofactor-left-to-sieve),
based on [Cai and Lu, Lemmas 4 and 5](https://www.impan.pl/shop/en/publication/transaction/download/product/81949#page=5).
For $r$ free of primes below $z$ put
$$
       J(r)=\sum_{\substack{\ell\mid r,\ \ell\ {\rm prime}\\
                                  z\le\ell<X^\sigma}}
                  \left(1-\frac{\log\ell}{\sigma L}\right).
$$
If $r$ has at least four factors, squarefreeness gives
$J(r)\ge4-0.620/0.230>1.30$. Thus
$\mathbf1_{P^-(r)\ge z}(1-J(r)/1.30)$ minorizes the desired
indicator, setting the product to zero on unsifted inputs.

Use the lower sieve at $z$ of level $X^\rho$, and for
each $\ell$ in the penalty use the upper sieve on $r/\ell$
at $\min(z,X^\rho/\ell)$ with level $X^\rho/\ell$.
These give combined divisor coefficients supported through
$X^\rho$ and bounded by a fixed divisor power, as required
in (13). The dimension-one densities are $1/\ell$ above
$Y$. In units of
$$
        G=\tfrac12 e^\gamma\prod_{Y<\ell<z}(1-1/\ell),
$$
the lower harmonic sum is at least $\log 3-o(1)$.
Before division by $1.30$ the upper penalty is at most
$$
 \int_{\rho/4}^\sigma
       \left(1-\frac{x}{\sigma}\right)
              \frac{\rho}{\rho-x}\frac{dx}{x}+o(1)
                  \le\log 4+o(1).
$$
Indeed the upper linear sieve parameter is between one and
three, the remaining level exponent is at least $0.001$,
and $\sigma<\rho$. These are the same uniform bounds as in
[the derivation of the penalty integral](THREE_PRIME_REGION.md#52-penalizing-cofactors-with-eight-or-more-factors).
The resulting margin is at least
$1.098-1.388/1.30>0.03$ for large $X$.
Mertens' estimate gives $VG\sim 2/(\rho L)$, proving (12).

### 4.3. Returning to distinct starts

The triple $v$ is uniquely ordered. The prime $q$ is smallest
in $w$ because $\rho/4=0.05775>0.048$. There are at most
two choices of $p$ since after selecting one, $r$ cannot
contain two more primes exceeding $X^{0.333}$. Thus the
number of distinct starts is at least half the lower bound
in (12).

Every prime here exceeds $T$, so $S_B=1$. The triple has
$I(v)=2$, and $w/W\le pq\le W$ follows from $r<W$ and
$\lambda(pq)\le0.382$. Equation (7) gives $I(w)\ge2$.
Consequently, using just **one** orientation, the positive
part satisfies
$$
    \boxed{\quad \sum_* \max(K(n)K(n+h),0)
              \ \ge\ (2c_0-o(1))\,\mathfrak S_h X/L^2 .\quad}     \tag{14}
$$

## 5. Both signs grow as the intervals shrink

There is a stronger obstruction to estimating the negative
part by absolute values. Fix $0<\theta<1$ and put
$\beta=\theta t$, $\eta=(1+\theta)t/2$. For **each** sign,
for all sufficiently small fixed $t>0$ and all sufficiently
large $X$ depending on $t$,
$$
 \boxed{\quad
   \#\{n\text{ on the starred sample}:\ \pm K(n)K(n+h)\ge4\}
                   \gg_{h,\theta}\frac{X}{t L^2} .\quad}          \tag{15}
$$
In the negative case one can require that **neither member**
has a divisor in the second interval of (3). The negative
sign is then caused solely by the change from $S_B$ to $S_T$.
The implicit lower constant is independent of $t$.
The order of limits is important.

### 5.1. Two families

Use $v=abc$ as before but now take
$$
     0.395<\lambda(a)\le0.396,\qquad
     0.300<\lambda(b)\le0.301 .
$$
Thus $0.303<\lambda(c)<0.306$ for large $X$.
In particular $v$ avoids both intervals of (3) and has
weight two. Write $w=p q r$, $p$ prime,
$0.390<\lambda(p)\le0.391$. Use the following two choices.

* For the positive sign take $q$ prime with
  $0.040<\lambda(q)\le0.041$.
* For the negative sign put $u=\max(1/2,\theta)$, take
  $q=\ell_1\ell_2$ with primes in the disjoint bands
  $$
           ut<\lambda(\ell_1)\le\sqrt u\,t,\qquad
           \sqrt u\,t<\lambda(\ell_2)\le t.
  $$
  Both primes exceed $B$ and their product exceeds $T$.

Fix a large constant $A_1>1$ independently of $t$. Take
$\delta=A_1 t$ and let $t$ be sufficiently small that
$\delta<10^{-4}$. Require $P^-(r)\ge X^\delta$.
For either choice, before any additional divisor exclusions,
the number of factorizations is at least
$$
    (c_\pm-o_t(1))\frac X{\delta L^2},\qquad
    c_\pm=\tfrac12\log(3)\,\mathfrak S_h\,A_1' H_\pm ,             \tag{16}
$$
where $A_1'$ is the integral defining $A_0$ with the new
intervals for $a,b$, and
$$
 H_+=\log(0.391/0.390)\log(0.041/0.040),\qquad
 H_-=\log(0.391/0.390)\tfrac14\log^2(1/u).
$$
In particular neither coefficient depends on $A_1$ or $t$.

Indeed (13) applies at $\rho=4\delta$ with $q$ a single
modulus variable even in the second case. Its coefficient
is bounded by one by unique factorization and disjointness
of the bands. The comparison $0.391<0.395$ is strict, and
$2(0.396)+5(4\delta)+2(0.041)<0.88$ gives both other
inequalities. The model coprimality is automatic with the
new ranges. The same lower sieve at parameter four, with
no penalty, now gives (16). Here $o_t(1)$ allows dependence
also on the other fixed parameters. For fixed $t$ all
selected primes eventually exceed $Y$.

In the first family no prime of $w$ is at most $T$ and
$p>w/W$ by itself. Thus no small even divisor can contain
$p$, irrespective of which prime is smallest. The same
count as in (7) works with the specified $q$ since
$pq\le W$. This proves $K(w)\ge2$. There are at most two
choices for $p$ and at most 25 for $q$ for large $X$,
a bounded multiplicity independent of $t$.

In the second family the only primes of $w$ through $T$
are $\ell_1,\ell_2$. Hence $S_B=1$ and $S_T=-1$. Moreover
$p$ is a central divisor, so $C(w)\ge1$. Once the second
interval of (3) is excluded, (9) gives $K(w)=-C(w)$.
In fact $C(w)\ge2$ since both $p$ and $p\ell_1$ are
central and below $\sqrt w$, with distinct complements.
There are at most two choices of $p$ and the small primes
are determined.

### 5.2. Removing the second interval in the negative family

For clarity, we bound the number of lost factorizations by
$$
             O_{h,\theta}\left(\frac{t X}{\delta^2 L^2}\right) . \tag{17}
$$
The implied constant is independent of $A_1$ and $t$.
A divisor in $[w/(TW),w/W)$ cannot contain $p$. After
removing its part in $q$, it leaves a divisor $e$ of $r$
with
$$
               X^{0.38-3t}\le e\le 3X^{0.38},
                    \qquad P^-(e)\ge X^\delta .
$$
An elementary upper sieve gives
$$
        \sum_{e\ \mathrm{as\ above}}\frac1e\ll \frac{t}{\delta}.
$$
Indeed on each dyadic block of length $E$ the count is
$\ll E/(\delta L)$ by the
[short upper sieve](COMPOSITE_TUPLES.md#52-an-estimate-with-one-prescribed-product)
with one linear form, or by the square argument below.
There are $O(1+tL)$ blocks and $tL$ eventually exceeds one.

For fixed $p,\ell_1,\ell_2,e$ write $M=pqe$ and $r=e k$.
Then $M<X^{0.80}$ for large $X$, and the count of $k$ is
$$
      \ll_h \frac X{M\delta L^2}
$$
by sieving $k$ through $X^\delta$ (with the upper endpoint
excluded) and $Mk\pm h$ through $X^{10^{-4}}$. Both are
necessary conditions. To check uniformity, use the
[Selberg square bound](EVEN_PAIRS.md#33-the-upper-sieve)
with divisor level $X^{1/20}$. Omit primes dividing $2h$.
At each other prime the number of excluded residues is
at most two. Except at primes dividing $M$, it is two
up to the smaller cutoff and one above it. The Euler cost
of the exceptions is bounded since all primes of $M$ are
at least $X^{\min(ut,\delta)}$ and, for each fixed $t$,
$M/\varphi(M)\to1$ uniformly over these choices. Hence the
pass product is $\ll_h 1/(\delta L^2)$ by Mertens. The
mean log divisor under the sieve product is at most
$2\cdot 10^{-4}L+O(1)$, so at least half the mass fits
the level. The total rounding cost $X^{1/10+o(1)}$ per
progression is absorbed as $X/M>X^{0.20}$. The one-form
estimate for $e$ works with the same level.

Sum over $e$ and the three primes using their bounded
harmonic masses. This proves (17). Its ratio to the main
scale of (16) is $O_{h,\theta}(1/A_1)$. Choose $A_1$ large
first, then take $t$ small. The remaining starts prove (15).

## 6. The remaining cancellation

The prime-pair count is $O_h(X/L^2)$ by the same upper
sieve on the two forms $n,n+h$. Thus (2) and (15) force
cancellation of all but an $O_{h,\theta}(t)$ fraction
of the absolute mass, even without any conjecture. This
relative cancellation alone cannot identify the remainder
at scale $X/L^2$. The lower bound (15) also rules out a
uniform negligible bound for the negative part based only
on shrinking the widths in (3). It holds for a fixed ratio
$\beta/t$, leaving open other choices of that ratio or of
the weights.

The [smooth comparison](PROFILE_BIAS.md) computes the extra main
term when the two Möbius cutoffs are averaged independently. It
also gives choices with zero correction and overlapping transitions.

The [Lean file](BitstringSieve/PositivePairs.lean) checks
the four-divisor argument, the paired-sum inequality,
strip comparisons and numerical margins. The [finite tests](checks/test_positive_pairs.py)
check the signs directly from (1), including negative examples.
The distribution and sieve estimates above are mathematical
arguments for review, outside Lean.
