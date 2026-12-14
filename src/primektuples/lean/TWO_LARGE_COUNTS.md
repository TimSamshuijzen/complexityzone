# The cutoff discrepancy on two members with many prime factors

The [calculation with a genuine prime](PROFILE_BIAS.md#71-a-single-limit-with-growing-factor-count)
finds a large difference between two almost identical smooth
profiles. We can make both members carry that difference and
locate the leading term where **both** have more than a growing
number of prime factors. The argument works with every difference
fixed, in particular $h=2$.

There is a second result about the prime-pair comparison itself.
On the part of the sample where both members have few factors,
the two different choices of profiles are interchangeable even
at prime-pair precision. Their unrestricted signed counts are
very different.

## 1. Statement

Use $L=\log X$, $\lambda(m)=\log m/L$ and $Y=\exp(\sqrt L)$.
Let $X<n\le2X$ and let $v,w$ be $n,n+h$ in either order with
$h>0$ fixed and even. The star restricts their product to be
squarefree and free of primes through $Y$. Recall
[the weights and their densities](PROFILE_BIAS.md#1-statement),
with $W=X^{0.62}$. Use the two profiles of
[Section 7.1](PROFILE_BIAS.md#71-a-single-limit-with-growing-factor-count)
there, based on a fixed smooth probability density $g$ and
$0<b<R<1/210$. In particular $\epsilon=L^{-1/8}$ and the
profiles average the functions $(1-x/u)_+$ over transition
locations $u$ within $\epsilon$ of $b$, to its left for $A$
and to its right for $B$. Write
$$
 \begin{aligned}
    U &=K_{A,A},\qquad V_1=K_{A,B},\qquad J=U-V_1,\\
    \kappa &= \frac{0.24+b}{2b}\int_0^1 g(u)^2\,du>0,\qquad
    k=\lfloor (\log L)/100\rfloor .
 \end{aligned}
$$
Call a member low if $\omega(m)\le k$ and high otherwise.
This terminology concerns only the number of prime factors.

For either $F=U$ or $F=J$,
$$
 \boxed{\quad
     \sum_{\substack{*\\v,w\ \mathrm{high}}}F(v)F(w)
         \sim \kappa^2\,\mathfrak S_h\, X/L^{7/4}.
 \quad}                                                          \tag{1}
$$
These are signed sums. The one-member restrictions excluded
from (1) are estimated with signs retained. When both members
are low, we have the stronger absolute bound
$$
   \sum_{\substack{*\\v,w\ \mathrm{low}}}
       |U(v)U(w)-V_1(v)V_1(w)|=o(X/L^2).                         \tag{2}
$$
In contrast, without factor-count restrictions the comparison
for $V_1$ is $\sum_* V_1(v)V_1(w)=\Pi_h(X)+o(X/L^2)$.
Nothing here evaluates that remaining count. The scale of (1)
is larger by a factor $L^{1/4}$ than the prime-pair scale.

## 2. A transfer with an additional weight

Let $Z=K_{A',B'}-P$ where the profiles are any of the pairs
above, and let $H$ be its **full density**
[(4) of the smooth comparison](PROFILE_BIAS.md#2-keeping-the-full-main-term-in-the-marked-count).
Thus $H$ includes roughness on the $w$ side. Write
$\simeq$ for errors $O_N(X/L^N)$ for every fixed $N$.
We need the formula
$$
    \boxed{\quad \sum_* G(v)Z(w)
          \simeq \mathfrak S_h \sum_v G(v) H(w).\quad}            \tag{3}
$$
The sum on the right is over the original interval of starts.
In (3) the weight $G$ is supported on squarefree $Y$-rough
members. We first prove it for multiplicative $G$ with
$|G(p)|\le C$ and values on primes constant on the intervals
of a partition satisfying the spacing in
[Fouvry and Tenenbaum, Definition 1.1](https://arxiv.org/pdf/2004.04766#page=5)
for periodicity modulus one and fixed parameter. We require
at most a fixed log power of intervals up to $3X$. These
assumptions imply $|G|\le\tau_K$ for a fixed integer $K$.
We then allow $G$ to be any of $U,V_1,J$ multiplied by
an arbitrary bounded function of $\omega(v)$.

### 2.1. The short modulus

Here is the small-modulus input for the multiplicative weights.
For $a=v-w=\pm h$, $q\le X^{0.40}$ coprime to $a$ and any
fixed interval $\mathcal I$ of possible $v$, the sum over $q$
of the absolute values of
$$
       \sum_{\substack{v\in\mathcal I\\ v\equiv a\bmod q}}G(v)
           -\frac1{\varphi(q)}
                    \sum_{\substack{v\in\mathcal I\\(v,q)=1}}G(v)  \tag{4}
$$
is $\ll_N X/L^N$ for every $N$, uniformly in the interval.
For prime $v$ apply Bombieri–Vinogradov with endpoints on
each partition interval. For composite $v$ separate its least
prime $p$ and write $v=pm$ with $p<P^-(m)$, $m>1$. The strict
inequality is exact since only squarefree $v$ count.

Use [the large sieve calculation for products](SHIFTED_OBSTRUCTION.md#4-distribution-lemma-for-the-remaining-cycles)
on dyadic ranges $P_0,M_0$ with $P_0M_0\asymp X$ and both
$\gg Y$. For small nonprincipal conductors through $L^B$
fix $m$. The conditions on $p$ give one interval intersected
with the partition. The [Siegel–Walfisz bound](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)
saves arbitrary powers of $L$, since $\log P_0\gg\sqrt L$,
and the primes to exclude from an imprimitive character
cost $O(L)$ per $m$. The count of characters of such
conductors per modulus and the number of partition intervals
are bounded by fixed log powers.

For larger conductors separate the product constraint as in
the cited calculation. Separate also $p<P^-(m)$ by discrete
Fourier expansion of the interval of positive differences
$P^-(m)-p$ modulo an integer greater than $10X$. Its sum
of absolute Fourier coefficients is $O(L)$ by the geometric
sum bound. Each resulting phase multiplies a sequence by
unit scalars. The squared norms cost $O(P_0)$ and
$O(M_0 L^{O(1)})$ by divisor moments. Consequently the
normalized bound for primitive conductors in $(T,2T]$
is at most
$$
          L^{O(1)}(1/T+1/\sqrt{P_0}+1/\sqrt{M_0}+T/\sqrt X).
$$
Take $B$ sufficiently large. This proves (4).

### 2.2. The free sum and its mean

For the term with two free factors we instead use
[Fouvry and Tenenbaum, Theorem 1.5](https://arxiv.org/pdf/2004.04766#page=7).
It estimates (4) for moduli $s q$ after summing freely over
$q\le Q$, with absolute values **outside** this sum and
then summation over $s\le S$. Its sufficient size conditions
here are $S\le X^{1/105-\gamma}$ and $SQ\le X^{1-\gamma}$
with some fixed $\gamma>0$. We must account for both short
divisors when applying it.

For this reason in the present application to (3) we take
$$
                       \boxed{\,2R<1/105\,}.                     \tag{5}
$$
This is the reason for the smaller upper endpoint on $R$
in Section 1. The previous [profile computation](PROFILE_BIAS.md)
without the extra weight still holds through $0.01$.

In detail, expand $Z=(E_{A'}-D)S_{B'}$. In both terms
prescribe the rough divisor $d\le X^R$ from $S_{B'}$.
Expand the roughness conditions on $w$ by short markers
of length $X^{o(1)}$ as in
[the free-factor comparison](ROUGH_BLOCKS.md#42-the-short-divisor-and-the-two-free-factors).
Squarefreeness can be relaxed at negligible cost, retaining
the split of $d$ between factors. All changes on starts with
a large square or excess marker hits are negligible with
divisor powers by the same Cauchy argument. For $D$ the
modulus is at most $3X^{0.38+R+o(1)}$, so (4) applies.

For $E_{A'}$ write $w=rxy$ and $d=d_r d_x d_y$. The short
variable satisfies $d_r\mid r\le X^R$ and is kept rough.
Use markers $c,e$ on $x,y$ respectively. With $x=c d_x q$
the outer factor of the modulus is $s=r c e d_x d_y$,
of size at most $X^{2R+o(1)}$. The other factor $q$ is
free in the interval
$$
          \frac{w}{r c d_x W}\le q\le\frac W{c d_x}
$$
apart from coprimality with $h$. The upper endpoint is at
most $X^{0.62}$ and the lower exceeds $X^{0.36}$ for large
$X$. Thus (5) gives the two required power margins.
Use the same relative log grid and start-interval partition
as for (11) in the cited free-factor comparison.

Here are details on the costs of introducing $G$.

* On the arithmetic side with unit weight the number of
  changed representations in the grid argument is
  $O(XL^{O(1)-J})$ for relative spacing $L^{-J}$.
  Each start has at most a fixed divisor power of assignments
  since the changed divisibilities are still exact.
  Use Cauchy and divisor moments to insert $G$ before
  choosing $J$. On the model side first use intervals of
  length $\asymp X/L^J$ in the start variable. The sum of
  $|G|$ over such an interval is at most its length times
  a fixed log power, uniformly for each fixed $J$. This
  follows for $\tau_K$ by deleting a largest factor in the
  ordered product and summing over the other factors up to
  $(3X)^{1-1/K}$, with the rounding term absorbed. The
  remaining reciprocal sums on the changed strips are the
  same as before.
* Truncate multiplicities on an outer factor $s$ at a large
  power of $L$, likewise at a modulus in (4). In arithmetic
  sums a discarded occurrence requires a large divisor
  function of $w$ since $s\mid w$. Its cost is negligible
  using higher divisor moments on starts. For the model,
  use higher harmonic divisor moments and
  $\sum_{v\asymp X}|G(v)|\ll XL^{O(1)}$. All remaining
  rescaling and grid losses are fixed log powers.
* Inside the reduced-residue means the condition that $v$
  be coprime to the modulus can be removed. For fixed $v$
  any common prime exceeds $Y$, and imposing this prime in
  the reciprocal sum over moduli costs a factor
  $O(L^{O(1)}/Y)$ with divisor powers allowed. For example
  $\sum_{j\le X,\ p\mid j}\tau(j)^C/j\ll_C L^{O_C(1)}/p$
  by writing $j=pj'$. Sum over the $O(L)$ prime factors
  of $v$ and use the absolute moment bound for $G$.

We may now carry out the reciprocal sums for each fixed $v$.
They are exactly the mixed sums in
[the derivation of the full density](PROFILE_BIAS.md#2-keeping-the-full-main-term-in-the-marked-count).
The density of small-prime exclusions on $w$ given a unit
at $v$ is $\mathfrak S_h V$ up to negligible error, where
$V=\prod_{p\le Y}(1-1/p)$. The free harmonic sum supplies
the second $V$ in (4) there. No prime number theorem on
$v$ is needed because we keep its individual $G(v)$.
This proves (3) for the multiplicative weights.

## 3. Incorporating the factor count

Let $G(v)$ be one of $U(v),V_1(v),J(v)$ multiplied by
an arbitrary complex number of modulus at most one depending
on $\omega(v)$. Restrict throughout to squarefree $Y$-rough
$v$. We show how to approximate $G$ to the precision of
(3) with a fixed log power of multiplicative weights from
Section 2, of bounded coefficients. This avoids applying a
distribution theorem to an individual choice of all the
prime factors of $v$.

For $K_{A,B}$ use $P+(E_A-D)S_B$.

* On the interval, $P$ is the multiplicative test allowing
  only primes greater than $X^{3/4}$. The factor count is
  then one.
* In $D S_B$, assign each prime either to the Möbius divisor
  or its complementary factor, and independently either to
  the divisor of $S_B$ or its complement. Record the sign
  for each Möbius choice and the summed log sizes of the
  indicated products. The condition in $D$ is that the
  complement exceed $W$.
* In $E_A S_B$, use four choices from the two Möbius factors
  and the two free variables, and two independent choices
  for $S_B$. The former determine the short product for $A$
  and both individual free factors to be compared with $W$.
  There is also the global factor one half.

Round each prime exponent down on the uniform grid
$i/\lceil L^j\rceil$. Use one zero-weight interval through
$Y$. Merge the first partial bin above $Y$ with the next
full bin to keep the required boundary spacing, assigning
the bottom merged bin the value at the grid point just
below $\lambda(Y)$. There is just one zero-weight interval
from two through $Y$ and the regular grid can continue
beyond $3X$. For sufficiently large fixed spacing parameter
in [Definition 1.1](https://arxiv.org/pdf/2004.04766#page=5)
the boundary ratios above $Y$ are admissible, since
$\log Y=\sqrt L$ and successive log lengths are
$\gg L^{1-j}$. Values on primes above the relevant range
may also be extended constantly.

There are $O(L)$ prime factors, so the error in any exponent
sum is $O(L^{1-j})$. The profiles are uniformly Lipschitz.
A change in a sharp comparison requires a divisor within
relative distance $O(L^{2-j})$ of $W$. Counting multiples
bounds the number of such $v$ by $O(XL^{2-j}+X/W)$.
Cauchy with divisor moments bounds all weighted errors
by $O_N(X/L^N)$ on choosing $j$ sufficiently large. This
applies on both sides of (3) since $Z$ is divisor bounded
and $H$ is bounded by a fixed log power.

Each prime in each role now contributes a vector of integer
grid coordinates and an extra coordinate one for the factor
count. Add them in a product of cyclic groups of orders
larger than the maximum possible coordinate sums. There
are only boundedly many coordinates and the group size
is $L^{O_j(1)}$. The remaining function of the aggregate
coordinates includes the sharp cuts, the profiles and the
arbitrary factor-count weight. Expand that bounded function
in additive characters of this finite group. Each normalized
Fourier coefficient is bounded. For a character $\chi$,
summing the choices of roles on squarefree $v$ gives exactly
$$
      \prod_{p\mid v}\left(\sum_i a_i\chi(z_{p,i})\right),
$$
where $i$ runs through the roles, $a_i$ is the local sign
and $z_{p,i}$ the indicated vector. Each local value is
bounded by eight, constant on the prime intervals and set
to zero on higher prime powers. Apply (3) to these weights
with the log saving chosen after $j$. For clarity the order
of choices is to fix the final saving, then the rounding
mesh, then the required multiplicative-weight precision,
then the internal grid and truncation in Section 2 and
finally the savings in the distribution theorems.
This proves the extension of (3).

## 4. Bounding the slices

For any of $F=U,V_1,J$, set $a_F=1$ for $U,V_1$ and
$a_J=\sqrt\epsilon$. On a low member put
$u=\lambda(P^-(v))$. The argument of
[the low-count estimate](PROFILE_BIAS.md#7-a-large-discrepancy-against-a-genuine-neighboring-prime)
gives
$$
             |F(v)|\ll_b 8^k a_F\sqrt u .                        \tag{6}
$$
Indeed the smallest-prime pairing gives $O_b(2^k u)$
for one $S$ and $O_b(2^k\min(u,\epsilon))$ for their
difference. The other factor costs $O(4^k)$.

For the same weights, summing on the indicated rough
squarefree members, we have
$$
 \begin{aligned}
 \sum_{v\ \mathrm{low}} |F(v)|
     &\ll k^2\,32^k a_F X/L,\\
 \sum_{*,\,v\ \mathrm{low}} |F(v)|P(w)
     &\ll k^2\,32^k a_F X/L^2,\\
 \sum_{*,\,v,w\ \mathrm{low}} |F(v)F'(w)|
     &\ll k^2\,32^{2k} a_F a_{F'} X/L^2 .                        \tag{7}
 \end{aligned}
$$
Here $F'$ denotes a separately chosen weight from the same
list. In the first sum no roughness condition is needed on
$w$. For the first two estimates use the same proof as for
(12) of the smooth comparison, sieving one form or two.
For the last one give each member its own band index $j_i$
with smallest exponent in $(2^{-j_i-1},2^{-j_i}]$,
extending band zero up to two. Select on each member the
product $d_i$ of all primes through $X^{1/(1000k)}$.
Each $d_i\le X^{1/1000}$. These divisors are coprime
because of the star.

The starts fixed by $d_1,d_2$ lie in a single progression.
On the progression the two remaining cofactors are linear
forms with slopes $d_2,d_1$. At primes away from $2h d_1 d_2$
they exclude two distinct classes. The same Selberg square
upper bound gives $O_h(k^2 X/(d_1d_2 L^2))$ starts after
sieving both. Primes of $d_1d_2$ have bounded Euler cost by
roughness. Summing the reciprocal divisors in each band
costs $O(4^k 2^{j_i/4})$, and each square root in (6)
contributes $O(2^{-j_i/2})$. The two geometric sums prove
(7). The estimates remain uniform for $k\le\log L$.

For (2) expand the difference as
$J(v)U(w)+V_1(v)J(w)$. Use a slight sharpening of (6)
on the one $J$ in each term. Since
$\min(u,\epsilon)\le u^{1/3}\epsilon^{2/3}$,
replace $a_J\sqrt u$ by $\epsilon^{2/3}u^{1/3}$.
The dyadic sum still converges because $1/3>1/4$.
Now the bound in (2), divided by $X/L^2$, is
$$
          \ll k^2\,32^{2k}\epsilon^{2/3}
              \ll (\log L)^2 L^{2(\log 32)/100-1/12}=o(1).
$$
The square-root bound alone would not give (2) at this
choice of $k$.

## 5. The two high members

By [the uniform calculation](PROFILE_BIAS.md#71-a-single-limit-with-growing-factor-count),
$$
      H_U=\kappa L^{-7/8}+O(L^{-1}),\qquad
      H_{V_1}=O(L^{-9/8})
$$
uniformly on the interval. These are densities for
$U-P,V_1-P$ respectively. Their difference is the density
for $J$. The unrestricted sums in (1) have the stated
asymptotic by (5) of that calculation, since $J$ has no
remaining prime term. For $U$ the mixed terms are
$O(X/L^{15/8})$ and the prime-pair term is $O_h(X/L^2)$
by the upper sieve.

Apply (3) with $G(v)=F(v)\mathbf1_{v\ \mathrm{low}}$
on the rough squarefree sample. Use the first bound of
(7) to sum against the density. For $U$ add the part
with $P(w)$ by the second bound of (7). Thus
$$
      \left|\sum_{*,\,v\ \mathrm{low}}F(v)F(w)\right|
                    \ll k^2\,32^k a_F X/L^{15/8}
                    =o(X/L^{7/4}),
$$
since $(\log 32)/100<1/8$. The same holds for low $w$.
Add back the intersection using (7), with
$2(\log 32)/100<1/4$. This proves (1).

## 6. A comparison using the square on the low members

The bounds give a replacement at **prime-pair precision**, as
long as it is made only on the indicated part of the sample.
Define
$$
      K^\flat(m)=
        \begin{cases}
           U(m)   &\omega(m)\le k,\\
           V_1(m) &\omega(m)> k .
        \end{cases}
$$
Then
$$
   \boxed{\quad \sum_* K^\flat(v)K^\flat(w)
                      =\Pi_h(X)+o(X/L^2).\quad}                  \tag{8}
$$
One may make the replacement on either side alone.
Indeed let $J_0(v)=J(v)\mathbf1_{v\ \mathrm{low}}$.
By (3) and (7),
$$
 \begin{aligned}
   \left|\sum_* J_0(v)V_1(w)\right|
    &\le \sum_* |J_0(v)|P(w)
       +O\left(L^{-9/8}\sum_v |J_0(v)|\right)+O(X/L^3)\\
    &\ll k^2\,32^k\sqrt\epsilon\, X/L^2+X/L^3
        = o(X/L^2).
 \end{aligned}
$$
Use the second bound of (7) for the term with $P$ and
the first one for the density. The last bound in (7)
gives $\sum_*|J_0(v)J_0(w)|=o(X/L^2)$. Expand both
$K^\flat=V_1+J_0$ to obtain (8). This uses the stronger
density saving for $V_1-P$. The much larger density of
$U-P$ would not suffice in this argument.

In (8) the equal-cutoff weight is nonnegative off the
[central divisor strip](PROFILE_BIAS.md#1-statement).
Any remaining negative contribution thus has either a
high member or a member with a divisor in the strip.
The asymptotic of (8) is unknown.
With [moving integer cutoffs](LOW_POSITIVE.md) one can also
remove the sign exception in the strip on low members. There
is unavoidable cancellation on the joint high-count sample.

The [Lean module](BitstringSieve/TwoLargeCounts.lean)
checks distribution of the role sum over the primes given
an expansion in characters, the local bound and the finite
subtraction of the two slices. The [tests](checks/test_two_large_counts.py)
compare the eight choices per prime with the divisor
formula, and check a finite Fourier example. The asymptotic
analysis is outside Lean. In particular (1) identifies
a source of the large *unwanted* term. It does not evaluate
the smaller signed correlation with the zero-correction
profiles.
