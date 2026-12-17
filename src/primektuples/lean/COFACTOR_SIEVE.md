# Two prescribed prime factors on the neighbor

A single prescribed factor $a$ of $m=t\pm2$ leaves open the possibility
that $m/a$ is prime. In that case the [five-type credit](EMPTY_GROUPS.md#4-recover-the-negative-cells-too)
is zero, even when $t$ has four prime factors. Here we prescribe **two**
factors $a<b$ and keep the modulus $ab$ in the distribution estimate.

There are two conclusions. With the prime cutoff lowered from $X^{1/5}$
to $X^{3/20}$, a new short sum has a positive unconditional lower bound
on the twin-prime scale. At the original cutoff there is an explicit
error term, counting the first extra small prime dividing $m/(ab)$.
Neither estimate proves positivity of the full prime-pair score.

Use $X=x+2$, $L=\log X$ and

$$
 \mathcal N=\mathfrak S X/L^2,\qquad
 \mathfrak S=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
$$

with the product over primes. For $2\le n\le x$ use both orientations
$(m,t)$ of $(n,n+2)$, so $t-m=\epsilon\in\{2,-2\}$. Each base start
is counted once unless an orientation is indicated. At exponent
$\beta$ require both members squarefree and free of prime factors
$\le u=\lfloor X^\beta\rfloor$. Write $N_\beta$ for the number of
prime pairs in this sample. Changing between the two cutoffs affects
at most $O(X^{1/5})$ prime pairs. The effect on the **composite**
members can be large.

## 1. A short correction that tolerates six factors

Let $P(m)$ consist of the prime divisors $a$ of $m$ with $a^2\le m$.
For one orientation count the positions

$$
 \begin{aligned}
 &a<b\text{ in }P(m),\qquad c<d\text{ in }P(t),\\
 &(ab)^2<m,\qquad t<(cd)^2,\qquad abcd\le X.
 \end{aligned} \tag{1}
$$

Write $I$ for the count over both orientations, and $J$ for the
subcount with $d<t/(cd)$. In this note $J$ denotes this new count,
distinct from the earlier composite-divisor charge. The residual
$t/(cd)$ is obtained by division. Its primality is never tested in
(1). The bound on products concerns the additional divisor tests
after forming the base sample. Let $J_\beta$ be the sum of $J$ over
that sample.

For $m,t<(u+1)^7$, let $r$ be the number of prime factors of $m$,
$i=|P(m)|$ and $A=2^{r-1}-1$ the number of nontrivial divisors
below $\sqrt m$. Write $j,B$ for the corresponding statistics of
$t$. The [local binary weight](ORDERED_TRIALS.md#1-the-local-binary-weight)
is

$$
 k=3-2(i+j)+i(i-1)+j(j-1)-A-B-AB+2(Aj+Bi)-ij(i+j-2).
$$

Write $\pi$ for the prime indicator and $s_0$ for the old short
weight. The [Lean proof](BitstringSieve/CofactorSieve.lean) gives

$$
 \boxed{9s_0+2\max(I,3J)\ \le\ 9k+2\max(I,3J)
                  \ \le\ 27\pi(m)\pi(t).} \tag{2}
$$

Here is the finite argument.

* There are at most six prime factors, of which at most one exceeds
  $\sqrt m$. With five or six factors even the largest has at least
  four others whose product exceeds $\sqrt m$. A semiprime has
  exactly one trial. Thus $(r,i)$ belongs to
  $(1,0),(2,1),(3,2),(3,3),(4,3),(4,4),(5,5),(6,6)$.
  The extra four-factor row matters below the fifth root.
* A choice of two trials from each member has at most one orientation
  satisfying (1). Thus $I\le\binom i2\binom j2$. If both members have
  at most two trials, $I=0$. Indeed a pair crossing $\sqrt t$ leaves
  a cofactor below $\sqrt t$, so every prime factor of $t$ is a trial.
  A two-prime member cannot do this.
* On a balanced three-prime member, every pair crosses its square
  root. Only its first two primes can start a split with $d<t/(cd)$.
  Hence if $m$ has this type then $J\le\binom j2$, and symmetrically
  for $t$. Elsewhere use $J\le I$.
* Substitution into the eight-by-eight table gives (2) using
  `wide_table` and `split_table`, together with the existing
  `OrderedTrials.short_le`. The entry for a balanced triple opposite
  six primes has loss $3\pi(m)\pi(t)-k=10$ and split cap 15.
  This accounts for the coefficient $2/3$ below. On the original
  five types `original_gain` gives the stronger $J_{1/5}\le E_{1/5}$.

Let $K_\beta,S_{0,\beta}$ denote the sums of $k,s_0$ and put
$E_\beta=3N_\beta-K_\beta$. In particular

$$
 S_{0,\beta}+\tfrac23 J_\beta\ \le\
 K_\beta+\tfrac23 J_\beta\ \le\ 3N_\beta. \tag{3}
$$

This linear form allows one to average the correction without a
maximum. In Lean see `linear_bound` and `local_gain`. The per-start
maximum is retained in `total_bound`. The theorem `supply` also
applies at other fixed gaps. All distribution estimates below are
for gap two.

## 2. A positive contribution at the lower cutoff

For fixed $3/20\le\beta<5/32$, we have $(u+1)^7>X$ and

$$
 \liminf_{X\to\infty} J_\beta/\mathcal N > 0.
$$

In particular

$$
 \boxed{\liminf J_{3/20}/\mathcal N\ \ge\
          \frac{1600}{29389269}>\frac1{20000},\qquad
        \liminf E_{3/20}/\mathcal N>\frac1{30000}.} \tag{4}
$$

From now on capital letters corresponding to primes denote their
logarithms to base $X$. Choose $t=qpe$ with $q,p,e$ prime and
$a,b$ prime divisors of $m=t-\epsilon$ in the region

$$
 \mathcal R_\beta:\qquad
 \beta<A<B,\qquad A+B<P<\tfrac58-2\beta,\qquad
 \tfrac15<Q<\tfrac3{10}. \tag{5}
$$

First take disjoint closed boxes strictly inside this region and
$\eta X<t<(1-\eta)X$ for fixed small $\eta>0$. We have
$3/10<P<13/40$, $B<7/40$ and
$3/8<\log_X e=1-P-Q+o(1)<1/2$ with fixed margins. Consequently
$q<p<e<qp$, all three are trials, and $t$ still passes the
**original** fifth-root cutoff. On the other side $ab<p<e$,
$(ab)^2<m$ and $abqp<t$. Thus each position counted after sifting
$m$ supplies one unit of $J$ by `witness`. It cannot have a
semiprime neighbor since $ab<\sqrt m$. Given $m,t,a,b,q,p$, the
remaining factor $e$ is fixed. Multiple choices of $a,b$ count
separately, exactly as in (1).

Section 4 gives

$$
 \liminf J_\beta/\mathcal N\ \ge\
 4\int_{\mathcal R_\beta}
 \frac{\log(\theta/\beta-1)}{\theta}
 \frac{dA\,dB\,dP\,dQ}{A B P Q(1-P-Q)},\qquad
 \theta=\tfrac58-P. \tag{6}
$$

The integrand is positive and the region has positive volume.
The endpoint $5/32$ is a limitation of this choice of moduli.
Indeed $2\beta<A+B<P$ and $2\beta<5/8-P$ force
$\beta<5/32$ (`cutoff_limit`).

At $\beta=3/20$ set $h=1/40$ and $y=P-3/10$. For $0<y<h$ the
area in $(A,B)$ is $y^2/4$. We have

$$
 \log(\theta/\beta-1)\ge(40/7)(h-y),\quad
 1/\theta,\ 1/P\ge40/13,\quad
 1/(AB)\ge(80/13)^2,\quad
 1/(Q(1-P-Q))\ge400/49.
$$

Use $\log(1+s)\ge s/(1+s)$ and the arithmetic-geometric mean
inequality. The $Q$ interval has length $1/10$ and
$\int_0^h (h-y)y^2/4\,dy=h^4/48$. Thus (6) is at least

$$
 4\cdot\frac{40}7\left(\frac{40}{13}\right)^2
 \left(\frac{80}{13}\right)^2\frac{400}{49}
 \frac1{10}\frac{h^4}{48}=\frac{1600}{29389269}.
$$

In particular, at this cutoff
$\limsup S_{0,\beta}/\mathcal N>-1/30000$
would suffice for infinitely many twins by (3). The
supply in (4) alone gives no such estimate. Its witnesses are
composite pairs and each contributes at most zero to (2).

## 3. What transfers to the original fifth root

Return to $\beta=1/5$. Let $W=\lceil L\rceil$ and use the original
grouped lower sum $E^-$ from [the empty-group estimate](EMPTY_GROUPS.md#4-recover-the-negative-cells-too).
The [collision bound](COMPANION_COUNTS.md#5-counting-collisions-at-the-fixed-gap)
gives $0\le E_{1/5}-E^-\le42\mathcal C_W=O(X/L^3)$.

Fix $1/10\le\rho<9/80$. Use primes $p<q<d<e$ with $t=pqde$,
and $a<b$ dividing $m$, in the region

$$
 \mathcal T_\rho:\qquad
 \tfrac15<A<B<P,\qquad A+P<\tfrac58-2\rho,\qquad
 \tfrac9{40}<Q<D<1-P-Q-D. \tag{7}
$$

For the **finite** count use $9/40<Q<D<\log_X e$ in the last
condition. Include each position $(m,t,a,b)$ in $H_\rho$ if $m$ is
squarefree and its primes exceed $X^\rho$. Here $m$ need not yet
pass the fifth-root sieve. The four primes of $t$ already do.
Let $\mathcal B_\rho$ count those positions whose cofactor $m/(ab)$
has a prime factor in
$(X^\rho,X^{1/5}]$. Charge each such position only at the **least**
prime in that interval.

The following transfer is exact as an inequality at finite $X$,

$$
 \boxed{6(H_\rho-\mathcal B_\rho)\le E_{1/5}.} \tag{8}
$$

To see this take $Y=\lfloor X^{9/40}\rfloor$. We have
$P<9/40$, so $t$ has just one prime $\le Y$ and four trials.
For instance, its largest prime is less than $X^{7/20}$ and
smaller than the product of the other three. On a retained start
$a,b$ are both trials on $m$ below $Y+1$. Indeed
$t>X^{1/5+27/40}=X^{7/8}$ and $b^2<X^{9/20}$ imply $b^2<m$
for $X\ge 16$. Smaller endpoints admit no such position.
There can be no reversed position. For a four-trial $t$ and any
of the five types on $m$, the table gives

$$
 3\pi(m)\pi(t)-k=3i(i-1)=6\binom i2.
$$

This pays for **all** the pairs $a<b$ at once. In Lean see
`four_price`, `tag_bound` and `strip_transfer`. Apply the last
theorem with the larger sample of pairs rough at $X^\rho$, its
fifth-root subsample, and $w(n)$ equal to the position count.
The weight on discarded starts is exactly $\mathcal B_\rho$.
No primality assumption on $m/(ab)$ occurs in this argument.

Section 4 proves the unconditional estimate

$$
 \liminf \frac{H_\rho}{\mathcal N}\ \ge\
 4\int_{\mathcal T_\rho}
 \frac{\log(\theta/\rho-1)}{\theta}
 \frac{dA\,dB\,dP\,dQ\,dD}{A B P Q D(1-P-Q-D)}>0,
 \qquad\theta=\tfrac58-A-P. \tag{9}
$$

For $\rho=1/10$ the resulting bound is

$$
 \boxed{\liminf\frac{E^-+6\mathcal B_{1/10}}{\mathcal N}
       \ \ge\ \frac{5}{186624}>\frac1{40000}.} \tag{10}
$$

Indeed write $h=1/40$ and $0<u'<v'<w'$ for $A,B,P$ minus
$1/5$. Then $u'+w'<h$. Use

$$
 \log(\theta/\rho-1)\ge8(h-u'-w'),\quad
 1/\theta\ge40/9,\quad 1/(ABP)\ge(40/9)^3.
$$

The ordered $(Q,D)$ region has area
$(1-P-27/40)^2/12\ge1/1200$ by splitting a translated triangle
into six equal parts. Also
$1/(QD(1-P-Q-D))\ge27/(4/5)^3=3375/64$.
Putting $v'=u'+s$, $w'=v'+r$ gives

$$
 \int (h-u'-w')\,du'\,dv'\,dw'
 =\int_{u',s,r\ge0} [h-2u'-s-r]_+\,du'\,ds\,dr=h^4/48.
$$

Multiplying gives $6\cdot4\cdot8(40/9)^4(3375/64)h^4/(1200\cdot48)$
in (10).

Thus a sufficient estimate for positive lower density of the
**original** grouped credit is
$\limsup\mathcal B_\rho/H_\rho<1$ for any one fixed $\rho$ in the
range above. For example
$\limsup\mathcal B_{1/10}/\mathcal N<1/240000$
would suffice, though the relative condition allows a
much larger error. Neither condition is proved. The issue is that
the available sieve level has exponent below $9/40$, while a direct
lower linear sieve up to $X^{1/5}$ requires more than $2/5$.
The remaining estimate now concerns a definite first prime divisor,
without subtracting a count of semiprime neighbors. Even a positive
bound on $E^-$ would still have to be combined with the other
parts of the signed score.

## 4. The distribution and sieve argument

The following argument is on paper. It modifies the
[one-prescribed-prime calculation](ADJACENT_RECOVERY.md#3-sifting-the-neighbor-with-one-prescribed-trial)
in two different ways. Write $\sigma=\beta$ for (5) and
$\sigma=\rho$ for (7). Fix a sign and a closed exponent box with
strict margins in the indicated region. Use the same inner product
interval $\eta X<t<(1-\eta)X$ for both calculations. In (7) the
positive margin in the last inequality ensures $d<e$ for large $X$.

Subdivide the primes forming $t$ into intervals of fixed small
ratio $1+\delta$, keeping inner boxes for the product constraint.
Let $T$ count the products in one such box, each with multiplicity
one because its prime intervals are disjoint. Let $\mathcal A,\mathcal D$
be the prime intervals for $a,b$, disjoint from each
other and from those of $t$. Sift the nonnegative weight

$$
 w(m)=\mathbf1_{m+\epsilon\ \mathrm{in\ the\ product\ box}}
 \sum_{a\in\mathcal A,\ b\in\mathcal D}\mathbf1_{ab\mid m}.
$$

With $z=\lfloor X^\sigma\rfloor+1$ the main mass and local densities
are

$$
 Y_0=T\sum_{a,b}\frac1{(a-1)(b-1)},\qquad
 \gamma(2)=0,\qquad \gamma(\ell)=\frac1{\ell-1}\quad(\ell>2).
$$

All primes in these boxes exceed the primes being sieved. Odd
squarefree $r$ composed of primes below $z$ has remainder

$$
 \mathcal R(r)=\sum_{r\mid m}w(m)-Y_0/\varphi(r)
   =\sum_{a,b}\Delta(abr),\qquad
 \Delta(k)=\#\{t:t\equiv\epsilon\bmod k\}-T/\varphi(k).
$$

Indeed $a,b,r$ are pairwise coprime and every product $t$ is
coprime to $abr$. The even remainders vanish.

### Two ways of assigning the modulus

Use Iwaniec's linear sieve as in
[Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30).
The density product condition follows from Mertens' theorem. We
need the signed remainder against each well-factorable weight
$\lambda$ of level $X^\theta$ to be $O_C(X/L^C)$ for arbitrary
fixed $C$. Here $\theta$ is chosen strictly below the endpoint
appearing in (6) or (9). Use upper box endpoints, denoted by bars,
in the following choices.

| Region | Sieve level exponent | $h_2$ | $q_1$ | $q_2$ | $q_3$ | $n$ | $m'$ |
|---|---|---|---|---|---|---|---|
| (5) | $2\beta<\theta<5/8-\bar P$ | $1/4$ | $ab$ | $r_2$ | $r_3$ | $p$ | $qe$ |
| (7) | $2\rho<\theta<5/8-\bar P-\bar A$ | $1/4-\bar A$ | $b$ | $a r_2$ | $r_3$ | $p$ | $qde$ |

By well-factorability take $\lambda=\lambda_2*\lambda_3$ with
1-bounded factors at levels $X^{h_2}$ and $X^{\theta-h_2}$.
Both exponents are positive. Restrict $r_2,r_3$ separately to
squarefree products of allowed odd primes and expand the remaining
condition $(r_2,r_3)=1$ as $\sum_{j\mid r_2,\ j\mid r_3}\mu(j)$.
For $j>L^K$ the elementary bound
$|\Delta(k)|\ll XL/k$ applies to $k=abr_2r_3<X$, even when the
two $r_i$ share factors. Summing reciprocal multiples of $j$ in
each variable costs $O(L/j)$, and each prescribed-prime reciprocal
sum is bounded. The tail is $O(XL^{3-K})$. Choose $K>C+4$.

For each remaining $j$ all coefficient restrictions are separate.
Apply [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20)
on dyadic ranges with residue $\epsilon$. The sequences on $m',n$
are the product indicator and the prime interval indicator. These
are 1-bounded and $m'n\asymp X$. The latter sequence is supported
above $X^{1/(\log\log X)^3}$ and satisfies the required
[Siegel–Walfisz condition](HIT_SPLITS.md#2-why-the-short-factor-matters).
In (5) the product $ab$ specifies its two primes uniquely.
In (7) the prime $a$ is recovered as the unique prime factor of
$q_2$ above the sieve range. Thus including the constraints
$j\mid r_i$ and factors $\lambda_i(r_i)$ leaves each modulus
coefficient 1-bounded. All moduli are odd and the coprimality
indicator in the main term is identically one.

For $N_0\asymp p$ and dyadic modulus sizes $Q_i$ the required
conditions are

$$
 Q_1\le N_0 X^{-\xi},\qquad
 N_0^2 Q_2 Q_3^2\le X^{1-15\xi},\qquad
 N_0^2 Q_2^5 Q_3^2\le X^{2-40\xi}.
$$

The first follows from $A+B<P$ or $B<P$, respectively, with
strict box margins. We have $Q_2\ll X^{1/4}$ and
$Q_3\ll X^{\theta-h_2}$. Consequently the last two hold for a
sufficiently small fixed $\xi>0$ from the upper bounds on $\theta$
in the table. See `window` and `strip_window`. The distribution
estimate saves any fixed power of $L$, enough for the choices of
$j$, dyadic subdivisions and the $O_\delta(L^4)$ or fewer product
boxes. This establishes the signed remainder estimate.

### Lower sieve and integration

For $s=\log(X^\theta)/\log z=\theta/\sigma+o(1)$ we have
$2<s<4$. The linear sieve with fixed precision parameter $\nu$
has lower main term $Y_0 V(z)(f(s)-O(\nu))$, where

$$
 V(z)=\prod_{\ell<z}(1-\gamma(\ell))\sim
 \frac{\mathfrak S e^{-\gamma_0}}{\sigma L},\qquad
 f(s)=\frac{2e^{\gamma_0}\log(s-1)}s.
$$

Here $\gamma_0$ is Euler's constant. The finitely many signed
remainders at fixed precision have just been estimated. Removing
nonsquarefree neighbors costs $O(X^{1-\sigma})$ over the whole
sample by summing $X/\ell^2$ for $\ell\ge z$. The multiplicity of
positions is bounded since a sifted member has at most $1/\sigma$
prime factors.

After removing the product mesh the mass $Y_0$ in units of $X/L$
is integrated with the factor $1-2\eta$ and densities

$$
 \frac{dA\,dB\,dP\,dQ}{A B P Q(1-P-Q)}
 \quad\text{or}\quad
 \frac{dA\,dB\,dP\,dQ\,dD}{A B P Q D(1-P-Q-D)}.
$$

Indeed count $e$ by the prime number theorem in the product
interval for fixed remaining primes, with logarithm
$(1-P-Q+o(1))L$ or $(1-P-Q-D+o(1))L$. The other prime sums
give reciprocal measures, including those with $1/(a-1)$ and
$1/(b-1)$. Inner boxes move the product endpoints by at most
factors $(1+\delta)^4$. First let $X$ grow for fixed boxes, mesh
and precision. Send $\nu,\delta,\eta$ to zero and exhaust the open
region by finite disjoint boxes, taking $\theta$ up to its limiting
value in each box as their diameters shrink. All densities are bounded
on the respective regions. Each sign contributes
$2\log(\theta/\sigma-1)/\theta$ in units of $\mathcal N$,
proving (6) and (9).

### Why rearranging the three factors falls short

There is a uniform obstruction to using these same inequalities to
handle **every modulus up to the full sieve level**. Raise the
second distribution inequality to the power $3/8$ and the third
to $1/8$. The product gives
$N_0 Q_2 Q_3\le X^{5/8-85\xi/8}$. Applying the first inequality,

$
 Q_1 Q_2 Q_3\le X^{5/8-93\xi/8}.
$

Thus any such uniform treatment of $abr$ through $r\le X^\theta$
needs $A+B+\theta<5/8$, regardless of how the factors are assigned.
With $A,B>\beta$ and $\theta>2\beta$ this recovers the limit
$\beta<5/32$. With $A,B>1/5$ and $\theta>2\rho$ it gives
$\rho<9/80$. Both open ranges reach their respective upper limits
in (5) and (7). This restriction concerns these hypotheses and
uniform coverage of the level. It leaves open a method using
cancellation across the first excluded primes or treating selected
parts of the sieve support differently.

The [signed remainder calculation](PARITY_SIEVE.md) pursues this
last option in a fixed subfamily of (7). It separates out the
correlations covered by the distribution estimate and bounds the
full signed error at the scale of the main term. Its constant
still leaves (8) without a positive lower bound for retained positions.

## 5. Checks and limits

[Lean](BitstringSieve/CofactorSieve.lean) checks the finite
factorization and trial arguments, both inequalities in (3),
the witness implication, the transfer with an abstract weight,
the distribution exponent inequalities and the two final rational
comparisons. The specialization of the transfer to (7), the external
analytic inputs, the limiting arguments, the integrals and the
bound on group collisions are on paper.

At $x=10^9$ the [full-window scan](checks/cofactor_sieve.csv) gives

| Cutoff exponent | Starts | $N_\beta$ | $K_\beta$ | $S_{0,\beta}$ | $I$ summed | $J_\beta$ |
|---|---:|---:|---:|---:|---:|---:|
| $1/5$ | 22,795,384 | 3,424,499 | 6,663,009 | −200,123 | 44,909 | 44,438 |
| $3/20$ | 38,242,009 | 3,424,502 | −6,238,494 | −22,218,534 | 1,675,430 | 1,348,682 |

The two prescribed factors increase the available correction, but
opening the cutoff admits many more composite starts. Here even
$K_{3/20}$ is negative. The added term does not compensate for
the change of sample. These counts do not improve the
[previous fifth-root bound](ADJACENT_RECOVERY.md). The columns
`linear` and `corrected` store $3S_{0,\beta}+2J_\beta$ and the
sum of the left side of (2), respectively. The scan counts the
whole of (1), including positions outside the narrower region used
to prove (4).

The [C++ scan](checks/cofactor_sieve.cpp) checks the inequalities
at each start, reusing the [odd factor table](checks/eligible_pairs.hpp)
with an independent six-factor routine. The [Python check](checks/test_cofactor_sieve.py)
computes the short score directly through $10^6$, checks all
fifth-root records against the old data, and verifies the rational
bounds and four examples at $X=10^{20}$ by integer arithmetic.
For instance

$$
 \begin{aligned}
 t&=15329\cdot40343\cdot72223\cdot473173,\\
 t-2&=13109\cdot14593\cdot110474831503
 \end{aligned}
$$

is retained in (8). The position with
$t=15077\cdot46901\cdot91453\cdot253501$ and
$t-2=479\cdot13463\cdot14869\cdot170968283$ is charged to
$\mathcal B_{1/10}$ at 479. Such examples check membership only.

Run `lake build` in the Lean directory. From `checks` run

```sh
g++ -std=c++17 -O3 -Wall -Wextra cofactor_sieve.cpp -o cofactor_sieve
./cofactor_sieve > cofactor_sieve.csv
python3 -B test_cofactor_sieve.py
```
