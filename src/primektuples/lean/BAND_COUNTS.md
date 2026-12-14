# An integer weight using just one interval of prime divisors

The [smooth comparison](COMPOSITE_TUPLES.md) removes every
start with fewer than two composites. Here is a different
choice of weights for the same identity. The surviving
sum uses just **one integer per composite**, and the
coefficient in the exponential truncation bound can
approach $21/40$ for every fixed pattern.

There is an important limitation. The new estimate holds
even for the [sets with a prescribed missing pattern](PATTERN_MASKS.md).
We can compute exactly how much the remaining main term
changes in those examples.

## 1. The comparison

Keep $H$, $k\ge2$, $L=\log X$, $Y=X^{1/s}$, $D(n)$,
the number of composite positions $t(n)$ and the
interval $X<n\le2X$ from
[the earlier statement](COMPOSITE_TUPLES.md#1-statement).
Let $\mathrm e=\exp(1)$, and put
$$
      R(m)=\#\{p\mid m:Y<p\le Y^{\mathrm e}\}.
$$
Count distinct prime divisors. Retain starts with every
prime dividing $D(n)$ larger than $Y$. Give them weight
$$
      W(n)= (t(n)-1)_+\prod_{i\in H} (1-R(n+i)).
$$
Thus any member with **exactly one** prime factor in
the indicated interval kills the whole term. At gap two
only pairs of composites enter. Each surviving pair has
weight $+1$ if neither has any such factors, negative
weight if only one member has some, and positive weight
if both do.

For every fixed $0<\theta<21/40$ and $J>0$, uniformly
for $s_0(H,\theta)\le s\le\sqrt L$, I get
$$
 \boxed{N_H(X)=\sum_{n\ \mathrm{retained}} W(n)
      +O_J(X/L^J)+O\left(\frac{X}{L^k}
           \exp\{-\theta s(\log s+\log\log s)+O(s)\}\right).}     \tag{1}
$$
Constants may depend on $H,\theta$. In particular
$s=4(\log L)^2$ gives arbitrary logarithmic accuracy.
The price for this improvement is that the cutoff and
weights now vary together. The absolute bound for the
new sum can grow on the normalized scale as $s$ grows.
The earlier smooth comparison gives a uniform bound
with fixed weights. No improvement to the accuracy
of Hardy–Littlewood itself is implied by (1).

## 2. A smooth extension away from the retained starts

Fix a smooth function $F$ equal to one near zero and
supported in $(-1,1)$. Define
$$
   A(m)=(1-R(m))\sum_{d\mid m}\mu(d)F(\log d/\log Y),\qquad
   U(n)=\sum_{\substack{u\mid D(n),\ u\le X^\theta\\
                          p\mid u\Rightarrow p\le Y}}\mu(u).
$$
On retained starts $A(n+i)=1-R(n+i)$. It equals one
on every prime in our range. Write $P$ for the prime
indicator. The [finite identity](COMPOSITE_TUPLES.md#2-finite-cancellation)
has correction
$$
       \mathcal E=(k-1)\prod_i A(n+i)
          -\sum_i P(n+i)\prod_{j\ne i}A(n+j).
$$
It suffices to bound the sum of this correction on the
retained starts. In each summand, first use $U$ in place
of the restriction. We will also use this polynomial in
an independent residue calculation.

For the all-divisor term let $I=H$ and for a term with
prime position $i_0$ let $I=H\setminus\{i_0\}$. In either
case $I$ is nonempty. For each prime $p\le Y^{\mathrm e}$
choose $n\bmod p$ independently and uniformly, with
$n\not\equiv-i_0$ required in the second case. Evaluate
all the divisibility conditions defining $U$ and $A$ by
these choices. Write $\mathbb E_I$ for expectation in this
finite model. Let $B_I$ be $X$ or the actual number of
primes in $(X+i_0,2X+i_0]$, respectively. Then
$$
 \sum_{X<n\le2X} U(n)\prod_{i\in I} A(n+i)
          \prod_{i\in H\setminus I} P(n+i)
      =B_I\mathbb E_I\left[U\prod_{i\in I}A(n+i)\right]
            +O_J(X/L^J).                                      \tag{2}
$$

To see this, expand the divisors, the marked roots in
$U$ and the $R$ factors. The modulus $q$ is squarefree,
supported on primes through $Y^{\mathrm e}$ and satisfies
$$
      q\le X^{\theta+(1+\mathrm e)|I|/s}.
$$
Choose $s_0$ large enough to keep this exponent strictly
below $21/40$ with fixed room. The number of terms per
$q$ is at most $C_H^{\omega(q)}$, by assigning roles to
each prime, and the coefficients are bounded. Retain
only compatible choices. Their model probabilities are
$1/q$ or $1/\varphi(q)$ according as the prime position
is absent or present, discarding nonunits in the latter
case. The total rounding error in the first case is
$O(X^{21/40+o(1)})$.

For the second case use
[Stadlmann, Theorem 1](https://arxiv.org/pdf/2309.00425#page=1).
With the fixed exponent margin above, increase $s_0$ so
all moduli satisfy that theorem's smoothness requirement,
also at both shifted endpoints. Its bound is uniform
in the single integer specifying the reduced classes.
Here the prime can be in several classes. At each $p$ its
possible residues are the nonzero values of $i_0-i$
modulo $p$ for $i\in I$. Choose one uniformly and
independently at each prime, using any unit if that
list is empty. The Chinese remainder theorem realizes
all the choices by **one integer**. Take the average
of the distribution bound for that integer. Every
required class modulo $q$ has probability at least
$k^{-\omega(q)}$. The loss and expansion multiplicities
are absorbed by Cauchy and the trivial bound
$O(X/\varphi(q))$ as in
[the distribution argument](COMPOSITE_TUPLES.md#3-distribution-and-residue-counts-for-6).
More explicitly, apply Cauchy to the expected weighted
sum over $q$, using the unweighted expected absolute
error and the bound
$\sum_{q\le X}(kC_H)^{2\omega(q)}/\varphi(q)\ll L^{O_H(1)}$.
This proves (2). For $\theta<1/2$ ordinary
Bombieri–Vinogradov suffices.

## 3. Restoring the restriction in both sums

The crossing and exponential estimate in
[Section 5.3 of the smooth comparison](COMPOSITE_TUPLES.md#53-completing-the-restriction)
apply on both sides of (2). Here are the details of
the changes, in particular the uniformity as the profile
shrinks on the original scale.

On the arithmetic side, a prime position can be supplied
with its missing $A$ factor, which is one. Take absolute
values and drop its primality test. For a member $m$,
$|1-R(m)|\le 2^{\omega(m)}$. In the Fourier majorant
of the smooth divisor factors use
$$
     f_Y(p)=\min(1,T\log p/\log Y),\qquad T=1+\max_i |t_i|
$$
where $t_i$ are the integration variables. This is the
original majorant with parameter $sT$, a polynomial
cost in $s$ after integration. The additional factor
$2^{\omega(D)}$ from truncating the inclusion-exclusion
is also harmless by increasing the fixed local constant.

For clarity, (8) of the smooth comparison may be used
up to prescribed product $d\le X^{11/20}$ here. In its
proof allow $e\le X^{3/5}$ in (9). The rounding cost
$X^{1/10+o(1)}$ per progression still fits since
$X/e\ge X^{2/5}$. The products $dav$ there are bounded
by $X^{11/20+2\delta}<X^{3/5}$. This covers all the
crossing divisors $X^\theta<d\le X^{\theta+1/s}$
after increasing $s_0$.

For the model side restrict Fourier inversion to the
primes through $Y$ when factoring the smooth divisor
sums. Indeed no other prime can occur in their original
divisors. Put $j=|I|$. At each $p\le Y$ assign a local
majorant $C f_Y(p)$ if an active position is hit and
one otherwise, absorbing also the truncation cost.
At $Y<p\le Y^{\mathrm e}$ a constant per hit suffices
for the $R$ factors, at total bounded expected cost
by $\sum_{Y<p\le Y^{\mathrm e}}1/p=O(1)$. At all but
finitely many $p\le Y$ the hit probability is $j/p$
or $j/(p-1)$. The expected local factor is then at most
$$
       (1-1/p)^j \exp\left(O_H(f_Y(p)/p+1/p^2)\right).
$$
At a prime required to hit by $p\mid d$, replace this
by the bound $O_H(f_Y(p)/p)$, also valid at the
exceptional primes after changing the constant. Every
hit in $D$ must be at an active position in this model.
The finitely many unprescribed exceptional primes cost
a bounded factor. Thus independence gives the upper bound
$$
    \ll_H (\log Y)^{-j} (2+T)^{O_H(1)}
                \prod_{p\mid d}\frac{C_1 f_Y(p)}p
$$
for the expected majorant with $d$ prescribed. Here
$\sum_{p\le Y} f_Y(p)/p\ll1+\log(2+T)$ as before.
Multiply by $B_I\ll X/L^{k-j}$.

On each side, the error is covered by the divisors $d$
above, supported on primes through $Y$. Sum using (11)
of the smooth comparison with $\theta$ in place of
$b$, and integrate. All fixed powers of $s$ are absorbed
in $\exp(O(s))$. This gives the second error of (1)
on both sides. We have therefore proved (2) with the
actual restriction replacing $U$ on **both** sides,
up to the two errors of (1).

## 4. Why the exponent of the upper endpoint is e

In the model the restriction uses only primes through
$Y$. On this event the smooth factors equal one, and
the larger primes are independent of that event.
At a prime of the interval $(Y,Y^{\mathrm e}]$ all
offsets are distinct modulo $p$ for large $X$. Expanding
$\prod_{i\in I}(1-R(n+i))$, the selected primes must
be different at different positions. If we allow
repetitions with independent probabilities instead,
the total change is
$$
      O_H\left(\sum_{p>Y}\frac1{(p-1)^2}\right)=O_H(1/Y)
$$
by bounding each colliding pair and summing the remaining
variables, each of bounded total mass. The resulting
expectation over the interval of primes is
$$
       \left(1-\sum_{Y<p\le Y^{\mathrm e}}\frac1{p-\sigma}\right)^j,
      \qquad
      \sigma=\begin{cases}0&I=H,\\1&I\ne H.\end{cases}
$$
By [the prime number theorem with error term](https://arxiv.org/abs/2204.01980)
and partial summation, the prime sum is
$\log\log(Y^{\mathrm e})-\log\log Y+O_A((\log Y)^{-A})
=1+O_A((\log Y)^{-A})$. The change due to $\sigma$ is
$O(1/Y)$. Since $j\ge1$ and $\log Y\ge\sqrt L$, this
leaves an arbitrarily large log saving. If the restriction
has zero probability its contribution is already zero.
This proves (1).

## 5. Testing the exact same calculation on other sets

Use $s=4(\log L)^2$ and let $B$ be the set constructed
in [the pattern experiment](PATTERN_MASKS.md) with
multiplier $\tau$ for $H$. For $m\in(X,3X]$ we have
$Y^{\mathrm e}<Z_{D(m)}$ for large $X$, since
$\mathrm e/4<1$ and here $D(m)$ in the subscript
denotes the dyadic block endpoint of that experiment.
Thus $A(m)=1$ on $B$. Count failures of membership
in $B$ instead of composites in the definition of $W$,
and call the result $W_B$.

The proof above goes through verbatim at the finite
identity. For (2) in the one-indicator case all involved
primes are below the guaranteed sieve cutoff for $B$.
Nonunits therefore contribute zero. Use (1) of the
pattern experiment with the singleton $\{i_0\}$ on
each compatible progression. The main term there has
the same $1/\varphi(q)$ factor, with $B_I$ now the
integral of $1/\log(u+i_0)$ over the dyadic interval.
The absolute errors sum to $O_J(X/L^J)$ by increasing
the saving to absorb $\sum C_H^{\omega(q)}/q$.
The remaining arguments need no change.

Consequently, for every fixed $\tau\ge0$ and admissible
$H$, there is one set $B$ with
$$
 \sum_{n\ \mathrm{retained}} W_B(n)
     = \tau\,\mathfrak S(H)
         \int_X^{2X}\frac{du}{\prod_{i\in H}\log(u+i)}
         +O_J(X/L^J)
$$
for every $J$, while all its lower order pattern
predictions are unchanged. The restriction, the
integers $R(m)$, and the level of accuracy of (1) are
common to these examples. The main term can still
vanish or double. This identifies precisely why
estimating the correction, even very accurately, leaves
a genuine arithmetic problem in the new sum.

For the true primes the target is to show that this
integer sum divided by $\mathfrak S(H)X/L^k$ tends to
one. The equivalence follows from (1) and dyadic
summation. This signed asymptotic remains open.
The [Lean comparison](BitstringSieve/CompositeTuples.lean)
applies to the prime version with the correction
estimate supplied as a hypothesis. The distribution
and tail estimates in this note are outside Lean.
[The exact tests](checks/test_band_counts.py) check
the integer identity on three patterns and compare the
injective assignment sum to enumeration of residues
in both probability models.

The [proper divisor calculation](PROPER_PRODUCTS.md)
uses the same extension method with a whole tuple of
divisors and an unrestricted prime factor range above
$Y$. This removes prime indicators from the final
cancellation problem for every pattern.
