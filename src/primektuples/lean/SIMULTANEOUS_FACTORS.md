# Simultaneous least factors at distance two

Use $L=\log X$, $Y=X^{1/6}$, $T_X=2C_2 X/L^2$ and
$\tau_X=\pi_2(X)/T_X$. Counts and weights below are divided by
$T_X$. Retain starts $0\le n<X$ with both $n,n+2$ free of prime
divisors through $Y$. A member is active if its least prime is
at most $\sqrt X$. For an active prime $p$ use
$$
 V(p)=\prod_{2<l<p}\frac{l-2}{l-1},\qquad
 w_p=V(p)/V_Y,\qquad V_Y=\prod_{2<l\le Y}\frac{l-2}{l-1}.
$$
The products are over primes. Write $U$ for the sum of $1-w_p$
over starts with just one active member and $D$ for the sum of
$w_p+w_q-1$ over starts with two. These are precisely $U_X,D_X$
in [the largest-prime calculation](LARGEST_PRIME.md#6-what-remains),
so $R_6=U-D$. We include **all negative terms** in $D$.
Except for $o(1)$ in these units, active means composite and
inactive means prime. The exceptions among positive integers
through $\sqrt X$ and at the endpoints cost $O(\sqrt X/T_X)$.

The main unconditional comparison is
$$
 \boxed{\begin{aligned}
 D&\ge 0.35\,U+0.3825\,\tau_X+0.0002-o(1),\\
 D&\ge 0.6784+0.05\,\tau_X-o(1).
 \end{aligned}}                                               \tag{1}
$$
In unweighted counts the two-active population is at least $0.5828$
times the one-active population, up to $o(T_X)$. Counting the
two-active solutions with their signed weights is the harder
comparison.

There is also a direct estimate in a restricted region of
$pr-qs=\pm2$. Let the subscripts $\le$ and $>$ split each of
$U,D$ at $X^{1/5}$ according to the **smallest active prime**
of the pair. Then
$$
 \boxed{\quad D_{\le}\ge0.5418-o(1),\qquad
 U_{\le}\le0.1543+o(1).\quad}                                  \tag{2}
$$
The gain in (2) is included in $D$ and cannot be added again
to (1). Section 2 also gives a positive count where both least
primes exceed the fifth root.

For the total remainder the new bounds are
$$
 0.6664-o(1)\le R_6+\tau_X\le1.25935+o(1).                     \tag{3}
$$
They improve the previous $[0.6102,1.3119]$ interval. They still
allow $\tau_X\to0$. Section 6 gives two sufficient tests for
infinitely many twin primes, one involving only the pairs left
over after (2).

## 1. The determinant and its least-factor constraints

Order the active primes $p>q$ for now. They are distinct since
neither divides 2. The two orientations give
$$
 pr-qs=\pm2,\qquad P^-(r)\ge p,\quad P^-(s)\ge q .             \tag{4}
$$
We take $P^-(1)=\infty$ and keep the original range of starts.
For fixed $p,q$ and sign all solutions after one solution
$(r_0,s_0)$ are $(r_0+qk,s_0+pk)$ with the **same** integer
$k\ge0$. This follows by subtraction and coprimality. The two
least-factor restrictions must hold on that progression. Each
two-active start occurs exactly once with the ordering $p>q$
and both signs allowed.

Take $pr$ as the anchor. Before testing $s$, the prescribed
condition is $pr\equiv\pm2\bmod q$. For a squarefree product
$d$ of primes below $q$, the further condition $d\mid s$ is
exactly $pr\equiv\pm2\bmod qd$. The anchor is automatically a
unit modulo $qd$ since $p>q$ and $P^-(r)\ge p$.
This is the reason to keep the smaller prime **on the modulus
side**. The principal density is $1/((q-1)\varphi(d))$ for
odd $d$. No separate randomness of the two cofactors is assumed.

## 2. Direct lower bound on a region of (4)

Set $u=L/\log p$, $v=L/\log q$, so $2\le u<v\le6$. Write
$c=e^{-\gamma}$, $\omega$ for Buchstab's function and $F,f$
for the upper and lower linear sieve functions. In particular
$f(s)=0$ through 2. A lower density for the determinant count,
including both signs, is
$$
 2\omega(u-1)\,c f\big(v\,d(u,v)\big)\,du\,dv,\quad
 d(u,v)=\max\left(\frac35-\frac1v,\ \frac58-\frac1u\right).
                                                                  \tag{5}
$$
A density bound here means the corresponding liminf inequality
on fixed interior rectangles, hence also for nonnegative
piecewise continuous weights by inner approximation. At points
where the second option improves a **positive** bound or makes
the bound positive, $u>4$. Indeed $5/8-1/u>2/v$ and
$1/u-1/v<1/40$ there, with $v\le6$. Below we only take this
improvement on $u\ge4$. For $u<4$ it cannot improve the first
option when $v\ge5$, and for $v<5$ one has
$5/8-1/u<3/8<2/v$.

### Two ways to distribute the modulus

For the first option of (5), prefix $q$ to the lower Rosser
weight sifting $s$ through the primes below $q$. A nonzero
lower bound requires $v>5$, so $q^3<X^{3/5}$ with room on
interior cells. The remaining even-position cube tests of
the lower weight become the odd-position tests of the full
product. Apply the upper-support factorization of
[Pascadi, Proposition 5.2](https://arxiv.org/pdf/2505.00653#page=24)
at total level approaching $3/5$. The remaining level exponent
is $3/5-1/v$.

For the second option take the prime $p$ itself as the
Siegel–Walfisz sequence of scale $N=X^{1/u+o(1)}$.
In [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
put the prescribed prime $q$ alone in group 1. The limiting
capacities for groups 2 and 3 are
$$
 Q_2=X^{1/4},\qquad Q_3=X^{3/8-1/u}.
$$
Indeed $q<N$ with power room away from the diagonal,
$N^2Q_2Q_3^2$ has exponent 1 and $N^2Q_2^5Q_3^2$ has
exponent 2. Shrink the capacities slightly for strict margins.
The residual Rosser lower weight at level $Q_2Q_3$ satisfies
all square tests. Place its factors in decreasing order into
either group where they fit. If neither has room for the next
prime, the product already placed times the square of that
prime exceeds $Q_2Q_3$, a contradiction. This proves the
residual exponent $5/8-1/u$. In particular this option uses
the actual size of the **other** least prime.

For the signed error estimates use the
[separation into modulus groups](LARGEST_PRIME.md#keeping-an-unbounded-number-of-factors)
at fixed power margins. Here the small factors in the second
option need only two consecutive blocks, and neither is put
with $q$. A dyadic box for each prime slot above a small
power and the remaining product suffices. Allocate the large
slots as for one admissible product, fill the first small
block up to its representative allocation and put the rest
in the second. The loss of at most the small-prime threshold
times a bounded factor fits the margins. The tests on the
ordered lists separate as in the cited argument.
For the first option use the
[prime and two-prime anchor argument](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors)
when needed. For $p\le X^{1/3}$ the slot $p$ itself works.
The coefficient of $r$ retains $P^-(r)\ge p$ by the interval
partition there. The residue is fixed and only its sign changes.
Use the appropriate extreme cutoffs on interior rectangles and
then let their widths and the level losses tend to zero.
No lower estimate on a diagonal strip is required.

The anchor measure in units $X/L$ is $\omega(u-1)\,du$ by
[the least-factor calculation](LARGEST_PRIME.md#3-a-weight-that-changes-sign-at-the-cube-root).
Summation over $q$ contributes $dv/v$, and the sieve product
on $s$ gives $2C_2 cv/L$. This proves (5). Restricting $r$
to be prime in the second option replaces $\omega(u-1)$ by
$1/(u-1)$, by the prime number theorem. The other sequence in
Proposition 4.4 is allowed this restriction.

### Consequences

The limiting weight in $D$ is $(u+v-6)/6$. On $5\le v\le6$
it is at least $1/6$, so we may integrate (5) with this
weight. The first option alone gives a count above $0.9209$
and a contribution above $0.5196$. With the improved level the
contribution exceeds $0.5418$, proving the first half of (2).
At the finite endpoint the Mertens replacement is uniform up
to $o(1)$ in the weight, and the total population is bounded
by Section 3.

For $24/5<v<5$ the second option is positive precisely when
$$
            2/v+1/u<5/8,\qquad u<v.                            \tag{6}
$$
Here both least primes exceed $X^{1/5}$. On this strip the
normalized count is at least $0.00254-o(1)$, or
$0.00119-o(1)$ even if $r$ is required to be prime. These estimates retain both restrictions in (4), with $s$ still tested at its own cutoff $q$.
Together the two regions have count above $0.9519$ and
weight above $0.5434$ in the limit. The calculation does
not discard the negative part of the complementary region
when bounding the full $D$ below.

## 3. Improved sieve constants for the anchor populations

We will need a narrower form of
[the common estimate (7)](LARGEST_PRIME.md#4-a-common-estimate-for-the-two-signs).
For a population of primes or composites in a least-prime band
of exponent $[1/6,1/2]$, with mass $m_0$ in units $X/L$,
the number with neighbor free of factors through $Y$ satisfies
$$
 3.20989\,m_0-o(1)\le \frac{\#\text{pairs}}{T_X}
          \le 3.51065\,m_0+o(1).                              \tag{7}
$$
This holds for either orientation and for nonnegative continuous
weights by approximation. We give the additional step since
both signs matter for (1).

Use the two Buchstab removals of the previous note. In this
section $a,b,h$ denote exponents of descending **sieve primes**
on the neighbor, unrelated to the two least primes of (4).
The term with two prescribed primes has positive sign on
$$
 1/12\le a\le1/6,\qquad 1/18\le b\le a.
$$
Write $t=a+b$ and $\theta(z)=\min((1+z)/2,1-3z/2)$. The
previous levels in that term were
$$
 k_-=\max((1+a)/2,\theta(t)),\qquad
 k_+=\max(3/5,\theta(t)).
$$
The earlier lower constant exceeds $3.1758345$ and the upper
one is below $3.5317801$. Replace the sieve through exponent
$b$ by the sieve through $1/24$ minus the losses at the
least factor of exponent $1/24<h<b$. In the lower calculation
do this only when $k_->a+3b$ and otherwise leave the zero
lower estimate in place.

For the third prescription allow $K$ to be the maximum of
the old level $k$ and these additional choices,
$$
 \begin{array}{ll}
 \theta(t+h),&\\
 \theta(a+h)&\text{if } a+2b+h<\theta(a+h),\\
 \theta(b+h)&\text{if } 2a+b+h<\theta(b+h),\\
 (5-3h)/8.&
 \end{array}                                                  \tag{8}
$$
All these choices when improving $k$ follow from
[the placement cases (i)–(iv) in the proof of Pascadi's Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).
For (iv) the new level $z$ exceeds $(1+a)/2$, hence
$a<2z-1$, while $2b\le1/3<1-z$ and
$h\le(5-8z)/3$. This checks the extra conditions.
Also $a\le1/6<1/4$.

For the lower calculation the new loss needs an **upper**
weight. The prefix square tests follow from
$a+2b\le1/2$ and $t+2h\le a+3b<k_-$.
For the upper calculation use a **lower** weight only where
$K>t+3h$ and zero otherwise. The square tests hold there
too. The baseline at $3/5$ uses upper support because the
three prescribed primes turn the lower weight into an upper
one, with $3a<3/5$ and $t+3h<3/5$ where that baseline is
nonzero. All other baseline choices use the first or first
two factors in the well-factorable support as in the earlier
proof. The same separation and anchor distribution arguments
as in (5) apply. Here the three prescribed exponents are
bounded away from zero.

Put $s_z=(z-t)/h-1$. At the old level alone, the third
subtraction exactly recovers the former main term by the
linear sieve delay equations. Indeed the derivative of
$cG((k-t)/h)/h$ is $-cG_{\rm opp}(s_k)/h^2$, where $G$
is the original upper or lower sieve function and the other
one is used on the loss. On the lower side $(k-t)/h>2$,
and on the upper side it is above 1. With (8), the improvements
to the lower and upper constants, respectively, are
$$
 \begin{aligned}
 I_-&=\iiint c(F(s_{k_-})-F(s_K))
                  \,\frac{da\,db\,dh}{ab h^2},\\
 I_+&=\iiint c(f(s_K)-f(s_{k_+}))
                  \,\frac{da\,db\,dh}{ab h^2}.                 \tag{9}
 \end{aligned}
$$
Take $f=0$ through 2. Use the domain and lower-side restriction
above. The integer calculation in Section 7 gives
$I_->0.0340592$ and $I_+>0.0211406$. Adding the first and
subtracting the second proves (7).

## 4. A bound on the single-composite contribution

Write $\xi_p=2w_p-1$ and $\xi(u)=u/3-1$ for its limiting
value. Use the measure $B$ of the least-factor variable $u$
on single-active starts, with **half** their normalized weight.
Set $C=\int dB$ and $J=\int \xi_p\,dB$. Thus $2C$ counts all
such starts. Equivalently $B$ averages the two orientations
with a prime on one side and a composite with least prime $p$
on the other, up to negligible exceptions. Consequently
$$
     3.20989-o(1)\le C+\tau_X\le3.51065+o(1)                  \tag{10}
$$
by (7) for the prime population.

We use the following upper bounds on $B$ on fixed subintervals,
in the same limiting sense as (5),
$$
 B(du)\ \le\ b(u)\,du,\qquad
 b(u)=\begin{cases}
  (10/3)\omega(u-1)&2\le u<3.55,\\
  2/(u-5/2)&3.55\le u<4,\\
  4/(u-1)&4\le u\le6.
 \end{cases}                                                  \tag{11}
$$
In the first range anchor on $pr$. Bound primality of the neighbor
by sieving it through the fifth root at level approaching $3/5$.
Every anchor is a unit through that cutoff and $5cF(3)=10/3$.
The prime and two-prime anchor estimates used in (5) apply.
In the last two ranges reverse the roles. Anchor on the prime,
prescribe $p$ on the neighbor and sieve below $p$. With
$a=1/u$, the total level is $\theta(a)$ by
[Proposition 5.5, first part](https://arxiv.org/pdf/2505.00653#page=28).
The first square test holds because $2a<\theta(a)$ throughout.
Now $1<u\theta(a)-1<3$, giving the density
$cF(u\theta(a)-1)=2/(u\theta(a)-1)$. This proves (11).
For the opposite sign we also have
$$
              B(du)\ \ge\ c f(3u/5-1)\,du\quad(5<u<6)          \tag{12}
$$
by the first placement in (5) with a prime anchor.

Rather than bounding every part of $J$ separately, subtract
$\xi(3.15)=1/20$ under the integral. The portion below $3.15$
has nonpositive sign. Thus
$$
 J\le C/20+\int_{3.15}^6 \frac{u-3.15}{3}b(u)\,du+o(1)
      \le C/20+1.3973+o(1).                                   \tag{13}
$$
The second half of (2) follows from
$$
 U_{\le}\le \int_5^6\frac{6-u}{3}\frac{4\,du}{u-1}+o(1)
          <0.1543+o(1).
$$
Here the factor of two from $B$ has been included.
For a lower estimate on $J$, subtract $\xi(3.4)=2/15$ and
use (11) below $3.4$ and (12) above 5. We get
$$
 \begin{aligned}
 J&\ge\frac{2C}{15}
      -\int_2^{3.4}\frac{3.4-u}{3}b(u)\,du
      +\int_5^6\frac{u-3.4}{3}c f(3u/5-1)\,du-o(1)\\
  &\ge\frac{2C}{15}-0.6255-o(1).                             \tag{14}
 \end{aligned}
$$

## 5. Recovering the full signed weight of simultaneous solutions

Let $A$ be half the normalized sum of $\xi_p$ over **all active
members** of retained pairs. We have the exact identities
$$
                U=C-J,\qquad D=A-J,\qquad U-D=C-A .           \tag{15}
$$
For the middle identity, deleting the single-active contributions
from $A$ leaves $(\xi_p+\xi_q)/2=w_p+w_q-1$ on every solution
of (4). In particular $u+v<6$ gives a negative limiting weight.
The proof of (1) uses (15) to include this adverse part. It is
independent of the direct lower estimate on the positive regions
in Section 2.

For $A$, apply (7) with composite anchors to each sign of
$\xi(u)$. The masses of the positive and negative parts, with
the negative sign removed, are
$$
 m_+=\int_3^6 (u/3-1)\omega(u-1)\,du,\qquad
 m_-=\int_2^3 (1-u/3)\omega(u-1)\,du .
$$
By [the previous enclosures](LARGEST_PRIME.md#5-numerical-enclosures-and-the-resulting-test)
they lie in $(0.8422157,0.8422263)$ and
$(0.1287631,0.1287665)$ respectively. Both orientations supply equal limiting bounds, accounting for the half factor. Using opposite bounds in (7) gives
$$
             2.2513-o(1)\le A\le2.5435+o(1).                  \tag{16}
$$
In fact the upper expression $3.51065 m_+-3.20989 m_-$
is below $2.54345$. Thus (10) and (15) give (3).
For (1), combine (13) with the lower side of (16) to obtain
$$
 \begin{aligned}
 D&\ge2.2513-C/20-1.3973-o(1),\\
 D-0.35U&=A-0.35 C-0.65J\\
        &\ge2.2513-0.3825 C-0.65(1.3973)-o(1)\\
        &\ge0.000231375+0.3825\tau_X-o(1).
 \end{aligned}
$$

For the unweighted comparison let $B_2$ count two-active
starts in the same normalization. The total composite anchor
mass $\int_2^6\omega(u-1)\,du$ exceeds $2.3687$.
Counting half the active members as above gives
$$
 B_2+C\ge 3.20989(2.3687)-o(1),\qquad
 B_2\ge 4.0926+\tau_X-o(1)\ge0.5828(2C)-o(1).
$$
These statements apply also if the exact composite test replaces
activity, since only the negligible exceptions at the start of
this note change.

## 6. Sufficient estimates that remain open

The comparison (1) resolves a positive part of the question.
There is still a gap between 35% and the following sufficient
relative estimate (17).
$$
                 \limsup_X(D-0.805\,U)\ge0.                  \tag{17}
$$
To check sufficiency, (14) gives $U\le 13C/15+0.6255+o(1)$.
Along a subsequence satisfying $D\ge0.805U-o(1)$ we would have
$$
 C-A=U-D\le0.195\,U+o(1),\qquad
 0.831 C\le 2.5435+0.195(0.6255)+o(1).
$$
Together with (10) this gives a strictly positive lower bound
for $\tau_X$ on that subsequence. The test uses no division by
a potentially small $U$.

One can instead focus entirely on the remaining factorizations.
By (2) and (3),
$$
 \tau_X\ge0.6664-(U_{\le}-D_{\le})-(U_>-D_>)-o(1)
          \ge1.0539-(U_>-D_>)-o(1).
$$
Thus the sufficient new test is
$$
 \boxed{\quad\liminf_X(U_>-D_>)\le1.0535.\quad}               \tag{18}
$$
The surviving composites here have at most four prime factors
counted with multiplicity, apart from endpoint exceptions.
The difficult part includes simultaneous least factors **both**
above the fifth root, where (6) only covers a narrow strip.
Neither (17) nor (18) follows from our estimates. They do not
prove the original upper bound on $R_6$, nor infinitude of twins.

The [fifth-root calculation](FIFTH_ROOT.md) treats this remaining
range directly. It raises the sufficient threshold in (18) to
1.426 and gives a second test with only semiprimes on at least
one side of each double-composite term. It also gives a conditional
obstruction to the original 1.0535 target.

## 7. Numerical enclosures and verification

[The bounds script](checks/simultaneous_bounds.py) uses the
earlier integer tables at spacing $1/100000$, with scale
$10^{11}$. It checks the following estimates.

* For (5) use the first option on the triangle $5\le v\le6$,
  $2\le u<v$. Accumulate the inner sums of $\omega(u-1)$ and
  $u\omega(u-1)$ by adding one cell at a time. Each new column
  uses the smaller values of $u,v$ in the weight and the lower
  table for $cf$. The lower bound for $\omega$ uses the left
  numerator $(u-1)\omega(u-1)$ and the right denominator.
  For the improvement take complete cells of side $1/2000$
  on $4\le u<v$, $24/5\le v\le6$. Subtract the old upper
  $cf$ at the upper endpoint of $v$ from the new lower $cf$
  at the lower endpoints of both variables and use the positive
  part. The contribution through the fifth root is computed
  by summing only those improvement cells with $v\ge5$.
* For (9) take complete ordered cubes of side $1/4320$.
  Use an upper bound $k'$ for the old level and a lower bound
  $K'$ for the improving choices. In the $I_+$ calculation
  increase $k'$ to at least the upper bound on $t+3h$,
  since $f$ vanishes below this level. In $I_-$ keep only
  cubes with a verified $k_->a+3b$ throughout. Drop
  contributions with $K'\le k'$. The first and second lines
  of (9) give gains exceeding $0.0340592$ and $0.0211406$.
* Here is why the lower corner can be used for $t,h$ inside
  the difference divided by $h^2$. Differentiate in the level
  $z$. Up to the positive factor $c$, the two integrands
  have derivative magnitudes
  $$
     \frac{-s^2 F'(s)}{(z-t-h)^2},\qquad
     \frac{s^2 f'(s)}{(z-t-h)^2},\quad s=(z-t)/h-1 .
  $$
  Both numerators are nonnegative and nonincreasing on the
  respective intervals $s\ge1$ and $s>2$. The first is constant
  through 3 and then has derivative $-s f'(s-1)$.
  The second has derivative $s F'(s-1)$. This follows directly
  from the [linear sieve equations](https://arxiv.org/pdf/2109.02851#page=8).
  At fixed $z$ increasing $t,h$ decreases $s$ and the denominator,
  so the difference at the lower corner is a lower bound after
  division by $h^2$. Use the upper corner for the outside
  denominator $ab$. The script rounds the two arguments in
  opposite directions and floors each nonnegative contribution.
* For (13)–(14) take the larger endpoint of each nonnegative
  factor for upper sums and the smaller endpoint for lower
  sums, using the same delayed numerator bounds for $\omega$.
  The upper cost in (13) is below $1.397235$. The net cost
  in (14) is below $0.625328$.

[SimultaneousFactors.lean](BitstringSieve/SimultaneousFactors.lean)
checks the progression and both least-prime tests, the credit
identities, the one-sided moment inequality, and the final
comparison and sufficient bound with explicit input errors.
The distribution estimates and asymptotic sieve arguments are
mathematical proofs outside Lean. The numerical enclosures use
integer arithmetic and fractions, with floating point only for
display.

Run from this directory with Python and NumPy.

~~~sh
python checks/largest_prime_bound.py
python checks/simultaneous_bounds.py
python checks/simultaneous_factors.py 1000000 10000000 100000000 1000000000
~~~

[The finite experiment](checks/simultaneous_factors.py) verifies
the cofactor progressions against an independent least-factor
sieve, including starts close to the right endpoint. It also
checks (15) and the two-active sign against the previous
calculation with exact fractions on small inputs. The following
table uses floating-point weights and the finite scale
$S(\sqrt X)X/L^2$. The first two columns of counts and the
weights are all normalized.

| $X$ | One active | Two active | $U$ | $D$ | $R_6$ |
|---:|---:|---:|---:|---:|---:|
| $10^6$ | 4.723389 | 4.425196 | 1.476826 | 1.512912 | −0.036085 |
| $10^7$ | 4.419394 | 4.151528 | 1.399072 | 1.444908 | −0.045837 |
| $10^8$ | 4.495701 | 4.406333 | 1.457525 | 1.497271 | −0.039746 |
| $10^9$ | 4.490534 | 4.493806 | 1.473581 | 1.512056 | −0.038476 |
