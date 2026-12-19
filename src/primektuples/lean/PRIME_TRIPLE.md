# Prime and three-prime neighbors of the same semiprimes

The target $\liminf V\le 1.2862$ from the
[cofactor overlap calculation](COFACTOR_OVERLAP.md#a-smaller-sufficient-comparison)
remains open. I get the following bounds without assuming a
distribution law for factor parity. All counts use the normalization
below. Write $S$ for the nonnegative count in (4).

$$
\boxed{\begin{aligned}
N_{PT}+N_{AT} &\ge 0.14833+S/2-o(1),\\
N_{AP}-N_{AT}+\tau_X+N_{PU}+N_{PQ}+S/2 &\le 3.11888+o(1),\\
V+\tau_X+N_{PU}+N_{PQ}+S/4 &\le 3.68398+o(1).
\end{aligned}}                                                     \tag{1}
$$

The last line improves the separate row estimate of $4.00789$.
In the previous notation it also gives
$E-L_0+\tau_X+N_{PU}+N_{PQ}+S/4\le77.98872+o(1)$.
A limitation is that even recording every prime factor in the
band used below can miss a change of **more than 0.804** in $V$.
Section 5 gives a divisor count that sees exactly that change.

## 1. Exchange the prime and triple roles

Let $L=\log X$, $Z=X^{1/5}$, $T_X=2C_2X/L^2$ and
$\tau_X=\pi_2(X)/T_X$. Count ordered pairs $m,n$ at distance two,
both in $(\sqrt X,X]$ with no prime factor through $Z$, divided
by $2T_X$. Write $N_{ij}$ for the two types in order and $N_i$
for the row sum. The types, with multiplicity in the factor counts,
are

* $P$ for primes,
* $A$ for semiprimes with least prime at most $X^{99/200}$,
  and $U$ for the other semiprimes,
* $T$ for three prime factors, and $Q$ for four.

A subscript 2 means $A\cup U$. For a composite of least prime
$p$ put $u=L/\log p$. Use $G_i$ for the row weighted by
$g(u)=u/3-1$, and $C_i=N_i-G_i$ with weight $c(u)=2-u/3$.
These replace the original weights with $o(1)$ error by the
[fifth-root estimates](FIFTH_ROOT.md#1-the-factor-lists-and-their-measures).
The identities below are exact with consistent finite weights and
$N_{PP}$ in place of $\tau_X$.

Expand the prime row and reverse the $P,A$ and $P,T$ pairs. Then

$$
\begin{aligned}
V &= N_{AP}-N_{AT}-G_2+C_T,\\
V+N_{PP}+N_{PU}+N_{PQ} &= N_P-G_2+C_T-J,\\
J &= N_{TP}+N_{TA}.
\end{aligned}                                                    \tag{2}
$$

If a triple is paired with a prime, that prime is unavailable to
$A$ in the prime row. If the triple is paired with $A$, it contributes
directly to the negative term. Both events earn the same unit in
$J$. This lets us work with the complement $T,U,Q$ on the other
side of a triple.

## 2. Count all the small divisors of the neighbor

Fix $a=3.501$ and $y=\lfloor X^{1/a}\rfloor$. For a rough integer
$m$ let $k(m)$ count prime factors in $(Z,y]$ with multiplicity.
Drop pairs with either member at most $y^3$. There are $O(y^3)=o(T_X)$
of them, including after weighting. On the remaining pairs

$$
 k(P)=k(U)=0,\qquad k(A)\le 1,\qquad k(T)\le2,\qquad k(Q)\ge2.
$$

Indeed, three factors through $y$ exhaust too little of a triple.
Three factors above $y$ in a four-factor product would force
$m>Z(y+1)^3>X$. Write $T_i$ for triples with $i$ such factors.
Unlike the definition of $A$, these divisors stop well below
the square root.

For an anchor population $D$ write $R(D)$ for the sum of **$k(n)$**
on its oriented pairs, and $M_D$ for its mass before the gap
test in units of $X/L$. For $D$ a union of $U,T_0,T_1,T_2$,
we use

$$
\begin{aligned}
 R(D)&\le b M_D+o(1),\\
 b&=\int_a^4\frac{2\,dv}{v-5/2}
      +\int_4^5\frac{4\,dv}{v-1}\\
  &=2\log(1500/1001)+4\log(4/3)<1.95966 .
\end{aligned}                                                    \tag{3}
$$

Here is the analytic argument for using **every** divisor in
(3). A least-prime bound alone would not justify doing this.

Prescribe a prime $q$ of exponent $t=1/v$ in $(Z,y]$ on the
neighbor. Sieve the neighbor through $Z$, even if it has another
prime between $Z$ and $q$. Repeated factors above $Z$ cost
$O(X\sum_{d>Z}d^{-2})=o(T_X)$. For the odd residual sieve
modulus $d$, the congruence is $m\equiv\pm2\bmod qd$ and the
principal weight per anchor is
$\mathbf1_{(m,qd)=1}/((q-1)\varphi(d))$.
The anchor is a unit through $Z$. If $q\mid m$, the entire
principal sum at this $q$ vanishes. Otherwise the factor
$1/(q-1)$ separates. The upper-sieve main term is nonnegative,
so replacing the number of eligible anchors at each $q$ by the
full population gives an upper bound.

Use the upper Rosser weight on $d$ with total level on $qd$
approaching $\theta(t)=\min((1+t)/2,1-3t/2)$ from below. The
first square test $2t<\theta(t)$ holds since $a>7/2$.
All the prime factors of $d$ are smaller than $q$. The residual
upper support satisfies every square test at its remaining level
(the preceding odd-position cube test implies the next square
test). Thus the prefixed list has the well-factorable support
in [Pascadi, Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=28).

For clarity, the distribution step uses
[Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
with the [modulus separation argument](LARGEST_PRIME.md#proof-of-the-distribution-claim).
Work on fixed small intervals of $t$ at a fixed power loss, using
a common residual level just below the minimum of $\theta(t)-t$
on each interval. The prescribed largest prime is a separate
slot with bounded coefficient. For a triple anchor use its least
prime as the Siegel–Walfisz sequence. The other coefficient
specifies the two-prime cofactor and the number of its factors
through $y$. After separating its least prime from the first
slot as in the [anchor argument](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root),
this coefficient remains bounded by one. The same separation
works for subintervals of $u$ within $T_i$. For $U$ the
[two large prime slots](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors)
use the extension up to $X^{5/8}$ in the modulus argument.
Only the prescribed prime and factors through $Z$ occur on the
modulus side. No inequality between $q$ and the least anchor
prime is required. These are signed sieve remainder estimates
on boxes, without an assertion for every individual $q$.

The sieve parameter tends to $s=5(\theta(t)-t)$, between 1
and 3. The odd sieve product is asymptotic to
$2C_2\,5e^{-\gamma}/L$. Summing $1/(q-1)$ gives $dv/v$
in absolute value. Thus the normalized upper density per unit
anchor mass is
$$
 \frac{5}{v}e^{-\gamma}F(s)=\frac{2}{v\theta(1/v)-1}.
$$
Sending the mesh and the level loss to zero gives (3).
The change of sieve cutoff from $q$ in the
[least-factor estimate](SIMULTANEOUS_FACTORS.md#4-a-bound-on-the-single-composite-contribution)
to $Z$ costs nothing in the main term precisely because
$e^{-\gamma}F(s)=2/s$ on this range.

## 3. What reversal pays for

Let $K$ be the sum of $k(m)$ over the entire $T$ row,
and $R=R(T\cup U)$. Define $S$ by summing the following entries
over oriented pairs with the indicated types. Unlisted pairs
have zero entry.

| Anchor | Neighbor | Entry in $S$ |
|---|---|---:|
| $T$ | $P$ | $2-k(m)$ |
| $T$ | $A$ | $2-k(m)+k(n)$ |
| $T$ | $Q$ | $k(n)-k(m)$ |
| $U$ | $A$ or $Q$ | $k(n)$ |

Every entry is nonnegative. The exact identity is
$$
                 R+2J=K+S.                                    \tag{4}
$$
In the $T,T$ block the two sums of divisor counts agree by
reversal. On $T,U$ the reverse $U,T$ term pays the full
$k(m)$. On $T,Q$ the four-factor neighbor pays at least
$k(m)$ from the forward direction. This last fact avoids
putting $Q$ in the anchor mass in (3).

Use the [fifth-root row bounds](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root)
$l=2.34734$ and $H=3.26721$ per unit of mass, on each $T_i$
as justified in Section 2. Section 6 encloses
$M_{T_1}+2M_{T_2}>0.48212$. Since $M_T+M_U<0.42611$,

$$
 J-S/2\ \ge\
 \tfrac12(l\cdot0.48212-b\cdot0.42611)-o(1)
 >0.14833-o(1).
$$

This proves the first line of (1). The second follows from
$N_P\le H+o(1)$. There is also a consequence solely on
the semiprime row. With $D_A=N_A-N_{AP}$ the number of its
composite neighbors, $N_A\ge l\log(396/101)-o(1)$ gives

$$
 D_A+N_{AT}\ge 0.08826+\tau_X+N_{PU}+N_{PQ}+S/2-o(1).
$$

In particular $D_A\ge 0.04413+\tau_X/2-o(1)$, since $N_{AT}\le D_A$.
This does not give a positive lower bound on $N_{AT}$ alone.

## 4. Improve the signed estimate on triples with one mark

First combine (4) with the weight in $C_T$. Instead of estimating
$C_T$ and $J$ separately, use
$$
 C_T-J+S/2=\sum_T(c-k/2)+R/2 .
$$
Here and below $\sum_T$ is a normalized sum over pairs anchored
in $T$. On $T_2$ the new weight is nonpositive. Bounding the
two signs separately as in Section 6 gives
$C_T-J+S/2\le 0.48971+o(1)$ and hence
$V+\tau_X+N_{PU}+N_{PQ}+S/2\le 3.69746+o(1)$.

There is a second use of the same divisor information. Let
$R'=R(T_0\cup T_1\cup U)$. Then

$$
                    N_{T_1}\le S+R'.                            \tag{5}
$$

To see this, take a singly marked triple. On $P,A$ it has at
least one unit in $S$. On $T_0,U$ the reverse pair contributes
one to $R'$. On $T_1,T_2,Q$ the forward pair contributes at
least one to $R'$. These assignments are disjoint, including
the two orientations of a pair of singly marked triples.

Subtract a quarter of the singly marked row inside the sum.
With $d=c-k/2-\mathbf1_{k=1}/4$ on triples, (4) and (5) give
$$
 C_T-J+S/4\le\sum_T d+R/2+R'/4.                               \tag{6}
$$
In fact the slack on the right is exactly
$(S+R'-N_{T_1})/4$. The new weight is $c,c-3/4,c-1$
on the three classes respectively. Thus it changes sign on
$T_1$ at $u=15/4$ instead of $9/2$.

Since $M_{T_2}>0.12281$, the mass used in $R'$ is below
$0.30330$. The upper bound from (6) is therefore
$$
 H(0.043439)-l(0.098754)
   +1.95966(0.42611/2+0.30330/4)<0.47623
$$
up to $o(1)$. Now use
$N_P-G_2\le H(1+0.128767)-l(0.20456)+o(1)$ from the
[semiprime moments](COFACTOR_OVERLAP.md#4-upper-bound-on-the-signed-difference).
This proves the last line of (1). Both versions apply, so one
may take the smaller upper bound depending on $S$. For the
transfer to $E-L_0$, use $E-L_0=F-C_0+V+N_U+N_{AQ}$ with
$F-C_0\le74.1907+o(1)$ and
$N_U+N_{AQ}\le H(0.02001+0.014892)+o(1)$.

## 5. A larger-divisor count that detects the missing pairs

### What all the band observations can miss

Take the [independent comparison measure](FIFTH_ROOT.md#a-model-and-a-change-of-pairing)
$\nu\otimes\nu$, recording the full ordered prime exponent
list on each member. Let $\lambda_0$ be the restriction of
$\nu$ to the part of $A$ whose least factor exceeds $y$.
Its limiting mass is
$$
 h=\log(a-1)-\log(101/99)=0.89668998\ldots .
$$
Write $\delta_P$ for the unit prime atom. The symmetric measure
$$
 \nu\otimes\nu-(h\delta_P-\lambda_0)\otimes(h\delta_P-\lambda_0)
                                                                    \tag{7}
$$
is nonnegative. It empties the $\lambda_0,\lambda_0$ block,
subtracts $h^2<1$ from the prime pair and adds the same mass to
each of the two mixed blocks. All marginals are unchanged.

Even if one member is recorded completely, and **the entire list
of exponents in the band** is recorded on the other member, the
two measures agree. Indeed the signed factor $h\delta_P-\lambda_0$
becomes zero upon recording that list. All its entries have empty
list and its total mass is zero. In particular (3) cannot detect
this change. The independent measure satisfies (3) because the
mean band count is bounded by
$\log(4/(a-1))+2M_T+4M_Q<0.47+2(0.40610)+4(0.014892)<b$.
Here $\log(4/(a-1))$ is the mass of semiprimes with one mark.
All the pairs involving $T$ or $U$ are unchanged as well.

Yet $V$ increases by $h^2=0.8040529\ldots$, entirely on $N_{AP}$.
This comparison concerns the information in the estimates.
It is not a counterexample on integers.

### Exact signed test on the semiprime row

For the neighbor $n$ of a member of $A$, remove all its $k=k(n)$
band factors with multiplicity, leaving $r$. Define
$$
 D_i(n)=\mathbf1_{k=i}
    \#\{p>y:\ p\text{ prime},\ p\mid r,\ p^2\le r\},
 \qquad 0\le i\le2 .
$$
For $D_0$ only, count a repeated prime with multiplicity on
triples, leaving the count one on a prime square. This convention
can be implemented by adding one for each $p^2\mid n$ with
$p^2<n$ and another for $p^3\mid n$, for the primes in $D_0$.
Put
$$
 H_0(n)=\mathbf1_{k=0}
 \#\{y<p\le q:\ p,q\text{ prime},\ pq\mid n,\ pq^2\le n\}.
$$
The pair $(p,q)$ may have equal entries. Use these as counts
on the $A$ row by dropping the argument and summing as before.
Let $B_i$ count that row with $k=i$. Then

$$
 \boxed{V=B_0-B_2-D_0-D_1+D_2+H_0-G_2+C_T.}                  \tag{8}
$$

Here is the arithmetic check on the neighbor.

* If $k=0$, a four-factor product is impossible. A prime gives
  $D_0=H_0=0$ and a semiprime gives $D_0=1$, $H_0=0$. On a
  triple the largest prime is below $\sqrt n$ since the product
  of the other two exceeds $(y+1)^2>\sqrt X$. Thus $D_0=3$.
  The condition $pq^2\le n$ selects precisely the two smallest
  factors, giving $H_0=1$. Hence $1-D_0+H_0$ takes values
  $1,0,-1$ respectively.
* If $k=1$, the cofactor is prime or semiprime. The latter is
  exactly the triple case and has one prime divisor through
  its square root. Thus the score is $-D_1$.
* If $k=2$, the cofactor is prime on a triple and semiprime
  on a four-factor product, giving $-1+D_2$. With three or
  more marks only four-factor products occur, giving zero.

So the sum is exactly $N_{AP}-N_{AT}$ before adding the last
two weights in (8). No primality test on $n$ or parity assumption
enters the right side. The two-prime correction has
$X^{2/a}<pq\le n^{2/3}$ because $p\le q$ and $pq^2\le n$.
The single-prime tests stop at $\sqrt X$, $X^{2/5}$ and
$X^{3/10}$ respectively.

Under (7), **only $D_0$ on the right side of (8) changes**.
It falls by $h^2$. The lost contribution comes from two
semiprimes with both least factors above $y$. In particular
the next estimate worth targeting is a lower bound for
$$
 D_0=\frac1{2T_X}\sum_{\substack{m\in A,\ n=m\pm2\\
                         P^-(n)>y}}
       \ \sum_{\substack{y<p\le\sqrt n\\p\mid n,\ p\ {\rm prime}}}1
       +o(1),                                                     \tag{9}
$$
with the same endpoints. The $o(1)$ here accounts for repeats.
For the requested bound, along a sequence tending to infinity
one needs
$$
 D_0\ge B_0-B_2-D_1+D_2+H_0-G_2+C_T-1.2862-o(1).
$$
This is an equivalent test. In particular it would be circular
to replace the right side with a model prediction. The
congruence in (9) fixes a prime larger than the previous band
while the neighbor has to be free of primes all the way through
$y$. Subtracting even the smallest prescribed exponent $1/a$
from a total level of $5/8$ leaves less than $2/a$, so the
direct lower linear sieve at $y$ gives zero. I do not have the
required joint lower estimate.

The [weighted semiprime comparison](LARGE_DIVISOR.md)
gives a lower bound with a signed remainder on divisors above
the square root. It also gives a second bound with explicit
character errors and a conditional consequence on exceptional
zero scales.

## 6. Integral and finite checks

For triples let $s_3=\log(u-2)/(u-1)$ for $3\le u\le5$.
The three densities $t_i$ of $T_i$ are
$$
\begin{aligned}
 t_0 &=\mathbf1_{u<a}s_3,\\
 t_1 &=\mathbf1_{u\ge a}\frac{\log(a-1-a/u)}{u-1},\\
 t_2 &=s_3-t_0-t_1.
\end{aligned}
$$
Indeed, once the least factor is in the band, exactly one
mark means both remaining primes exceed $y$. In the
[two-prime cofactor integral](FIFTH_ROOT.md#1-the-factor-lists-and-their-measures)
replace the lower endpoint by $u/(a(u-1))$. Integrating
$dz/(z(1-z))$ up to $1/2$ gives the stated logarithm.

The [integer enclosure script](checks/prime_triple_bound.py)
uses cells of width $10^{-5}$ with $a$ on a cell boundary and
logarithm tables at scale $10^{11}$. The logarithm arguments
increase with $u$. Round them out to grid points before lookup
and use opposite endpoints for the denominator. On cells
above $a$ subtract the upper bound for $t_1$ from the lower
one for $s_3$ and clip at zero to bound $t_2$ below. For
the two logarithms in $b$, use the positive inverse hyperbolic
tangent series through degree 35 with a geometric tail.
Products of the scaled densities and the integer weight
numerators, and all sums, fit signed 64-bit integers. All
final comparisons use rational arithmetic.

| Integral | Lower bound | Upper bound |
|---|---:|---:|
| $\int(t_1+2t_2)$ | 0.48212 | |
| $\int t_2$ | 0.12281 | |
| $\int_T(c-k/2)_+$ | | 0.068753 |
| $\int_T(k/2-c)_+$ | 0.064943 | |
| $\int_T d_+$ | | 0.043439 |
| $\int_T (-d)_+$ | 0.098754 | |

The [Lean proofs](BitstringSieve/PrimeTriple.lean) check the
two product restrictions, the nonnegative entries in (4),
cancellation under a symmetric sum, the additional charge in
(5), and the numerical implications for (1) and the transfer.
The distribution estimates, limiting densities, integral
bounds and the comparison in Section 5 are outside Lean.

The [direct check](checks/prime_triple.py) counts both orientations
with the finite sixth-root weights and finite singular series.
It drops the short initial segment through $y^3$, so the finite
values of $V$ differ from the earlier table. It tests (4), (5),
the exact slack in (6) and the divisor identity in (8).
Small cases also use independent trial division.

| $X$ | $N_{AP}$ | $N_{AT}$ | $N_{PT}$ | $J$ | $S$ | $V$ | $D_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 1.196458 | 0.340183 | 0.292628 | 0.632811 | 0.556492 | 0.966687 | 1.040351 |
| $10^7$ | 1.229775 | 0.339535 | 0.281383 | 0.620918 | 0.562028 | 0.869954 | 1.107460 |
| $10^8$ | 1.315308 | 0.422286 | 0.332488 | 0.754773 | 0.679734 | 0.888569 | 1.192423 |

These finite checks do not establish an asymptotic upper bound.
Run from this directory with Python and NumPy.

~~~sh
python checks/prime_triple_bound.py
python checks/prime_triple.py 1000000 10000000 100000000
~~~
