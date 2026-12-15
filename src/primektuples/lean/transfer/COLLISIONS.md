# Deleted starts and surviving partners at the same prime

At a prime $p$, look at two copies of the **same fixed pattern** $H$.
Suppose the first copy fails the sieve at $p$. If the second copy
has survived all smaller primes and its product is coprime to the
first product, it survives $p$ too. If both copies fail at the same
offset, their products share $p$ and their starts differ by a multiple
of $p$. We can bound how often the products share anything more.

The main consequence is a [test using one start per class](#one-start-can-control-a-whole-class).
It gives a lower bound for the population at the incomplete cutoff
even if some classes have no useful comparison. A second result
[estimates the logarithmic loss in both directions](#a-two-sided-estimate).
All the finite inequalities below are unconditional. **The estimates
needed for infinitely many prime tuples remain open.**

The [follow-up estimates](PARTNERS.md) bound the number of charged
starts, improve the required saving in (6) from 8 to 6 and show that
the error in the logarithmic comparison tends to zero. They also
give a fixed test at $T=2$ and an integer scan for twins.

## The two counts

Fix a nonempty admissible $H\subset\mathbb N$, put $k=|H|$, $X=x+1$ and
$P(n)=\prod_{g\in H}(n+g)$. Let $S(v)$ be the starts $0\le n\le x$
for which $P(n)$ has no prime divisor at most $v$, and $R(v)=|S(v)|$.
Write $\rho(v)$ for the fraction of surviving residues in a full period.
Take

$$
 2\le u\le y\le\lfloor\sqrt{x}\rfloor,\quad \max H<u,\quad
 B\ge X/u,\qquad
 M=X\rho(u),\qquad L=\log\frac{\rho(u)}{\rho(y)}.
$$

In Lean, [`Segment`](TupleTransfer/Segment.lean) packages the interval
and the existing upper bound for residue classes. The starting depths
used below supply these hypotheses for all sufficiently large $x$.

For each prime $u<p\le y$ write $N=R(p-1)$, $R=R(p)$ and $D=N-R$.
For $h\in H$ set

$$
 F_{p,h}=\{n\in S(p-1):p\mid n+h\},\qquad d_{p,h}=|F_{p,h}|.
$$

These classes are disjoint, since $p>\max H$. They partition the
$D$ deletions. A survivor cannot be congruent modulo $p$ to a member
of any of these classes. See [FirstHits](TupleTransfer/FirstHits.lean).

Fix $n\in F_{p,h}$ with $n>B$. In **both** counts the partner $m$
must satisfy $m>B$ and $|n-m|>B$.

| Count | Additional requirements on $m$ | Lean definition |
| --- | --- | --- |
| $a(n)$ | $m\in F_{p,h}$ and $\gcd(P(n),P(m))=p$ | [`partners`](TupleTransfer/CleanPairs.lean) |
| $j(n)$ | $m\in S(p-1)$ and $\gcd(P(n),P(m))=1$ | [`replacements`](TupleTransfer/MixedPartners.lean) |

The first test in Lean divides each hit member by $p$ **once**, then
requires coprimality across all $k^2$ pairs of remaining members.
This is the product test because both products have a factor $p$.
The second test uses the original members. In particular every partner
counted by $j(n)$ is in $S(p)$, by `replacement_survives`.

### A small example

Take $H=\{0,2\}$, $x=121$, $u=5$, $y=11$, $B=122/5$. Of the 12
starts entering the step at $7$, four fail.

| Hit offset | $n$ | Partners counted by $a(n)$ | Partners counted by $j(n)$ |
| --- | ---: | --- | --- |
| 0 | 77 | none | 29, 41, 107 |
| 0 | 119 | none | 29, 41, 59, 71 |
| 2 | 47 | 89 | 101, 107 |
| 2 | 89 | 47 | 29, 41, 59 |

The products for 77 and 119 share both 7 and 11. For 47 and 89
the shared divisor is exactly 7, even though $47+2=7^2$.
The next prime, 11, removes only 11, below the cutoff $B$.

## How many partners can be excluded?

Put $F=\log(2X)/\log u$ and $C=7+2k^2 F$. Suppress $p,h$ in $d_{p,h}$.
For every $n\in F_{p,h}$ above $B$ the following bounds hold.

$$
 p d\le p\,a(n)+CB,\qquad N-CB\le j(n)\le R.
 \tag{1}
$$

* Every prime factor of a member of the first tuple is at least $p$.
  Each member, even before division by $p$, is at most $2X$. There
  are at most $F$ distinct prime factors per member.
* Fix a prime $q$ of a reduced member of the first tuple and an
  offset $t$ of the second. Among hits at $h$, the condition that
  $q$ divides the second reduced member at $t$ puts $m$ in at most
  one class modulo $pq$. For $t=h$ it requires $pq\mid m+h$,
  including the case $q=p$. For $t\ne h$ the two congruences have
  coprime moduli, since $p$ cannot hit both offsets. There are at
  most $x/(pq)+1\le 2B/p$ choices in either case. Summing over
  $k^2$ comparisons gives at most $2k^2 FB/p$ exclusions.
* In the class $-h\bmod p$, at most $2B/p$ starts lie at or below
  $B$ and at most $3B/p$ are within distance $B$ of $n$. Here
  $B\ge p$ follows from the range of $p$. These estimates even give
  $5+2k^2F$ for the first bound in (1). The extra 2 in $C$ pays
  for omitting small **first** starts when summing over $n$.
* For $j(n)$ begin with all $N$ starts. For each prime $q$ of an
  original member and each second offset $t$, at most
  $x/q+1\le 2B$ starts have $q\mid m+t$. Small or nearby starts
  account for at most $5B$ more.

The proofs are in [ExtraFactor](TupleTransfer/ExtraFactor.lean),
[FactorCount](TupleTransfer/FactorCount.lean),
[SharedHits](TupleTransfer/SharedHits.lean),
[HitSpacing](TupleTransfer/HitSpacing.lean) and
[ReplacementCount](TupleTransfer/ReplacementCount.lean).

## One start can control a whole class

Choose $T\ge0$. Search each $F_{p,h}$ for just one $n>B$ satisfying

$$
 p\,a(n)\le T\big(j(n)+B\big).
 \tag{2}
$$

If it exists, (1) gives $p d\le T(R+B)+CB$. Otherwise charge
**all** the starts above $B$ in this class. Let $U(T)$ be the total
number charged over the interval. Each start is charged at most once.
An empty class costs zero.

In the example, at $T=0.26$ the start 47 fails (2), since
$7>0.26(2+24.4)$. But 89 passes, since $7\le0.26(3+24.4)$.
Thus neither start is charged. At $T=0.25$ both are charged.

[`one_witness` and `partner_bound`](TupleTransfer/PartnerRows.lean) give

$$
 \boxed{(R(u)+B)e^{-TL}\le R(y)+B+CBL+U(T).}
 \tag{3}
$$

Indeed if $U_p$ is the charge at $p$, the bound on small starts
also covers classes with no witness. On adding over offsets,

$$
 D\le T\frac{k}{p}(R+B)+CB\frac{k}{p}+U_p.
$$

Add the accumulated errors $CBk/p+U_p$ to the population plus $B$.
The logarithmic drop of this sum at $p$ is at most $Tk/p$ by
$\log z\le z-1$. The drops telescope and $\sum k/p\le L$
because the full-period survival multiplier at $p$ is $1-k/p$.
See [`padded_bound`](TupleTransfer/ExchangeBound.lean).

### What finiteness would force for pairs

Take any admissible pair and the cutoffs

$$
 u=\lfloor x^{1/5}\rfloor,\qquad
 y=\left\lfloor\sqrt{x}\exp(-\sqrt{\log x})\right\rfloor,\qquad
 B=\frac{M}{\sqrt{\log x}}.
$$

If the pair occurred only finitely often, then for **every** sufficiently
large $x$ and **every real** $T$ in the indicated range,

$$
 \boxed{0\le 2T\le \log\sqrt{\log x}-8
 \quad\Longrightarrow\quad
 U(T)>\frac{M}{40}e^{-2T}.}
 \tag{4}
$$

This is [`forced_exceptions`](TupleTransfer/PartnerTest.lean).
For the fixed choice $T=2$ this says that more than
$M/(40e^4)$ starts must be charged. This counts individual deletions
in classes where every comparison fails. The
[previous threshold-two test](WEIGHTED.md) instead weights a whole
prime by its remaining population, so its numerical tolerance has
a different meaning.

For a growing threshold, substituting $T=(\log\log x)/8$ gives more than
$M/(40(\log x)^{1/4})$ charged starts for all sufficiently large $x$.
This particular threshold is in range once $\log\log x\ge32$.
For every one of these starts the reverse strict inequality in (2)
must hold throughout its class above $B$.

**Why the constants work.** Eventually $R(u)\ge(3/25)M$ by the
[fifth-root bound](LOWER.md), $C<48$ and $L<2$. The limiting values
of $C,L$ are $47,\log(25/4)$. If (4) fails for an allowed $T$, then
(3) implies

$$
 R(y)\ge\left(\frac{3}{25}-\frac1{40}\right)M e^{-2T}
               -(1+CL)B
 >\left(\frac{19}{200}\cdot2048-97\right)B>90B,
$$

using $e^8>2048$. The existing
[composite bound](WINDOWS.md) and [`Start.of_floors`](TupleTransfer/ProfileTest.lean)
then give infinitely many prime pairs if this happens at arbitrarily
large $x$. In that argument the integer $\lfloor\sqrt{\log x}\rfloor$
eventually exceeds $\sqrt{\log x}/2$, so $90B$ covers the required
$45M/\lfloor\sqrt{\log x}\rfloor$.
The formal statements are `partner_survival`, `pairs_of_partners`
and `twins_of_partners`. The choice of $T$ can vary with $x$.

## A two-sided estimate

A second way to use the partners is to count all the ordered pairs.
For each $p,h$ put

$$
 A_{p,h}=\sum_{\substack{n\in F_{p,h}\\ n>B}} a(n),
 \qquad
 J_{p,h}=\sum_{\substack{n\in F_{p,h}\\ n>B}} j(n),
 \qquad
 E=\sum_{u<p\le y}\sum_{h\in H}
     \frac{A_{p,h}}{J_{p,h}+B d_{p,h}} .
$$

Treat an empty class as contributing zero. The denominator counts
**all** $d_{p,h}$ in its buffer term. Ratios are formed separately
for each offset. In the example $E=2/(5+2B)=10/269$.

[`exchange_bound`](TupleTransfer/ExchangeBound.lean) and
[`exchange_upper`](TupleTransfer/ExchangeUpper.lean) prove

$$
 \boxed{\begin{aligned}
 (R(u)+B)e^{-E}&\le R(y)+B+CBL,\\
 E&\le\log\frac{R(u)+B}{R(y)+B}+(C+1)(C+2).
 \end{aligned}}
 \tag{5}
$$

For the first inequality, the exclusions in (1), now including small
first starts, give $p d^2\le p A_{p,h}+CBd$ by
[`clean_bound_at`](TupleTransfer/CleanPairs.lean).
As $J_{p,h}\le dR$, the summand $e_h$ of $E$ satisfies
$d\le e_h(R+B)+CB/p$. Sum over $h$ and telescope as in (3).

For the upper bound, $A_{p,h}\le d^2$ gives $e_h B\le d$.
The lower bound for $j(n)$ in (1) gives $e_h(N-CB)\le d$,
since each first start has at most $d$ partners of the first kind.
These two bounds for $e=\sum_h e_h$ imply

$$
 e\le \frac{D}{N+B}
   +(C+1)(C+2)B\left(\frac1{R+B}-\frac1{N+B}\right).
$$

Indeed $e(N+B)\le D+(C+1)Be$ and $e(R+B)\le(C+2)D$.
The first term is at most the logarithmic drop. The second telescopes,
even when $R=0$.

### How much saving suffices?

For the pair cutoffs above, [`twins_of_saving` and `pairs_of_saving`](TupleTransfer/ExchangePairs.lean)
give infinitude if, for arbitrarily large $x$,

$$
 E\le \log\sqrt{\log x}-8.
 \tag{6}
$$

This uses the same calculation as (4) with no exceptional charge.
Unconditionally, $E\le\log\sqrt{\log x}+O_H(1)$ by (5) and
the existing upper bound $R(u)\ll_H M$. Thus finiteness would trap
$E$ in a bounded interval around $\tfrac12\log\log x$ for all large
$x$. The constant 8 is sufficient and has not been optimized.
In particular, (6) is impossible when $\log\log x<16$ since $E\ge0$.

For any nonempty admissible $H$, take
$u=\lfloor x^\alpha\rfloor$ with $\alpha=1/(2(6k+1))$
and keep the same formulas for $y$ and $B$. The
[general starting bound](TupleTransfer/StartingDepth.lean) is
$R(u)\ge M/2$ eventually. Now $C\to 7+2k^2/\alpha$ and
$L\to L_*=k\log(1/(2\alpha))$.
The same reasoning applies to pairs at $\alpha=1/5$ with the smaller
starting fraction $3/25$.

* If $E\le c\log\log x$ for some fixed $c<1/2$ at arbitrarily large
  $x$, the pattern occurs infinitely often. Consequently, if the
  pattern occurs only finitely often, then $E/\log\log x\to1/2$.
* At the full cutoff $y=\lfloor\sqrt{x}\rfloor$ use $B=X/u$ instead.
  Now $E\le c\log x$ at arbitrarily large $x$ suffices for any
  fixed $c<\alpha$.

See [ExchangeTest](TupleTransfer/ExchangeTest.lean) and
[ExchangeCeiling](TupleTransfer/ExchangeCeiling.lean).

## A test using only coincident deletions and populations

There is also a quadratic inequality. With $N,R$ evaluated at each
prime as above, put

$$
 Q=\sum_{u<p\le y}\frac{p\sum_{h\in H} A_{p,h}}{(N+B)(R+B)}.
$$

[`log_bound`](TupleTransfer/CollisionBound.lean) gives

$$
 \left(\log\frac{R(u)+B}{R(y)+B}\right)^2\le L(Q+C).
$$

Use $D^2\le k\sum_h d_{p,h}^2$ with the bound for $p d^2$ from (5).
The inequality $\log^2(a/b)\le (a-b)^2/(ab)$ for $a\ge b>0$ converts
this into a bound for the squared logarithmic drop. Cauchy–Schwarz
with weights $k/p$ and reciprocal telescoping give the result.
See [CollisionLog](TupleTransfer/CollisionLog.lean).

Either row of the table is sufficient at arbitrarily large $x$.
The pair column uses $L_*=\log(25/4)<2$.

| Cutoff and buffer | General sufficient bound | Sufficient for pairs |
| --- | --- | --- |
| Incomplete, $B=M/\sqrt{\log x}$ | $Q\le c(\log\log x)^2$, $cL_*<1/4$ | $c=1/8$ |
| Full, $B=X/u$ | $Q\le c(\log x)^2$, $cL_*<\alpha^2$ | $c=1/50$ |

For any fixed $A>0$, at every sufficiently large $x$ passing the
corresponding test, the incomplete case gives $R(y)>AB$ and the full
case gives $\pi_H(x)>AB$ for the **prime tuple count**. The different
scales come from $\log(M/B)$, which is exactly
$\tfrac12\log\log x$ in the first case and asymptotic to
$\alpha\log x$ in the second. See [CollisionBuffers](TupleTransfer/CollisionBuffers.lean),
[CollisionScale](TupleTransfer/CollisionScale.lean),
[CollisionTest](TupleTransfer/CollisionTest.lean),
[CollisionPrimes](TupleTransfer/CollisionPrimes.lean) and
[CollisionPairs](TupleTransfer/CollisionPairs.lean).

## What remains

The bounds on shared factors explain which pairs can be discarded
at bounded cost. They do not prove that the remaining partners are
well distributed. In fact (5) shows why improving the upper bound
for $E$ by a leading constant is difficult. At these cutoffs $E$
already agrees with the logarithmic population drop up to a bounded
error.

A concrete next target is (4) at $T=(\log\log x)/8$. An upper bound
$U(T)\le M/(40(\log x)^{1/4})$ along an unbounded sequence would
suffice. It would be enough to find one witness per class outside
that allowance. This requires comparing the residue $-h\bmod p$
with the other residues among the starts that actually survived
the earlier primes. The [real-valued model](WEIGHTED.md) has no
such residue information.

## Verification

The declarations are in `TupleTransfer.Lower.Collision`. Follow
the [transfer build instructions](README.md#build-and-verification)
to run [the dependency audit](TupleTransfer.lean).
From `primektuples/lean`, run `python3 checks/test_collision_pairs.py`
for a separate [direct enumeration](../checks/test_collision_pairs.py)
using integer products and gcds. It checks the worked example and
the finite bounds on small intervals, including nonintegral buffers.
These finite checks do not test the asymptotic hypotheses.
