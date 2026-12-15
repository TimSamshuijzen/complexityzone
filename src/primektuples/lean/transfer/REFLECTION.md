# Reflection of mixed intersections for twins

Fix $H=\{0,2\}$, $3\le u$, and distinct primes $u<p,q\le y$.
Write $W=u\#$ for the primorial through $u$ and $D=pq$.
Let $A_{pq}(x)$ count the starts $0\le n\le x$ that satisfy
$\gcd(n(n+2),W)=1$ and one of the two assignments

$$
 (p\mid n,\ q\mid n+2)\qquad\text{or}\qquad(q\mid n,\ p\mid n+2).
$$

The two assignments together fit into **one progression of step $6pq$**.
This gives an exact count and upper bounds for each cell. Separately,
bounding the number of trial divisors on each member gives a lower
bound on credit, the direction needed for the [signed test](SIGNED.md).

At $u=\lfloor x^{1/5}\rfloor$, $y=\lfloor\sqrt{x}\rfloor$, write $R$
for the number of starts through $x$ surviving through $u$, and put

$$
 M(x)=\sum_{\substack{u<p,q\le y\\p\ne q,\ pq>x^{9/10}}} A_{pq}(x).
$$

This sum is **ordered**. Let $T_{0.9}$ be the signed contribution
of these ordered prime pairs, including the original credits on
same-member starts. For all sufficiently large $x$,
[`reflected_tail`](TupleTransfer/ReflectedTail.lean) proves

$$
 \boxed{ T_{0.9}+\frac{M(x)}{12}\ \le\ 0.0264R. }
$$

This is unconditional. Whether the resulting short-product test
holds for arbitrarily large $x$ remains open.

## One progression with the correct endpoints

Reflect $n$ to $z=-n-2$ when $p\mid n+2$ and keep $z=n$ when
$p\mid n$. This preserves the product $z(z+2)=n(n+2)$. The signs
separate the assignments. Now $p\mid z$ and $q\mid z+2$ throughout.
Survival at 2 and 3 forces $z\equiv5\bmod 6$.

Translate by $x+2$. The new coordinate $s=z+x+2$ lies in $[0,2x+2]$.
Its least possible residue $a$ modulo $B=6D$ is the unique solution
in $[0,B)$ of

$$
 a\equiv x+2\pmod p,\qquad
 a\equiv x\pmod q,\qquad a\equiv x+1\pmod 6.
$$

The missing middle point $s=x+1$ fails the first congruence.
Every other position recovers a unique start, $n=x-s$ on the left
or $n=s-x-2$ on the right. The exact length and a phase-free bound are

$$
 L=\left\lfloor\frac{2x+2+B-a}{B}\right\rfloor,\qquad
 L\le L_0=1+\left\lfloor\frac{x+1}{3D}\right\rfloor .
$$

In particular $a>2x+2$ makes $L=0$, and $3D>x+1$ leaves at most
one start across the two assignments. [`folded_count`](TupleTransfer/FoldedCount.lean)
proves the exact identity

$$
 A_{pq}(x)=
 \#\{0\le j<L:\gcd((b+Bj)(b+Bj+2),W)=1\},\qquad b=a-x-2 .
$$

[The Lean reflection](TupleTransfer/ReflectTwins.lean) adds $(x+2)W$
to keep the coordinates natural. [The inverse](TupleTransfer/MixedSlots.lean)
checks both halves including their endpoints.

When $D(u+1)>x+2$, [`mixed_eq`](TupleTransfer/MixedWindow.lean)
identifies this set with the filtered cell of the signed test.
Below that threshold, the test also retains same-member assignments.
The reflection still counts the opposite assignments exactly.

## A two-member version of the extremal function

[Section 8 of Axler's paper](https://arxiv.org/html/1909.12625v2#S8)
reviews $\rho^*(m)$, the maximum occupancy of an interval of length
$m$ by integers coprime to $m!$. Keep the sieve depth and length
separate, add a step $B$, and require both offsets to survive.
[The definition](TupleTransfer/RhoTwo.lean) is

$$
 \rho_2(u,B,L)=\max_{0\le b<W}
 \#\{0\le j<L:\gcd((b+Bj)(b+Bj+2),W)=1\}.
$$

[`mixed_capacity`](TupleTransfer/MixedWindow.lean) gives
$A_{pq}(x)\le\rho_2(u,B,L)\le\rho_2(u,B,L_0)\le L_0$.
The phase is common to all positions. For a prime $5\le r\le u$
the two prohibited positions differ by $2B^{-1}\bmod r$ up to sign.
Their separation matters even if $L<r$.

For $J\subseteq\{0,\ldots,L-1\}$ set
$F(J)=\{Bj,Bj+2:j\in J\}$. Then [`rhoTwo_iff`](TupleTransfer/TwinAdmissible.lean)
gives

$$
 k\le\rho_2(u,B,L)
 \quad\Longleftrightarrow\quad
 \exists J,\quad |J|\ge k,\quad \nu_r(F(J))<r
 \quad\text{for every prime }r\le u,
$$

where $\nu_r$ counts occupied residues. A missing residue at every
prime allows a simultaneous phase by CRT. If the maximum at depth
$v$ is $K$ and the next prime exceeds $2K$, any maximizing $J$ still
misses a residue at every larger prime since $|F(J)|\le2K$.
Thus [`rhoTwo_stable`](TupleTransfer/TwinAdmissible.lean) proves the
maximum stays $K$ at all larger depths. The maximizing phase can change.

### Finite and asymptotic bounds

* [`rhoTwo_blocks`](TupleTransfer/RhoTwo.lean) splits a window into
  full blocks and a remainder. Through 5, each five positions contain
  at most three survivors. Through 7, each 35 contain at most 15.
  [`rhoTwo_wheel`](TupleTransfer/TwinBlocks.lean) gives the general
  version with block length $v\#/6$ and the twin count in a full
  primorial period for $3\le v\le u$.
* If $D\equiv\pm1\bmod5$, [`three_slots`](TupleTransfer/TwinBlocks.lean)
  bounds three consecutive positions by two. The two forbidden
  positions are nonadjacent modulo 5, so a run of three cannot survive.
* For $D(u+1)>x+2$ one has $L\le L_0\le u$.
  [`rhoTwo_scale`](TupleTransfer/TwinScale.lean) proves, uniformly
  for large lengths $l\le u$ and $\gcd(D,l\#)=1$,
  $$\rho_2(u,6D,l)\le270l\,\rho(H,l),$$
  where $\rho(H,l)$ is the ordinary density through $l$.
  [`mixed_log`](TupleTransfer/MixedWindow.lean) gives
  $A_{pq}(x)=O(L_0/\log^2 L_0)$ as $L_0\to\infty$.
  This estimate is asymptotic. The block bounds work at small lengths.

The uniformity in $D$ follows by reducing the depth to $l$ and
replacing $D$ by $Q=D+(b+1)l\#$ for a nonnegative phase $b$.
This keeps every local test unchanged and makes $Q>b$. Each surviving
$j$ injects into the class $b\bmod Q$ below $6Ql$ via $b+6Qj$.
The existing dimension-two upper estimate costs a factor of 45
at class length $6l$, yielding $45\cdot6=270$.

### A cell attaining the bound

At $x=10^8$, $u=39$, $p=313$, $q=8861$, the solution is
$a=4\,186\,007$ and $B=16\,640\,958$. There are twelve slots.
Since $B\equiv-2$ modulo both 5 and 7, each prime excludes two
consecutive residues. The table counts positions left in $0,\ldots,11$
when the forbidden runs start at the indicated residues.

| mod 5 / mod 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 3 | 3 | 4 | 5 | 6 | 5 |
| 1 | 5 | 5 | 4 | 4 | 5 | 6 | 6 |
| 2 | 6 | 6 | 6 | 5 | 5 | 6 | 6 |
| 3 | 5 | 6 | 6 | 6 | 6 | 6 | 5 |
| 4 | 4 | 4 | 5 | 5 | 6 | 6 | 5 |

The actual phase leaves $j=2,3,4,7,8,9$ through 39. Three come from
each assignment. Thus $A_{pq}=\rho_2=6$ and spacing allows twelve.

## How much credit does a mixed cell supply?

Return to $u=\lfloor x^{1/5}\rfloor$, $y=\lfloor\sqrt{x}\rfloor$ and
$D(u+1)>x+2$. Let $t(n)$ count distinct trial primes dividing either
member. The cubic line pays $(7-t(n))/12$ per start. It is
nonnegative here by the [seven-hit bound](TupleTransfer/FactorPacking.lean).
The chosen credit on the whole cell is at least the sum of this line.
Every line pays at most $1/t(n)\le1/2$ on the cell. Hence a maximum
occupancy bounds credit **from above**, giving a lower bound on
the signed error. To get an upper bound on the error we need credit
from actual starts.

If $p\mid m$ and $k$ additional distinct primes above $u$ divide
$m>0$, then [`member_limit`](TupleTransfer/MemberLimit.lean) gives

$$
 m\ge p E_k,\qquad E_k=(u+1)^k+\mathbf{1}_{k\ge2}.
$$

For $k\ge2$ the additional primes cannot all equal $u+1$.
For $v\le x$ satisfying $v+2<\min(pE_k,qE_l)$, the starts counted
by $A_{pq}(v)$ therefore have $t(n)\le k+l$.
Keep $u,y$ fixed when shortening the interval.
[`prefix_credit`](TupleTransfer/WindowCredit.lean) guarantees at least
$(7-k-l)A_{pq}(v)/12$ on the filtered cell. Taking $k=l=3$ gives
[`mixed_sandwich`](TupleTransfer/WindowCredit.lean). With $B_{pq}$
the reference term of the signed test,

$$
 B_{pq}-\frac{\rho_2(u,6D,L_0)}{2}
 \le e_{pq,\mathrm{mixed}}
 \le B_{pq}-\frac{A_{pq}(v)}{12}.
$$

For $pq>x^{9/10}$ we can use **$v=x$**. Both primes exceed $x^{2/5}$
since each is at most $\sqrt x$. Consequently $p(u+1)^3>x$.
The extra $p$ in $pE_3$ covers the shift by 2, and the same holds
for $q$. Thus [`tail_six`](TupleTransfer/TailMembers.lean) gives
$t(n)\le6$ on every mixed occurrence in this region.

[`tail_credit`](TupleTransfer/TailMembers.lean) keeps the original
cell, using nonnegativity on its other starts and of the adaptive
gain. Summing and applying the [triangle bound](TupleTransfer/TriangleCost.lean)
proves the signed tail estimate at the top. In particular

$$
 S_{0.9}\le0.0136R+M/12
 \quad\text{for arbitrarily large }x
$$

suffices by [`resolved_of_reflected`](TupleTransfer/ReflectedTail.lean).
For the filtered test [`twins_of_reflected`](TupleTransfer/ReflectedTail.lean)
uses $S_{0.9,\mathrm{mixed}}\le cR+M/12$ for a fixed $c<0.0136$,
allowing for the $o(R)$ change. Both conclusions are conditional.
A positive lower bound on $M/R$ along the relevant sequence would
turn the extra allowance into a fixed improvement. The occupancy
maximum alone cannot give such a lower bound.

## Finite checks

The [scan](../checks/reflected_twins.py) uses one pair $p<q$ per cell
with $D(u+1)>x+2$. Each column below is a sum over those unordered
pairs. The first column of bounds applies spacing to the assignments
separately. The next two use the common spacing and then the first
residue. The last bound maximizes over phases with that exact length.

| $x$ | Separate | $L_0$ | $L$ | $\rho_2$ | Actual |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 272 | 204 | 156 | 155 | 97 |
| $10^5$ | 2,998 | 2,318 | 1,748 | 1,645 | 749 |
| $10^6$ | 26,596 | 21,234 | 16,795 | 14,533 | 4,928 |
| $10^7$ | 253,812 | 211,497 | 175,577 | 138,693 | 37,505 |
| $10^8$ | 2,421,108 | 2,069,031 | 1,770,570 | 1,296,075 | 310,896 |
| $10^9$ | 23,206,190 | 20,356,768 | 17,921,493 | 12,095,870 | 2,450,013 |

At $10^9$ the maximum reduces the sum of $L$ by 32.5%.
[The short rows](../checks/reflected_twins.csv) also impose
$pq\le x^{9/10}$. There the reduction is 40.8%, from 14,128,592
to 8,369,610. The actual count is 1,935,937. The `prefix` column
uses $v=\min(x,pE_3-3)$ for $p<q$.

Double the difference between the full and short actual counts to
obtain the ordered $M$. The last three columns are percentages of $R$.
The threshold includes the extra allowance $M/12$.
The [original and filtered sums](SIGNED.md) use the same cutoffs.

| $x$ | $M$ | Threshold | $S_{0.9}$ | $S_{0.9,\mathrm{mixed}}$ |
| ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 36 | 1.66030 | 0.10533 | 4.74331 |
| $10^5$ | 290 | 1.69833 | 0.28264 | 4.67435 |
| $10^6$ | 2,096 | 1.71324 | 1.25432 | 4.89384 |
| $10^7$ | 15,544 | 1.72341 | 1.71795 | 4.91622 |
| $10^8$ | 131,590 | 1.73340 | 1.75937 | 4.28204 |
| $10^9$ | 1,028,152 | 1.73364 | 2.06528 | 4.15212 |

At $10^7$ the original sum clears the new threshold and exceeds
the old one. At $10^8$ and $10^9$ it exceeds both. These comparisons
do not establish a limiting gain or an unbounded sequence.

### What the factor $1/12$ loses

At $10^9$, the original short sum would require $M/R$ of about
8.46% if one used only the uniform payment $1/12$. The measured
ratio is 4.48%. The proof of the bound suggests a more targeted
quantity to estimate. Write $M_j$ for the ordered mixed occurrences
in the tail with $t(n)\le j$. On those starts the cubic payment is
exactly

$$
 \sum_{\mathrm{mixed\ tail}}\frac{7-t(n)}{12}
 =\frac{M_6+M_5+M_4+M_3+M_2}{12}.
$$

Indeed each occurrence with $t$ hits appears in $7-t$ of these
counts. The first tail estimate retains only $M_6=M$. A lower
bound for the smaller hit counts would recover some of the lost
credit. This requires information about the actual phases.

There is a useful two-term corollary. Keep $M_5$ as well
as $M_6$ in the preceding sum. Since all the omitted counts are
nonnegative, the same proof gives

$$
 T_{0.9}+(M_6+M_5)/12\le 0.0264R
$$

eventually. The [hit-count scan](../checks/reflected_hits.csv) finds
58,258 occurrences with exactly six hits at $10^9$, leaving
$M_5=969,894$. Using $(M_6+M_5)/12$ raises the threshold to 2.08611%.
The original short sum lies below this threshold at all six endpoints,
with a margin of only 0.02083 percentage points at $10^9$.
The filtered sum exceeds it at all six.
[`second_twelfth`](TupleTransfer/SixPenalty.lean) proves this
refinement in Lean. The [six-hit analysis](SHARING.md) also
shares credit across different pairs at a start and extends the
checks through $10^{10}$. Neither finite comparison establishes
the short estimate at arbitrarily large cutoffs.

### Reproduction

From [checks](../checks) with Python 3.10 or later, run

```sh
python3 -B reflected_twins.py > /tmp/reflected_twins.csv
diff reflected_twins.csv /tmp/reflected_twins.csv
python3 -B reflected_twins.py --hits > /tmp/reflected_hits.csv
diff reflected_hits.csv /tmp/reflected_hits.csv
python3 -B test_reflected_twins.py --table
```

The scan intersects masks of permitted positions for all possible
local phases. Negating the step and replacing a phase $b$ by $-b-2$
preserves the mask, so either sign can be used at each prime.
The stopping rule above and direct checks for an extension of a
maximizing mask keep this enumeration finite and small.
[The tests](../checks/test_reflected_twins.py) compare with full-period
enumeration, independent subset searches, and direct divisibility
on both members through $10^6$. The hit-count columns give exact
multiplicities, so $M_j$ is the sum of columns from 2 through $j$.
The tests also check the ordered credit
against [the earlier scan](../checks/signed_tail.csv). These numerical
checks are separate from the [Lean audit](TupleTransfer.lean).
