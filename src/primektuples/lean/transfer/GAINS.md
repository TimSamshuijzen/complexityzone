# How much does conditioning on two primes gain?

The [conditional sieve](CONDITIONING.md) improves the cubic lower
bound for survivors by a sum $D$ of gains over ordered pairs of
obstructing primes. There are two unconditional results here.

* **At any initial cutoff $u\ge 2$**, including the fifth root,
  partial factorization gives computable $D_0,E$ with
  $0\le D_0\le D\le D_0+E/12$. The calculation uses the double
  intersections and the products on individual tuple members.
  It does not require the full table of triple intersections.
* **At $u=\lfloor x^{2/25}\rfloor$**, for every fixed admissible
  pair and all sufficiently large $x$, the gain through the square
  root satisfies $D\ge R/1400$, where $R$ is the actual number of
  starts left at $u$. This proof gives a positive proportion without
  evaluating any individual intersections.

The second result concerns an earlier sieve. The first result can
give zero. A uniform positive proportion at the fifth root and the
signed error bound for prime pairs both remain open.

## What the gain measures

Fix a finite pattern $H$. Among the starts $0\le n\le x$ for which
every $n+h$, $h\in H$, is coprime to the primorial through $u$, put

$$
 U(n)=\{p\text{ prime}:u<p\le y,\ p\mid n+h\text{ for some }h\in H\}.
$$

For distinct trial primes $p,q$, let $C$ be the starts with both
$p,q\in U(n)$, $A=|C|$ and $M=\sum_{n\in C}|U(n)|$. Thus $M\ge2A$.
The credit obtained using line $k$ is

$$
 W_k(A,M)=\frac{(2k+1)A-M}{k(k+1)},\qquad
 d(A,M)=\max_{k\ge1} W_k(A,M)-W_3(A,M).
$$

For $A>0$ the maximum is attained at $k=\lfloor M/A\rfloor$.
An empty cell has zero gain. The full gain $D=\sum_{p\ne q}d(A,M)$
is `combinedGain`. In particular, [`gain_lines`](TupleTransfer/GainLines.lean)
proves the three-line estimate proposed in the previous notes,

$$
 d(A,M)\ \ge\ \max\left(0,\frac{3A-M}{12},\frac{M-4A}{30}\right).
$$

## Bounding $M$ by factoring each member

Fix $n\in C$. For each $m=n+h$ let

$$
 b=p^{\mathbf1_{p\mid m}}q^{\mathbf1_{q\mid m}},\qquad
 r=m/b,\quad a=\operatorname{minFac}(r),\quad s=r/a.
$$

Here $\operatorname{minFac}(1)=1$. Both $p$ and $q$ are removed
from a common member when applicable, one copy each. A repeated
prime may still occur in $r$. Write $m=K_h T_h$ using

| Test on $s$ | Known part $K_h$ | Remaining part $T_h$ |
| --- | ---: | ---: |
| Prime | $m$ | $1$ |
| Otherwise | $ba$ | $s$ |

All prime factors of $K_h$ are known from these tests. Let $F(n)$
be the **union** of their prime divisors in $(u,y]$ over all offsets.
This counts a repeated factor and a factor shared across members
only once. Put

$$
 L=\sum_{n\in C}|F(n)|,\qquad
 B=\sum_{n\in C}\sum_{h\in H}\lfloor\log_{u+1} T_h\rfloor.
$$

Then [`factor_interval`](TupleTransfer/FactorInterval.lean) gives

$$
 2A\le L\le M\le L+B.
$$

Indeed $p,q$ belong to $F(n)$. Every missing trial divides some
$T_h$. The product of the distinct trials dividing $T_h$ divides
$T_h$ itself, and each trial is at least $u+1$. Counting a missing
trial against several remaining parts only enlarges the upper bound.
[`part_limit`](TupleTransfer/Cofactors.lean) proves this product step.

A useful cutoff follows directly from roughness. If $m<b(u+1)^3$,
the cofactor $r$ cannot contain three prime factors counted with
multiplicity. Its quotient $s$ is 1 or prime. Thus $T_h=1$ by
[`unseen_one`](TupleTransfer/Cofactors.lean). If this holds for
every member at every start of the cell, the gain is recovered
exactly by [`exact_local`](TupleTransfer/ProductGain.lean).

For instance, on a two-member pattern, if the two trials hit different
members and $\min(p,q)(u+1)^3>x+\max H$, this settles both members
at that start. When both hit the same member and $pq(u+1)>x+\max H$,
[`forced_product`](TupleTransfer/LargeProducts.lean) gives $m=pq$.
There may still be a second start with a different assignment of the
primes. All starts in the cell must be included before choosing a line.

## The interval gives a lower bound with controlled loss

Set $V=\max(L,\min(3A,L+B))$. On $M\ge2A$, the slope of each active
line relative to line 3 is $1/12-1/(k(k+1))$ with $k\ge2$. It lies
in $[-1/12,1/12]$, is nonpositive up to $k=3$ and nonnegative
thereafter. The function $d$ is smallest on $[3A,4A]$. Consequently
$V$ minimizes $d$ on the whole allowed interval, even when the
interval misses $[3A,4A]$.

[`interval_gain`](TupleTransfer/IntervalGain.lean) proves
$0\le d(A,V)\le d(A,M)\le d(A,V)+B/12$. Summing gives
[`product_gain_bounds`](TupleTransfer/ProductGain.lean),

$$
 \boxed{D_0=\sum_{p\ne q}d(A,V),\qquad
        E=\sum_{p\ne q}B,\qquad 0\le D_0\le D\le D_0+E/12.}
$$

The upper error bound can be loose. An interval wholly above $4A$
already gives a positive lower bound even if $B$ is large.

### Two examples at $x=10^4$, $H=\{0,2\}$, $u=6$, $y=100$

* For $p=23,q=67$ the common product gives the start $1541=23\cdot67$,
  with $1543$ prime. The other start has $3149=47\cdot67$ and
  $3151=23\cdot137$. The hit counts are 2 and 3. Thus $A=2$,
  $L=M=5$, $B=0$ and the gain is $1/12$ for this ordering.
* For $p=13,q=67$ the starts are $869,5159,5291,9581$. At the
  last start $9581=13\cdot67\cdot11$ and $9583=7\cdot37^2$.
  The test leaves $37^2$ unresolved, with capacity
  $\lfloor\log_7(37^2)\rfloor=3$. The interval for the whole cell
  is $[17,20]$. Since $4A=16$, the gain is at least $1/30$.
  The full count $M=18$ gives $2/30$.

## A positive proportion at a smaller starting exponent

Take $y=\lfloor\sqrt{x}\rfloor$ and let $H$ be a fixed admissible
pair. Write $X=(x+1)\rho_H(u)$ for the complete-period expectation,
$f_p=\nu_H(p)/p$ for the fraction of excluded residues, and take
integer floors in the following cutoffs,

$$
 u=x^{2/25},\qquad v=x^{1/10},\qquad w=x^{1/4}.
$$

The idea is to force an excess of third hits using only primes
through $w$. The sizes of $pq$ and $pqr$ leave enough length in
each residue class for the existing [sieve estimates](LOWER.md).

### Uniform estimates per product

The [product estimates](TupleTransfer/ProductClasses.lean) count
sifted starts in **each** residue class modulo $Q$ coprime to the
initial primorial. Relative to $X/Q$ they give the following
eventual bounds simultaneously for all the indicated moduli.

| $Q$ at most | Sieve grid index $j$ | Required inequality | Relative error at most |
| --- | ---: | --- | ---: |
| $x^{1/5}$ | 580 | $(580/60)(2/25)<4/5$ | $1/1000$ |
| $x^{9/20}$ | 410 | $(410/60)(2/25)<11/20$ | $3/50$ |

For $p\ne q$ in $(u,v]$ and $r\in(u,w]$ distinct from both,
$pq\le x^{1/5}$ and $pqr\le x^{9/20}$. The Chinese remainder theorem
counts all possible assignments of hits to members. The number of
distinct residues is the product of the corresponding $\nu_H$ values.
[`double_upper`](TupleTransfer/ProductResidues.lean) and
[`triple_lower`](TupleTransfer/ProductResidues.lean) give, with
$Z=X f_p f_q$,

$$
 A\le1.001 Z,\qquad
 |\{n\in C:r\in U(n)\}|\ge0.94 Z f_r.
$$

### Forcing line 4 to improve on line 3

The frequency sums to $v$ and $w$ approach $2\log(5/4)$ and
$2\log(25/8)$. In particular [`powers_available`](TupleTransfer/ProductMass.lean)
gives respective lower bounds $0.44$ and $2.27$, with
$f_p\le0.005$ on $(u,v]$ for all sufficiently large $x$.
Deleting $p,q$ leaves at least $2.26$ in the second sum.
The two fixed hits contribute $2A$, so

$$
 M-4A \ge (0.94\cdot2.26-2\cdot1.001)Z
          =0.1224 Z,\qquad d(A,M)\ge Z/250.
$$

All trial primes above $w$ contribute with the favorable sign here.
[`gain_small_pair`](TupleTransfer/PowerGain.lean) carries out this
comparison. The distinct ordered pairs carry frequency mass at least
$0.44(0.44-0.005)=0.1914$. The other gains are nonnegative. Modulus
one also gives $R\le1.001 X$. Thus [`power_gain`](TupleTransfer/PowerGain.lean)
proves eventually

$$
 \boxed{D\ge \frac{3X}{4000},\qquad D\ge\frac{R}{1400}.}
$$

This estimates the improvement over the cubic. It gives no guarantee
that the cubic plus this improvement is positive. At the fifth root
the corresponding complete frequency sum tends to $2\log(5/2)<2$.
Even a perfectly accurate independent-residue prediction would no
longer force $M>4A$ by this argument. The grid inequalities above
would also fail at that exponent.

## Application at the fifth root

Return to $u=\lfloor x^{1/5}\rfloor$ and $y=\lfloor\sqrt{x}\rfloor$.
Let $G$ denote the signed cubic gap in [the previous notes](CONDITIONING.md).
[`pairs_of_products`](TupleTransfer/ProductGain.lean) proves that
for an admissible pair the condition

$$
 \boxed{G-D_0\le R/25\quad\text{for arbitrarily large }x}
$$

implies a positive limsup of the normalized prime-pair count.
[`twins_of_products`](TupleTransfer/ProductGain.lean) specializes
this to twins. The displayed condition remains a hypothesis.
In particular, computing $D_0$ alone does not control $G$.

### Finite checks for twins

All columns except the capture fraction are percentages of $R$.
The three-line column uses the full $M$. The large-product column
restricts $D_0$ to $pq(u+1)>x+2$ with all assignments included.
It is part of $D_0$, so adding it again would double count.

| $x$ | Large products | $D_0$ | $D$ | Three lines | $D_0/D$ | $(G-D_0)/R$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 0.60727 | 0.83083 | 0.88422 | 0.88422 | 93.96226 | −1.62353 |
| $10^6$ | 0.73971 | 0.85169 | 0.95247 | 0.94627 | 89.41893 | −1.17248 |
| $10^8$ | 0.73350 | 0.79841 | 0.91898 | 0.90851 | 86.88028 | −0.69230 |
| $10^9$ | 0.73007 | 0.77602 | 0.87509 | 0.86466 | 88.67889 | −0.36448 |
| $10^{10}$ | 0.68538 | 0.71328 | 0.80889 | 0.79779 | 88.17982 | −0.22843 |

Across 19 endpoints the capture fraction ranges from 85.32% to
94.72%. At $10^{10}$, cells with $B=0$ alone recover 0.70215% of
$R$. There is a significant difference between two ways to restrict
the sum to large products $pq(u+1)>x+2$ at this endpoint.

| Further requirement on the whole cell | Gain as % of $R$ | Share of $D$ | Remaining signed gap as % of $R$ |
| --- | ---: | ---: | ---: |
| $m<b(u+1)^3$ for every member of every start | 0.19152 | 23.68% | 0.29333 |
| $B=0$ after the factor tests | 0.68344 | 84.49% | −0.19860 |

The size test can exclude an entire cell when $m=pq$. The **other**
member has $b=1$ and can be large even when prime. The second row
keeps such cells when the factor tests settle all members. In each
of the 19 samples, subtracting just the second row's gain from $G$
already leaves a negative signed gap. The samples give no control
on the eventual density of such cells.

A narrower target is therefore to prove $G-D_{\rm large} \le R/25$ for
arbitrarily large $x$, where $D_{\rm large}$ keeps only the second row.
This would suffice since $D_{\rm large}\le D_0$. Mixed assignments still have
to be counted in these cells, including the ones that also contain
a start with $m=pq$.

The [signed product estimates](SIGNED.md) now bound the contribution
from $pq>x^{9/10}$ unconditionally. They also show that forced
products on a single member have a large effect at the sampled
cutoffs even though their contribution is asymptotically negligible.

From [the checks directory](../checks), run

```sh
g++ -O3 -std=c++17 product_gains.cpp -o /tmp/product_gains
/tmp/product_gains 10 > /tmp/product_gains.csv
diff product_gains.csv /tmp/product_gains.csv
python3 -B test_product_gains.py --table
```

The [C++ scan](../checks/product_gains.cpp) uses the complete
factor lists to simulate the partial test and compare with the true
gain. The [CSV](../checks/product_gains.csv) counts ordered nonempty
cells, cells with $B>0$, and the sum of capacities. Gain columns
are multiplied by 2520. The columns `exact2520` and `large2520`
overlap. Their intersection contributes `exactLarge2520`. The cubic
cofactor restriction in the first row gives `shortLarge2520`.
The [independent checks](../checks/test_product_gains.py)
use direct divisibility and minimize over every integer in the
interval through $10^6$. They compare all 19 full gains against
[the earlier table](../checks/conditioned_twins.csv) and check
the signed inequality with rational arithmetic. The numerical
checks are separate from the [Lean audit](TupleTransfer.lean).
