# Sharing credit across the trial pairs at a start

For twins $H=\{0,2\}$ let $u=\lfloor x^{1/5}\rfloor$ and
$y=\lfloor\sqrt{x}\rfloor$. Write $R$ for the number of starts $0\le n\le x$
with both members coprime to the primorial through $u$.
All trial primes lie in $(u,y]$. Use the [signed test](SIGNED.md)
with the short sum $S=S_{0.9}$ and original tail $T=T_{0.9}$.
The short sum includes the single hits, all ordered pairs with
$pq\le x^{9/10}$, and their original third-hit and adaptive terms.

An **occurrence** specifies a start and an ordered pair of distinct
trial primes. Let $M$ count the [mixed occurrences](REFLECTION.md)
with $pq>x^{9/10}$, where the primes hit opposite members. Let $N_t$
count those with exactly $t$ distinct trial primes dividing $n(n+2)$.
Thus $M=\sum_{t=2}^6 N_t$. In the cumulative notation of the reflection
notes, $M_6=M$ and $M_5=M-N_6$.

The [least-factor calculation](MARGINALS.md) bounds $N_6$ and the
full payment from separate counts on each member. It also improves
the survival inequality below when $N_6$ is retained.

## Two unconditional inequalities

For all sufficiently large $x$ the **original tail** satisfies

$$
 T+\frac{2M-N_6}{12}\le0.0264R.
$$

[`second_twelfth`](TupleTransfer/SixPenalty.lean) proves the earlier
two-term refinement. Each mixed occurrence earns at least $1/12$
under the cubic line, and those with at most five hits earn at
least $2/12$. The six-hit case is the sole exception to the second
payment.

There is a stronger way to bound **survival**. Keep the short sum
fixed and distribute unused credit across pairs of the same start.
Let $R_y$ be the count after the sieve through $y$. Then

$$
 \boxed{ R_y \ \ge\ 0.0261R-S+\frac M4+\frac{11}{12}N_6. }
$$

Indeed [`shared_reference_bound`](TupleTransfer/SharedGap.lean)
gives $0.0525R\le R_y+S+T_{\rm shared}$, and
[`shared_tail_bound`](TupleTransfer/SharedGap.lean) gives

$$
 T_{\rm shared}+\frac M4+\frac{11}{12}N_6\le0.0264R.
$$

The distinction between the two tails matters. The original signed
tail uses credits optimized within cells. The shared tail uses the
same reference term and a payment justified across all cells of a
single start. No comparison between the two actual tails is assumed.

Consequently [`short_survival`](TupleTransfer/SharedTest.lean) proves

$$
 S\le 0.0136R+\frac M4+\frac{11}{12}N_6
 \quad\Longrightarrow\quad R_y\ge R/80
$$

for all sufficiently large $x$. If the hypothesis holds for arbitrarily
large $x$, [`pairs_of_sharing`](TupleTransfer/SharedTest.lean) gives
a positive limsup of the normalized twin count.
[`twins_of_quarter`](TupleTransfer/SharedTest.lean) allows the simpler
test with just $M/4$ added. For the filtered short sum,
[`twins_of_shared_mixed`](TupleTransfer/SharedTest.lean) requires
a fixed $c<0.0136$ in place of $0.0136$ to absorb the change from
removing forced products. **The unbounded sequence remains open.**

## Why six hits leave so many fixed pairs

Consider a start with at least one mixed tail occurrence. Put $X=x+2$.
Call a pair large if $pq(u+1)>X$. This is the criterion for possible
adaptive optimization. The tail condition $pq>x^{9/10}$ is stricter
for large $x$. Call a pair fixed when $pq(u+1)\le X$, so the signed
test must use the cubic line there.

1. **Split the hits by member.** A trial prime cannot divide both
   members since their difference is 2. A mixed tail occurrence puts
   a prime above $x^{2/5}$ on each member. The earlier
   [member bound](TupleTransfer/TailMembers.lean) leaves at most three
   hits on either. Six hits therefore force a $3+3$ split. Moreover,
   [`six_products`](TupleTransfer/SixProducts.lean) proves that each
   member equals the product of its three distinct trial primes.
   Any additional nontrivial factor would be at least $u+1$ by
   initial sieving. The two other distinct primes have product at
   least $(u+1)^2+1$, which rules out even a repeated factor at $x+2$.

2. **Every pair within a triple is fixed.** Its third prime is at
   least $u+1$. Also, two distinct primes above $x^{2/5}$ would
   have product times $u+1$ greater than $X$. The extra unit between
   distinct integers covers the endpoint shift in
   [`late_product`](TupleTransfer/TailTriples.lean).
   Thus a triple has at most one possible mixed tail prime.

3. **All large pairs across the triples share an endpoint.** If
   $a,c$ hit one member and $b,d$ hit the other with $a\ne c$ and
   $b\ne d$, two disjoint large pairs would imply

   $$
   X^2 < [ab(u+1)][cd(u+1)]
       = [ac(u+1)][bd(u+1)]\le X^2.
   $$

   In a bipartite graph where every two edges meet, all edges share
   a vertex. Indeed, once two edges share their left endpoint and
   have different right endpoints, any third edge meeting both must
   use that left endpoint. [`cross_star`](TupleTransfer/TripleStar.lean)
   bounds the number of large unordered pairs by three.

Hence at least $30-2\cdot3=24$ ordered pairs are fixed, while at most
two ordered pairs are mixed tail occurrences. This is
[`six_pattern`](TupleTransfer/HitPatterns.lean).
At five hits the split is $3+2$. The triple alone supplies six fixed
ordered pairs and at most one possible tail prime. There are at most
four ordered mixed tail pairs by [`five_pattern`](TupleTransfer/HitPatterns.lean).

## The payment calculation

A start with $t>0$ hits has already been charged $t$ times in the
single-hit sum. We can return at most $t-1$ without making a false
survivor. Paying $1/t$ on each of its $t(t-1)$ ordered pairs uses
that amount exactly. Every allowed line pays at most $1/t$.
The fixed line pays $W_3(1,t)=(7-t)/12$.

Let $E$ count ordered mixed tail occurrences at this start, and $F$
the fixed ordered pairs. To pay $g(t)$ to a mixed tail occurrence,
it suffices that

$$
 E\left(g(t)-\frac1t\right)
 \le F\left(\frac1t-\frac{7-t}{12}\right).
$$

This gives the following rates, using the full reciprocal for
every other short pair as a worst case.

| $t$ | Upper bound on $E$ | Lower bound on $F$ | Unused per fixed pair | $g(t)$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | | | | $1/2$ |
| 3 | | | | $1/3$ |
| 4 | | | | $1/4$ |
| 5 | 4 | 6 | $1/30$ | $1/4$ |
| 6 | 2 | 24 | $1/12$ | $7/6$ |

At six hits the 24 fixed pairs release two units in total. The
two tail occurrences can each use one unit in addition to $1/6$.
The rate $7/6$ is per ordered occurrence. Total recovery never
exceeds five at this start. At five hits the six fixed pairs release
$1/5$, enough to increase each of four payments by $1/20$.

[`share_budget`](TupleTransfer/HitPatterns.lean) proves this calculation.
[`payment_budget`](TupleTransfer/SharedPayments.lean) keeps the chosen
short-cell line for every start, gives zero to other tail occurrences
and applies the inequality once per start. This avoids spending the
same unused credit twice. [`sharing_sieve`](TupleTransfer/SharedPayments.lean)
changes the order of summation and proves the finite lower sieve.
[`shared_identity`](TupleTransfer/SharedGap.lean) relates it to the
original short sum. The exact payment used in the proof is

$$
 \sum_{t=2}^6 N_t g(t)
 = M/4+11N_6/12+N_2/4+N_3/12.
$$

[`shared_lower`](TupleTransfer/TailAmounts.lean) drops the final two
nonnegative terms so only $M$ and $N_6$ need estimating.

## A sharp six-hit example

The 19 endpoint scans below did not encounter a three-edge star.
A separate search found one. Set $x=9\,421\,384\,958\,864\,761$,
$u=1566$ and $p=97\,063\,819=\sqrt x$. The start has

$$
 \begin{aligned}
 n   &=9\,417\,735\,553\,397\,999=1973\cdot49177\cdot p,\\
 n+2 &=9\,417\,735\,553\,398\,001=61949\cdot61979\cdot2452831 .
 \end{aligned}
$$

The three large unordered pairs join $p$ to the three primes on
the right. Only the pair with $2452831$ exceeds $x^{9/10}$. Thus
$F=24$ and $E=2$ simultaneously. The worst-case payment calculation
is tight since $24/12+4/6+2(7/6)=5$. This proves sharpness of the
pair count and of this calculation under the reciprocal upper bound
on the four remaining pairs. Their actual chosen lines may pay less.

[The regression test](../checks/test_shared_credit.py) verifies the
factorizations, primality, fifth and square roots, and all 30 ordered
pair comparisons using integers. The example is a finite check
separate from the Lean proofs of the general bounds.

## A further asymptotic deduction

The following argument is on paper. The audited sharing inequality
above includes every exceptional start at its finite rate.

**A member with exactly two hits is rare in the mixed tail.**
Write $v=u+1$ and let $m$ be this member. It has a tail prime
$p>x^{2/5}$ and a second trial prime $r>u$. There are three cases.

* If $m=pr$ and $mv>X$, the pair is a large same-member
  incidence. [`same_negligible`](TupleTransfer/SameMass.lean)
  bounds their total by $o(R)$.
* If $m=pr$ and $mv\le X$, there are at most $O(X/v)$ starts.
* If $m=prk$ with $k>1$, then $k\le X/(pr)=O(x^{2/5})<\sqrt x$
  eventually. Every prime factor of $k$ exceeds $u$ by the initial
  sieve and so is a trial. Since exactly two trials hit $m$, one
  must repeat. For either offset the number of positive members
  divisible by a square of an integer greater than $u$ is at most
  $X\sum_{d>u}d^{-2}\le X/u$.

The fifth-root lower bound $R\gg x/\log^2 x$ makes all three
contributions $o(R)$. Each start carries at most 30 ordered pairs.
In particular $N_3+N_5=o(R)$, since the only splits for these counts
are $1+2$ and $2+3$ up to order. The $2+2$ part of $N_4$ is also
negligible. This conclusion is asymptotic. The corresponding terms
are still sizeable in the tables.

**Three-edge stars are also rare.** If the common prime is $p$
and the opposite triple is $q,r,s$ with $pq>x^{9/10}$, then

$$
 X^2 < p^2rsv^2,\qquad qrs\le X,\qquad p^2\le x.
$$

It follows that $u^2\le x^{2/5}<q<v^2$. There are at most $2u+1$
integer choices for $q$ and at most $\sqrt x$ choices for $p$.
[Reflection](REFLECTION.md) bounds occurrences for each ordered
pair by $1+(x+1)/(3pq)=O(x^{1/10})$. Including both orders gives
$O(x^{4/5})=o(R)$ occurrences even without counting primes in
short intervals.

With at most two large unordered pairs, $F\ge26$ at six hits.
The payment inequality then permits $1/6+26/24=5/4$ on each of
the two mixed tail occurrences. Using the finite rate on the
exceptional stars costs only $o(R)$. Thus the same proof on paper
gives

$$
 R_y\ge 0.0261R-S+N_2/2+N_4/4+5N_6/4-o(R).
$$

This isolates the even hit counts as the main terms. Turning the
inequality into a positive lower bound still needs control of the
signed short sum relative to these counts.

## Numerical comparison

The [segmented scan](../checks/shared_credit.cpp) counts every
ordered mixed tail occurrence at the [19 endpoints](../checks/shared_credit.csv)
from $10^4$ to $10^{10}$. It also verifies the six-hit products and
common endpoint, and the per-start payment inequality. All columns
below are percentages of $R$. Each allowance includes the initial
$1.36\%$. The second twelfth uses $(2M-N_6)/12$, the quarter uses
$M/4$, and the shared column adds the $11N_6/12$ bonus.

| $x$ | Second twelfth | Quarter | Shared | Original $S$ | Filtered $S$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 1.96060 | 2.26090 | 2.26090 | 0.10533 | 4.74331 |
| $10^6$ | 2.05502 | 2.41972 | 2.54578 | 1.25432 | 4.89384 |
| $10^8$ | 2.08665 | 2.48020 | 2.70182 | 1.75937 | 4.28204 |
| $10^9$ | 2.08611 | 2.48093 | 2.71382 | 2.06528 | 4.15212 |
| $2\cdot10^9$ | 2.08930 | 2.48742 | 2.73283 | 2.09956 | 4.04910 |
| $5\cdot10^9$ | 2.08680 | 2.48538 | 2.74341 | 2.13433 | 3.91654 |
| $10^{10}$ | 2.08963 | 2.49256 | 2.77212 | 2.09284 | 3.74258 |

The original sum exceeds the second-twelfth allowance at the final
three endpoints. It clears even the quarter allowance at all 19.
The filtered sum exceeds the allowance even with the two extra terms
for $N_2,N_3$ at every endpoint. At $10^{10}$ the full allowance
is $3.00239\%$. The [effect of removing same-member starts](SIGNED.md)
is still substantial at this scale. The table compares the proposed
short-product inequalities. It gives no effective starting point
for the asymptotic reference bounds.

### Reproduction

From [checks](../checks) run

```sh
g++ -O3 -std=c++17 -Wall -Wextra shared_credit.cpp -o /tmp/shared_credit
awk -F, 'NR > 1 {print $1,$3}' signed_tail.csv | /tmp/shared_credit > /tmp/shared_credit.csv
diff shared_credit.csv /tmp/shared_credit.csv
python3 -B test_shared_credit.py --table
```

The input is $x$ and $\lfloor x^{9/10}\rfloor$ from the earlier
[signed scan](../checks/signed_tail.csv). In the output, `t2`
through `t6` are the $N_t$. The column `t5_four` counts ordered
occurrences at five-hit starts with four mixed tail pairs, and
`star1` through `star3` group $N_6$ by the number of large unordered
pairs. The Python checks compare all overlapping counts with
[the reflected enumeration](../checks/reflected_hits.csv), regenerate
the small cases directly by trial division and use rational enclosures
for the signed sums. The [Lean audit](TupleTransfer.lean) checks
the proof modules independently.
