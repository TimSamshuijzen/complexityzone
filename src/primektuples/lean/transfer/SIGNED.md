# The signed estimate by prime product

For a fixed admissible pair $H$, put $u=\lfloor x^{1/5}\rfloor$,
$y=\lfloor\sqrt{x}\rfloor$ and let $R$ be the number of starts
$0\le n\le x$ that survive through $u$. Use the [cubic gap](CONCENTRATION.md)
$G$ and the [gain from fully resolved large products](GAINS.md)
$D_{\rm large}$. The target of this calculation is

$$
 \mathcal G=G-D_{\rm large}\le R/25
 \qquad\text{for arbitrarily large }x.
$$

**The full estimate remains open.** [`pairs_of_resolved`](TupleTransfer/ResolvedProducts.lean)
shows why it matters. It would give a positive limsup of the normalized
prime-pair count, in particular infinitely many twins for $H=\{0,2\}$.

Two parts can be settled unconditionally. The first is a bound for
the signed contribution of the largest products. The second shows
that forced products on a single member change the gap by $o(R)$.
The second effect is still large at every sampled cutoff.

## Which terms are bounded

Index the primes in $(u,y]$ in increasing order and put
$f_p=\nu_H(p)/p$, $L=\sum_p f_p$. For $p\ne q$ let $C_{pq}$ be
the starts hit by both, $A=|C_{pq}|$, and $M=\sum_{n\in C_{pq}}t(n)$,
where $t(n)$ counts all distinct trial primes hitting the tuple.
Write $W_k=((2k+1)A-M)/(k(k+1))$.

Use the maximum over $k\ge1$ only when $pq(u+1)>x+\max H$ and
the remaining capacity $B$ of the entire cell is zero. Use $W_3$
in all other cells. Call the resulting credit $W_{pq}$. For a
resolved cell this is the same optimization as in the full sieve
by [`product_local_bounds`](TupleTransfer/ProductGain.lean).
[`resolved_gap`](TupleTransfer/ResolvedProducts.lean) gives the identity

$$
 \mathcal G=\Delta_1+\sum_{p\ne q} e_{pq},\qquad
 e_{pq}=R f_p f_q\frac{5-L+f_p+f_q}{12}-W_{pq}.
$$

The sum is ordered. Set $T_\beta=\sum_{pq>x^\beta} e_{pq}$ and
$S_\beta=\Delta_1+\sum_{pq\le x^\beta}e_{pq}$. The third prime
in $M$ can run through the whole trial interval in either sum.

The following bounds hold for every sufficiently large $x$.

| Tail | Proven upper bound | Sufficient remaining estimate |
| --- | ---: | ---: |
| [`tail_88`](TupleTransfer/SignedTail.lean) for $\beta=22/25$ | $T_\beta\le0.0399R$ | $S_\beta\le0.0001R$ |
| [`tail_90`](TupleTransfer/SignedTail.lean) for $\beta=9/10$ | $T_\beta\le0.0264R$ | $S_\beta\le0.0136R$ |

Only the middle column is unconditional. The right column needs to
hold on an unbounded sequence. [`resolved_of_short_90`](TupleTransfer/SignedTail.lean)
proves that the second such estimate implies the original target.
These are upper bounds for signed sums. Neither controls the sum
of absolute errors.

### Why the actual credits in the tail have the right sign

Suppose $pq(u+1)>x+\max H=X$. Every distinct trial prime hitting
a start divides the product of its two members. That product is
at most $X^2$. If six other trials hit, their product is at least
$(u+1)^5(u+2)$ since at least one is strictly greater than $u+1$.
For $u\ge\max H$ we have

$$
 X\le (u+1)^5+u\le (u+1)^4(u+2).
$$

Thus $pq$ times the six factors exceeds $X^2$. This works at the
edge of a fifth-power interval and includes mixed assignments.
[`seven_hits`](TupleTransfer/FactorPacking.lean) proves $t\le7$,
so $M\le7A$ and $W_{pq}\ge W_3=(7A-M)/12\ge0$. Every product
in either tail satisfies the size condition eventually. This also
bounds the same two tails if we use the cubic everywhere.

### Bounding the frequency of a curved region

Let $s_p=\sum_{r\ge p} f_r$ with the sum confined to the trial
interval. The frequency is included at its own endpoint. If
$s_p+s_q\le c$ for every pair in a region, then its total weight
is at most $c^2/2$. Indeed, let $J$ be the first primes with a
nonempty row. Each such row has second-prime mass at most $c-s_p$
by considering its smallest second prime. For $F=\sum_{p\in J}f_p$,

$$
 \sum_{p\in J}f_p(c-s_p)
 \le cF-F^2/2\le c^2/2.
$$

The first inequality counts at least one ordering of each pair
in $\sum_{p\in J} f_p s_p$, with the diagonal included.
[`triangle_mass`](TupleTransfer/WeightTriangle.lean) proves this
finite inequality without an approximation.

Now $p,q\le y$ and $pq>x^\beta$ imply

$$
 \log p\,\log q\ \ge\ (2\beta-1)(\log y)^2.
$$

Expand $(\log y-\log p)(\log y-\log q)\ge0$ and use
$\log p+\log q\ge 2\beta\log y$. Write $\rho_H$ for the
complete-period survival density. The convergence of
$\log(\rho_H(z)(\log z)^2)$ to a finite constant is uniform
for $z\ge u$ as $u\to\infty$. Combining the product inequality
with $s_p\le f_p+\log\rho_H(p)-\log\rho_H(y)$ gives

$$
 s_p+s_q\le -2\log(2\beta-1)+o(1).
$$

See [`density_rectangle`](TupleTransfer/ProductLogs.lean) and
[`tail_freq`](TupleTransfer/PrimeTriangle.lean). The maximum
individual frequency tends to zero and $L\to2\log(5/2)>1.83$.
[`triangle_cost`](TupleTransfer/TriangleCost.lean) uses
$(5-L+f_p+f_q)/12\le1057/4000$ and $c=0.5495$ or $0.447$.
Multiplication by $c^2/2$ gives the two displayed tail bounds,
with the numerical comparisons proved in Lean.

## A contribution that vanishes even at the full cutoff

Let $N$ count incidences $(n,p,q)$ in large-product cells for
which both primes hit the same member $n+h$. The initial sieve
forces $n+h=pq$ by [`forced_product`](TupleTransfer/LargeProducts.lean).
In particular, at fixed $n,p,h$ there is at most one $q$.

Split at $v=\lfloor\sqrt{x}\exp(-\sqrt{\log x})\rfloor$.

* For $p\le v$, each ordered pair accounts for at most $|H|$
  starts. Even the crude bound $|H|vy$ is $o(x/(\log x)^2)$.
* For $p>v$, use uniqueness of $q$ and the upper sieve for
  starts $n\equiv-h\bmod p$ at the **initial** depth $u$.
  There is no assumption that $p$ was the first prime to hit.
  [`same_row_bound`](TupleTransfer/OuterRows.lean) bounds the row by
  $K_H(x+1)\rho_H(u)f_p$. The sum of the frequencies beyond $v$
  tends to zero since $v$ and $y$ both have logarithmic depth $1/2$.

The lower bound for $R$ at the fifth root now gives $N=o(R)$ by
[`same_negligible`](TupleTransfer/SameMass.lean).

Delete just those incidences from the credits. Keep the decision
to optimize or use line 3 from the **original** cell, and reoptimize
the line on the remaining starts when allowed. In the large-product
region all remaining assignments are mixed, as proved by
[`mixed_only`](TupleTransfer/MixedEstimate.lean). The model term,
$R$ and $\Delta_1$ are unchanged.

For $1\le t\le7$, every line has $|W_k(1,t)|\le2$. Evaluating each
optimizer on the other population bounds the change in either
direction by twice the number removed. The [stability proof](TupleTransfer/MixedCredit.lean)
therefore gives [`mixed_uniform`](TupleTransfer/MixedEstimate.lean),

$$
 \left|\mathcal G_{\rm mixed}-\mathcal G\right|\le 2N=o(R).
$$

This holds uniformly for **any selection of ordered pairs**, including
the moving short-product region. With a fixed strict margin, it is
enough to prove $S_{0.9,\rm mixed}\le cR$ for some $c<0.0136$ on
an unbounded sequence by [`resolved_of_mixed`](TupleTransfer/MixedEstimate.lean).
Allowing a cell to become eligible for optimization after deletion
would be a different test.

For twins, [reflection and separate member bounds](REFLECTION.md)
give a stronger version. With $M$ the ordered mixed count above
$x^{9/10}$, [`reflected_tail`](TupleTransfer/ReflectedTail.lean)
proves $T_{0.9}\le 0.0264R-M/12$ eventually. Thus $M/12$ can be
added to the right side of the sufficient short-product estimate.
The [six-hit analysis](SHARING.md) improves the original tail
bound further and derives a stronger test by sharing credit across
pairs while keeping the short sum fixed.

## Why the sample signs need care

For $H=\{0,2\}$, all entries below are percentages of $R$.

| $x$ | $\mathcal G$ | $T_{0.9}$ | $S_{0.9}$ | $S_{0.9,\rm mixed}$ | $\mathcal G_{\rm mixed}$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | −1.39997 | −1.50531 | 0.10533 | 4.74331 | 5.42352 |
| $10^6$ | −1.05970 | −2.31402 | 1.25432 | 4.89384 | 6.08243 |
| $10^8$ | −0.62560 | −2.38497 | 1.75937 | 4.28204 | 5.46850 |
| $10^9$ | −0.31688 | −2.38217 | 2.06528 | 4.15212 | 5.32527 |
| $10^{10}$ | −0.19859 | −2.29143 | 2.09284 | 3.74258 | 4.89753 |

The original gap is negative at all 19 endpoints. After the deletion
the full gap exceeds 4% at all 19. At $10^{10}$ the change is about
5.10 percentage points, even though its limit is zero. This is a
finite-size effect large enough to reverse the test at every sample.
The two tests can still have the same limiting behavior. The stronger
1.36% sufficient bound for $S_{0.9}$ also fails at every sample from
$5\cdot10^6$ onward.

Even the **sign of the tail** changes. At $10^{10}$, deleting the
forced credits changes $T_{0.9}/R$ from $-2.29143\%$ to $+1.15495\%$.
The modified tail lies strictly between 0 and 1.2% of $R$ at every
sample. A bound of $1.2\%$ on the modified tail would leave $2.8\%$
for the modified short sum before allowing for the $o(R)$ term.
At $10^{10}$ the latter sum still takes $3.74258\%$.

The proof of the original 2.64% ceiling uses only the nonnegativity
of the actual credits in the tail. The [new lower bound](REFLECTION.md)
proves that the mixed occurrences pay at least $M/12$. The size
of $M/R$ along an unbounded sequence remains open. The data also
point to a need for more cancellation in the short sum.

### Reproducing the calculations

From [the checks directory](../checks), use

```sh
g++ -O3 -std=c++17 product_gains.cpp -o /tmp/product_gains
python3 -B test_signed_tail.py --cuts | /tmp/product_gains 10 --tails > /tmp/signed_tail.csv
diff signed_tail.csv /tmp/signed_tail.csv
python3 -B test_signed_tail.py --table
```

The [scan](../checks/product_gains.cpp) reads the integer product
cutoffs computed by exact powering and bisection. The [table](../checks/signed_tail.csv)
records counts and ordered credits scaled by 2520. The two change
columns are the original credit minus the credit after deletion,
for the full sum and for $pq\le x^{9/10}$. The [tests](../checks/test_signed_tail.py)
check the full credit against the previous two tables, independently
enumerate ordered pairs through $10^6$, and enclose each tail model
using rational lower and upper bounds on every $f_p$. The numerical
checks are separate from the [Lean audit](TupleTransfer.lean).
