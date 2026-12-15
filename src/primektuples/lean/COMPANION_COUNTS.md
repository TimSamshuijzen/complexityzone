# Distinguishing isolated marks with short divisor products

## What changes

The [ordered trial bound](ORDERED_TRIALS.md) pays for a mark on a
semiprime even though a semiprime has no pair of trial primes. Two
separate counts reduce this loss. One tests a divisor on each member.
The other tests a pair of trial primes on just one member. We compare
their totals on intervals of a cofactor. We never require all three
prime tests in a single summand.

At $x=10^9$ and cofactor width 21, the full-window score increases
from $-200123$ to $5570458$. The new lower bound is **1,856,820
eligible prime pairs**. At least 91.23% of the previous semiprime
mark weight is discarded.

There is also a result for growing endpoints. Write $L=\log X$ and
take width $D=\lceil L\rceil$. For the fixed gap two,

$$
\boxed{U^-\le U\le U^+,\qquad U^+-U^-=O(X/L^3).}
$$

Here $U$ is the entire long mixed term of the local test. Both endpoints
of this interval use short divisor counts. The same error bound applies
to the weight of semiprime marks still exposed to a possible charge.

[Lean](BitstringSieve/CompanionCounts.lean) checks the finite
inequalities, including the comparison to the old score, the bound
in terms of collisions, and the conditional infinitude theorem.
The asymptotic collision estimate in Section 5 is a mathematical
proof outside Lean. We do not have a proof that the new score is
positive at arbitrarily large cutoffs.

## 1. Two separate counts

Fix $X=x+2$, $u=\lfloor X^{1/5}\rfloor$. Use the same starts
$2\le n\le x$ as before. Both members are squarefree and have all
prime factors above $u$. Orient each pair as $(m,t)$ in both ways,
keeping the signs separate. Write

$$
P(t)=\{p\mid t:p\text{ prime and }p^2\le t\},\qquad
B(t)=\{b\mid t:1<b,\ b^2\le t\}.
$$

A row is an eligible start in one orientation together with $b\in B(t)$.
Write $k=t/b$. Group the rows by the three labels

$$
\left(\text{orientation},\, b,\,\left\lfloor k/D\right\rfloor\right)
$$

for any positive integer $D$. Thus the intervals are half-open and
start at multiples of $D$. The labels are fixed before counting.
Write $N_C$ for the number of rows of a group $C$.

For the direct estimate define

$$
A_i=\#\{a\in P(m):bX<at\},\qquad
G_i=\mathbf1_{\{\exists p<q\text{ in }P(t),\ t/(pq)=b\}} .
$$

In the first pass we enumerate $a,b$ with $ab\le\sqrt{mt}\le X$.
In the second pass enumerate $p<q$ in $P(t)$, compute $b=t/(pq)$,
and retain $b\in B(t)$. The tested product $pq$ divides $t$.
For given $t,b$ such a pair is unique by prime factorization.
No information about the trial primes of $m$ is needed for this pass.

To prove the bound, temporarily join the two passes on individual
rows. A pair with $apq>X$ has $pq>\sqrt X$ and leaves
$1<b<\sqrt t$. Conversely $bX<at$ with $t=bpq$ implies $apq>X$.
Counting both orders of $p,q$ therefore gives the exact identity

$$
 U=2\sum_i A_iG_i .
$$

The join is used only in the proof and in diagnostics. The proposed
estimate takes separate sums $A_C=\sum_{i\in C}A_i$ and
$G_C=\sum_{i\in C}G_i$. Since $0\le A_i\le4$ and $G_i$ is a bit,

$$
\ell_C=[A_C-4(N_C-G_C)]_+,\qquad
h_C=\min(A_C,4G_C),\qquad
\ell_C\le\sum_{i\in C}A_iG_i\le h_C .
$$

At most $4(N_C-G_C)$ units can occur on rows without a witness.
The upper bound follows by summing $A_iG_i\le A_i$ and
$A_iG_i\le4G_i$ separately. Take $U^-=2\sum_C\ell_C$ and
$U^+=2\sum_C h_C$.

**Scope of the product restriction.** The original eligibility
conditions remain in place. Each additional divisor product in either
pass is at most $X$. Taking a minimum after summation makes the
result nonlinear in the two sets of counts. In particular this
does not give a single linear sieve weight with a uniform distribution
theorem. The intervals can have very few eligible rows. Finer
localization trades a smaller error for more detailed distribution
information.

## 2. A filter specifically for the marks

The [earlier upper bound](ORDERED_TRIALS.md#2-a-short-upper-bound-for-the-whole-long-term)
was $H=M+R+J$, where $M$ is mark weight, $R$ is the recovery sum,
and $J$ is the composite-divisor charge called $\sum D_a$ there.
Keep $R,J$ unchanged. For the new mark count use the same groups and
the two columns

$$
\begin{aligned}
W_i&=\mathbf1_{b\in P(t)}
     \#\{a\in P(m): bX<at,\ ab^2>X\},\\
T_i&=\mathbf1_{\{b\in P(t),\ \exists p<q\text{ in }P(t):
                         t/(pq)=b,\ p<b\}} .
\end{aligned}
$$

The square in $ab^2>X$ is a size comparison. The first column tests
only $ab$. The second column uses $t$ alone. Equivalently, on the
prime keys it asks for a distinct trial partner $g$ of $b$ with
$1<t/(bg)<\min(b,g)$. Indeed a composite leftover would exceed
$X^{2/5}$, so the two larger primes would already force $t>X$.
Every semiprime has $T_i=0$. On a balanced three-prime member only
the two largest primes have $T_i=1$.

Here is why those two suffice. Assume there is a long pair leaving
a prime complement. Then $t=cde$ with $c<d<e$ all trials, by
[the prime-complement lemma](BitstringSieve/OrderedTrials.lean).
For a fixed $a$ let $h(f)=\mathbf1_{fX<at}$.

* If $acd>X$, both $d$ and $e$ are marked, and together pay six.
  Even if $c$ is marked it is dispensable.
* If $acd\le X$, neither $c$ nor $e$ is marked. The recovery term
  for $c,d$, together with the possible mark on $d$, pays at least
  $2h(c)+2h(d)$. This also explains why discarding every single
  mark unconditionally would be invalid. A lone middle mark can
  be needed here.
* If every long pair leaves a composite complement, $J$ pays for
  all of them by the injectivity of the complement map.

We can consequently replace $M=3\sum_i W_i$ by

$$
M_* = 3\sum_C\min\left(\sum_{i\in C}W_i,\ 4\sum_{i\in C}T_i\right),
\qquad U\le H_*:=M_*+R+J\le H.
$$

This retains the essential simultaneous marks without testing
$ad e$ directly. A group with no companion contributes zero.
The upper bound holds for every width even if many unrelated starts
fall in the same group.

### Three examples at $x=10^6$

Here $X=1000002$, $u=15$, $D=14$ and $t=m+2$ throughout.

* **Remove an isolated mark.** For $m=389\cdot739=287471$,
  $t=103\cdot2791$. The trial $a=389$ marks $b=103$. The group
  $b=103$, $2786\le k<2800$ has exactly two eligible rows.
  The other has $t=103\cdot2797$. Both are semiprimes, so the
  companion column is zero and the three units disappear.
* **Keep a lone middle mark.** For $m=373\cdot479=178667$,
  $t=29\cdot61\cdot101$. Only $61$ is marked. Its companion $101$
  is a trial even though it fails the order test. The two pairs
  containing $101$ are long, and $373\cdot29\cdot61$ is short.
  The mark pays three units and recovery pays one, exactly the
  four ordered intersections.
* **Keep simultaneous marks.** For $m=521\cdot601=313121$,
  $t=17\cdot113\cdot163$. Even $521\cdot17\cdot113=1000841>X$.
  The marks on $113$ and $163$ each have a companion, so together
  they cover all six orders.

## 3. What the prime-pair test now requires

Let $N$ count eligible prime pairs, $K$ be the [local binary
weight](ORDERED_TRIALS.md#1-the-local-binary-weight) per start and
$C_{\rm loc}$ the score before the long subtraction. Use both
orientations in every total. The new score $S_D$ satisfies

$$
 C_{\rm loc}-H\ \le\
 S_D:=C_{\rm loc}-\min(H_*,U^+)\ \le\
 \sum K=C_{\rm loc}-U\ \le\ 3N .
$$

All terms needed to compute $S_D$ use the short products described
above. The [formalization](BitstringSieve/CompanionCounts.lean)
proves `score_bounds` and `lower_bound` for any fixed gap and sample.
Positive scores at unbounded roughness cutoffs suffice by `supply`.

At gap two and width $\lceil L\rceil$, Section 5 yields

$$
 0\le \sum K-S_D\le U^+-U^-=O(X/L^3).
$$

Thus on the $X/L^2$ scale there is no loss from replacing the local
mixed moment by these short counts. For example, positive limsup of
$\sum K/(X/L^2)$ is equivalent to positive limsup of $S_D/(X/L^2)$.
The error bound alone does not preserve a positive score of arbitrary
small size.

## 4. The only possible error comes from collisions

Let $\mathcal C_D=\sum_C\binom{N_C}{2}$, the number of unordered
pairs of distinct rows sharing a group. For every group,

$$
h_C-\ell_C\le 4G_C(N_C-G_C)\le4\binom{N_C}{2}.
$$

If the right column is constant on a group, the two bounds agree
exactly. Otherwise use $h_C\le4G_C$ and $N_C-G_C\ge1$.
Thus $U^+-U^-\le8\mathcal C_D$. The Lean lemmas `width`, `gap`
and `interval_gap` count ordered collisions instead.

Define the **exposed semiprime weight** to be the old semiprime mark
weight on rows in groups containing at least one $T_i=1$. This is an
upper bound on the increase in $M_*$ caused by all semiprime rows.
Each exposed semiprime row has a distinct partner row of another type
in its group. Pair each with any one such witness. These pairs are
distinct because one endpoint is the unique semiprime in the pair.
Each row has at most twelve units of mark weight. Hence

$$
 \text{exposed semiprime weight}\le12\mathcal C_D.
$$

This statement bounds the absolute residual. A uniform percentage
improvement would also require a lower bound for the old semiprime
mark weight.

## 5. Counting collisions at the fixed gap

Here is a self-contained upper sieve calculation. Uniformly for
$\log X\le D\le(\log X)^3$ we have

$$
\mathcal C_D\ll XD/L^4 .
$$

In particular widths $\lceil L\rceil$ and $\lceil L^{3/2}\rceil$
give errors $O(X/L^3)$ and $O(X/L^{5/2})$, respectively.

### Four forbidden residues

Fix one orientation, say $m=t+\epsilon$ with $\epsilon=\pm2$.
A collision has $t=bk,\ t'=b(k+h)$ for an integer $0<h<D$.
This follows from equality of the interval labels and distinctness
of the starts. Put $Y=X/b\ge\sqrt X$. For an upper bound ignore
the interval boundaries, squarefreeness, and the other endpoint
conditions, retaining $1\le k\le Y$ and roughness of

$$
 k,\quad k+h,\quad bk+\epsilon,\quad b(k+h)+\epsilon .
$$

Every prime dividing $b$ exceeds $u$. For primes $5\le p\le z=X^{1/300}$
discard those dividing the nonzero integer

$$
 \Delta=h(bh-2)(bh+2).
$$

For large $X$, $b>u>2$ and $z\le u$. At every remaining prime the
four forbidden residues of $k$ are distinct. They are
$0,-h,-\epsilon/b,-h-\epsilon/b$ modulo $p$. Denote the retained
set of primes by $\mathcal P$.

### A uniform sieve bound

Take $Z=X^{1/24}$. Use squarefree $d$ composed of primes in
$\mathcal P$, with $d\le Z$, and write

$$
 g(d)=\prod_{p\mid d}4/p,\quad
 w(d)=\prod_{p\mid d}\frac{4}{p-4},\quad
 G=\sum_{d\le Z}w(d).
$$

All divisor sums in this calculation are over the indicated support,
including 1. Let $I_d(k)$ mean that $k$ lies in a forbidden residue
at every prime dividing $d$. For real weights $\lambda_1=1$ the
square $(\sum_d\lambda_d I_d(k))^2$ majorizes the survivor indicator.
The Chinese remainder theorem gives $4^{\omega([d,e])}$ classes
for $I_d I_e$, so the main term of the upper bound is

$$
 Y\sum_{d,e}\lambda_d\lambda_e g([d,e])
  =Y\sum_r\frac1{w(r)}
         \left(\sum_{r\mid d}\lambda_d g(d)\right)^2 .
$$

The identity follows from $1/g((d,e))=\sum_{r\mid(d,e)}1/w(r)$.
Set the inner sum equal to $\mu(r)w(r)/G$. Inverting on multiples
gives

$$
 \lambda_d=\frac{\mu(d) w(d)}{G g(d)}
    \sum_{\substack{s\le Z/d\\(s,d)=1}} w(s).
$$

This gives $\lambda_1=1$ and $|\lambda_d|\le1$. Indeed the numerator
after division by $g(d)$ and removal of the sign counts the weights
of $s$ times all divisors of $d$, all present in $G$, since
$w(d)/g(d)=\prod_{p\mid d}(1+w(p))$. The main term is $Y/G$ and
the total rounding error is at most $Z^4$, using
$4^{\omega([d,e])}\le[d,e]\le Z^2$.

For the unrestricted product $\prod_{p\in\mathcal P}(1+w(p))$
normalize the weights to a probability distribution on its divisors.
Then $\mathbb E\log d=\sum_{p\in\mathcal P}4\log p/p\le8\log z$.
Here $\sum_{p\le y}\log p/p\le2\log y$ follows by bounding
$\sum_{p\le y}\lfloor y/p\rfloor\log p$ by $\log(\lfloor y\rfloor!)$
and using $\lfloor y/p\rfloor\ge y/(2p)$. Markov's inequality at
$\log Z$ retains a fixed positive fraction of the full product.
Finally $(1-4/p)^{-1}\ge (1-1/p)^{-4}$ for $p\ge5$ and the Euler
product through $z$ dominates $\sum_{j\le z}1/j$. Restoring the
omitted primes therefore gives the upper bound

$$
 \#\{k\}\ll \frac{Y}{L^4}
    \prod_{\substack{p\mid\Delta\\p\ge5}}\frac{p}{p-4}
    +X^{1/6}.
$$

### Averaging the exceptional factors

Primes $p>D$ in the last product cost $O(1)$ uniformly, since
$\log|\Delta|=O(L)$, $D\ge L$, and each contributes $O(1/D)$
to the logarithm. For $5\le p\le D$ expand the product by
$p/(p-4)=1+4/(p-4)$. Here $D<u$ for large $X$. For each squarefree
$d$ supported on those primes, at most $3^{\omega(d)}$ classes of
$h$ modulo $d$ satisfy $d\mid\Delta$. Summing over $0<h<D$ and
bounding the number per class by $D/d+1$ gives at most

$$
 D\prod_{5\le p\le D}\left(1+\frac{12}{p(p-4)}\right)
 +\prod_{5\le p\le D}\left(1+\frac{12}{p-4}\right)
 \ll D+(\log D)^{12}\ll D.
$$

For the second product the ratio to
$\prod_{5\le p\le D}(1-1/p)^{-12}$ is bounded by an absolutely
convergent product. To see the required elementary upper bound
$\prod_{p\le D}(1-1/p)^{-1}\ll\log D$, compare with the Euler
product at $1+1/\log D$. The logarithm of the ratio is bounded by
$\sum_{p\le D}\log p/((p-1)\log D)=O(1)$ by the factorial estimate.
The series at the shifted exponent is at most $1+\log D$.

For all possible $b$, $\sum_b 1/b=O(1)$. Indeed $b$ is a prime
or a product of two primes above $u$, since $v^3>\sqrt X$ for
$v=u+1$. The sum of reciprocals of the permitted primes is at most
$5\sum_{p\le X}\log p/(pL)\le10$. Sum the sieve bound over $h$
and $b$, including the two orientations. The main contribution is
$O(XD/L^4)$ and the rounding error is $O(D X^{2/3})$. This proves
the collision estimate. It is an upper bound on the cost of grouping
and requires no distribution assumption for prime pairs.

## 6. Finite comparison

Here $D=\lceil\log X\rceil$, with natural logarithms. All rows use
the full interval of starts. Divide the score by three, round up and
take the maximum with zero.

| $x$ | $D$ | Old score | New score | Lower bound | Eligible pairs counted directly |
|---:|---:|---:|---:|---:|---:|
| $10^4$ | 10 | 449 | 569 | 190 | 203 |
| $10^5$ | 12 | 2,066 | 3,077 | 1,026 | 1,222 |
| $10^6$ | 14 | 9,048 | 18,327 | 6,109 | 8,166 |
| $10^7$ | 17 | 48,402 | 123,315 | 41,105 | 58,976 |
| $10^8$ | 19 | 60,456 | 730,926 | 243,642 | 440,307 |
| $2\cdot10^8$ | 20 | 150,182 | 1,398,476 | 466,159 | 813,365 |
| $5\cdot10^8$ | 21 | 31,025 | 3,031,259 | 1,010,420 | 1,840,164 |
| $10^9$ | 21 | −200,123 | 5,570,458 | 1,856,820 | 3,424,499 |

At $10^9$ the short base is 14,925,789, the direct long count is
8,262,780 and the old cap is 15,125,912. Of the 5,834,577 units
of semiprime marks, only 511,368 remain exposed at width 21.
Consequently at least 5,323,209 units of the 5,770,581 reduction
in the cap are accounted for by semiprime marks in groups with
no witness. The following comparison keeps the full sample fixed.

| Width | Exposed semiprime weight | $U^-$ | $U^+$ | $H_*$ | Score |
|---:|---:|---:|---:|---:|---:|
| 21 | 511,368 | 7,069,252 | 9,466,760 | 9,355,331 | 5,570,458 |
| 95 | 2,962,407 | 2,376,758 | 15,288,852 | 11,959,100 | 2,966,689 |
| 760 | 5,807,310 | 466 | 22,549,322 | 15,076,754 | −150,965 |
| 6,080 | 5,834,415 | 8 | 23,113,358 | 15,125,675 | −199,886 |

The next estimate should account for localization. For instance, with
$W_C=\sum_{i\in C}W_i$ and $T_C=\sum_{i\in C}T_i$, the gain over
the old score from the mark filter alone is exactly

$$
 3\sum_C [W_C-4T_C]_+ .
$$

Even restricting this sum to groups with $T_C=0$ gives a valid
gain. At width 21 these empty groups already suffice at $10^9$.
An estimate from below for their total mark mass together with
control of the old score at unbounded cutoffs would be useful.
The collision bound controls the error of the comparison. It
does not by itself estimate either of those main terms.

## 7. Verification

* [CompanionCounts.lean](BitstringSieve/CompanionCounts.lean) contains
  `direct_identity`, `filtered_bound`, `filtered_interval`,
  `score_bounds` and `interval_gap`. Run `lake build` in the Lean
  directory for the project audit.
* [The C++ scan](checks/companion_counts.cpp) streams the two
  orientations separately. Row joins used to verify the inequalities
  do not enter either upper estimate. [The data](checks/companion_counts.csv)
  include the lower half and the full window at eight endpoints for
  four widths. The half-window calculation retains the original $X,u$
  and closes the last unfinished group at the sample boundary.
* [The independent Python check](checks/test_companion_counts.py) uses
  two passes through the short counts up to $10^6$. The second pass
  has no trial list for $m$. It also checks all 64 records against
  [the previous data](checks/ordered_trials.csv).

In the CSV, `base` is $C_{\rm loc}$, `semi` and `exposed` are the
original and exposed semiprime weights, `kept` is $M_*$, `filtered` is
$H_*$, and `lower` and `upper` bound $U$. The last three columns count
unordered collisions, groups with $G_C>0$, and groups with
$0<G_C<N_C$, respectively. Exposed weight is a diagnostic upper
bound. It is not the exact charge allocated to semiprimes.

To regenerate from `checks`, allow about 1 GB of memory at the
largest endpoint. A single endpoint may also be supplied as an
argument to the scanner.

```sh
g++ -std=c++17 -O3 companion_counts.cpp -o companion_counts
./companion_counts > companion_counts.csv
python3 -B test_companion_counts.py
```
