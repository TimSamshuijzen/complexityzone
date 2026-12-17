# Lower bounds for the grouped corrections at gap two

There are two results. The first gives a positive lower bound on
the twin-prime scale for one of the **original grouped positive
parts**. The second uses common trial primes to recover three
corrections exactly from separate short counts. It also bounds
the original grouped split contribution from below.

Write $X=x+2$, $L=\log X$, $u=\lfloor X^{1/5}\rfloor$, $v=u+1$ and

$$
 \mathcal N=\mathfrak S X/L^2,\qquad
 \mathfrak S=2\prod_{\ell>2}\left(1-\frac{1}{(\ell-1)^2}\right)
$$

with the product over primes. For $2\le n\le x$ require both members
$n,n+2$ squarefree with all prime factors above $u$. Orient each pair
as $(m,t)$ in both ways. Use the [empty-group notation](EMPTY_GROUPS.md).
In particular $N$ counts eligible prime pairs, $S_0$ is the old score,
$Z_*$ is the weight of all unnecessary marks, $E$ is the loss in the
five-type table, and

$$
 3N=S_0+Z_*+R_F+J_D+E. \tag{1}
$$

For width $W=\lceil L\rceil$ the following bound is unconditional,
using the analytic inputs in Section 3.

$$
 \boxed{\liminf_{X\to\infty}\frac{R_F^-}{\mathcal N}
     \ \ge\ \frac{320}{3011499}>\frac{1}{10000}.} \tag{2}
$$

Here $R_F^-$ is the lower sum from the previous calculation, before
any refinement of its groups. This proves an absolute supply of
recovery even without a lower estimate for the old score, the total
number of marks, or the number of twins. At $10^9$ the new short
counts give **3,246,338 eligible prime pairs**, up from 3,002,194.

## 1. Grouping and the recovery test

A trial is a prime divisor at most the square root of its member.
Write $P(m)$ for the trials on $m$. Let a group $C$ have labels

$$
 (\mathrm{orientation},b,\lfloor(t/b)/W\rfloor),\qquad b\in P(t).
$$

For nonnegative column weights $w_i\le h$ and bits $g_i$, write
$A_C,G_C,n_C$ for the two sums and group size. The following
inequality is [formalized](BitstringSieve/AdjacentRecovery.lean)
as `squeeze`.

$$
 \sum_i w_i g_i-h\sum_C G_C(n_C-G_C)
 \ \le\ \sum_C [A_C-h(n_C-G_C)]_+\ \le\ \sum_i w_i g_i . \tag{3}
$$

Indeed the upper estimate for the join in a group is
$\min(A_C,hG_C)$. When $G_C=0,n_C$ the bounds agree. Otherwise
$hG_C$ is at most the claimed error. The mixed pairs in (3) are
among the collisions of the [four-residue
sieve](COMPANION_COUNTS.md#5-counting-collisions-at-the-fixed-gap).
Their number is $O(XW/L^4)$ for $L\le W\le L^3$.

Use the [recovery definition](ORDERED_TRIALS.md#2-a-short-upper-bound-for-the-whole-long-term).
For trials $a$ on $m$ and $c<d$ on $t$ with $acd\le X$, put
$e=t/(cd)$ and $h(f)=\mathbf1_{fX<at}$. When $d<e<cd$ the cost is

$$
 r(a,c,d)=\big[2h(c)+2h(d)-3h(d)\mathbf1_{ad^2>X}\big]_+ .
$$

At $b=c$ let $w_i$ be the sum of these costs over $a,d$. The right
bit is $g_i=\mathbf1_{F}(t)$, where $F$ means four prime factors.
A member has at most four factors since $v^5>X$. Thus $w_i\le48$
by four trials $a$, at most three partners $d$ and at most four units
apiece. A composite $e$ here is equivalent to $t$ having four factors.
Hence the join is $R_F$ and the middle sum of (3) is $R_F^-$.
Composite keys have zero weight and can be omitted.

Count positions satisfying

$$
 t=cd\,e,\qquad t\text{ of type }F,\qquad
 c<a\le d<e<cd,\qquad cX<at .
$$

Let $H$ count these positions in both orientations. We have
$acd<ecd=t\le X$, $h(d)=0$ and $r(a,c,d)=2$. In particular

$$
 2H-48\sum_C G_C(n_C-G_C)\ \le\ R_F^-\ \le\ R_F . \tag{4}
$$

See `row_cap`, `hit`, `force_two` and `grouped_recovery`. A position
counts once for given $m,t,a,c,d$, however one factors $e$.
To prove (2) it suffices to find a supply of such positions, since
the collision loss in (4) is $o(\mathcal N)$.

## 2. A range that forces two units

Use primes $c,a,p,q,d$ with $t=cpqd$, $a\mid m=t-\epsilon$,
$\epsilon\in\{2,-2\}$. In this section capital letters denote the
logarithms of the respective primes to base $X$. Choose

$$
 \boxed{
 \tfrac15<C<A<P<\tfrac9{40},\qquad
 Q\in(\tfrac15,A)\ \cup\ (P,\tfrac12-P).
 } \tag{5}
$$

First work in finitely many disjoint closed boxes strictly inside
this open region. The boxes stay a positive distance from all
boundaries. Take $\eta X<t<(1-\eta)X$ for fixed small $\eta>0$.
Then $\log_X d=1-C-P-Q+o(1)$ is strictly between $1/2-C$ and
$2/5$, with fixed margins on these boxes. Thus $d$ is the largest
prime on $t$, and $e=pq$ satisfies $d<e<cd$. All four primes are
distinct and below $\sqrt t$. Also $a\in P(m)$ for large $X$ and
$a/c\to\infty$, so $cX<at$. The only remaining requirement is
squarefreeness and roughness of $m$.

For a fixed position, $p$ is the least prime divisor of $e$
exceeding $a$. The two alternatives for $Q$ enforce this choice.
In particular swapping $p,q$ cannot give a second copy of the
same two units. Several choices of $a$ or $c$ may count separately,
just as in the actual recovery sum.

The key is the strict region for the sieve exponent $\theta$,

$$
 \tfrac25<\theta<\tfrac58-P .
$$

The lower linear sieve at $X^{1/5}$ requires $\theta>2/5$.
The prime $a$ specifying a divisor of the neighbor will enter the
modulus as a separate factor. The slightly larger prime $p$ on $t$
supplies the short variable in the distribution theorem. Applying
a mean estimate only through $X^{1/2}$ to the entire modulus would
leave less than $X^{3/10}$ for the sieve after including $a$.

## 3. Sifting the neighbor with one prescribed trial

Here are details of the analytic input. They are outside Lean.
Fix one sign and a box as above, and take $\theta<5/8-\sup P$
with a strict margin. Subdivide the ranges for $c,p,q,d$ into
ordinary multiplicative intervals of fixed ratio $1+\rho$, with
$\rho$ small. Keep inner boxes for the product condition on $t$.
All sizes below can absorb fixed factors. Write $T$ for the number
of products $t$ in such a box and $\mathcal A$ for the allowed primes
$a$. The prime intervals on $t$ are disjoint, and each product
has a unique representation in the box. In particular $T$ counts
integers with weight one.

On positive integers $m$ put the nonnegative weight

$$
 w(m)=\mathbf1_{m+\epsilon\ {\rm in\ the\ product\ box}}
                \sum_{a\in\mathcal A}\mathbf1_{a\mid m}.
$$

With $z=v$ and sieve level $H_0=X^\theta$, use main mass and local
densities

$$
 Y=T\sum_{a\in\mathcal A}\frac1{a-1},\qquad
 \gamma(2)=0,\qquad \gamma(\ell)=\frac1{\ell-1}\quad(\ell>2).
$$

Here $\gamma$ is the full density, called $g(\ell)/\ell$ in
[Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30).
We use their statement of Iwaniec's linear sieve with well-factorable
remainder. The dimension-one product condition follows from Mertens'
theorem. The weight vanishes for even $m$, so the remainder on even
moduli is zero. For odd squarefree $r$ supported on primes below $z$
the remainder is

$$
 \mathcal R(r)=\sum_{r\mid m}w(m)-Y/\varphi(r)
       =\sum_{a\in\mathcal A}\Delta(ar),\qquad
 \Delta(k)=\#\{t:t\equiv\epsilon\bmod k\}-T/\varphi(k).
$$

The sum on the left runs over multiples $m$ of $r$. Indeed $(a,r)=1$
and every $t$ is coprime to $ar$, since all its primes exceed $u$
and occupy intervals disjoint from $\mathcal A$.

### Why the signed remainder is small

For **each** well-factorable coefficient $\lambda$ of level $H_0$
we claim, with arbitrary fixed $B_0>0$,

$$
 \sum_{r\mid\prod_{2<\ell<z}\ell} \lambda(r)\mathcal R(r)
     \ll_{B_0} X/L^{B_0}. \tag{6}
$$

The product runs over primes. By the
[definition of well-factorability](https://arxiv.org/pdf/1512.03213#page=15),
write $\lambda=\lambda_2*\lambda_3$ with 1-bounded factors of
respective levels $X^{1/4}$ and $X^{\theta-1/4}$. Require $r_2,r_3$
individually to be squarefree products of the allowed odd primes.
The remaining condition is $(r_2,r_3)=1$. This last condition
must be separated before applying a convolution estimate.

Open it as $\sum_{j\mid r_2,\ j\mid r_3}\mu(j)$. For $j>L^K$ use
$|\Delta(k)|\ll XL/k$ for $k=ar_2r_3\le X^{A+\theta}<X$.
This follows by counting integers in one progression, uniqueness
of the product in the box and $k/\varphi(k)\ll L$. Summing
$1/r_i$ over multiples of $j$ costs $O(L/j)$, and
$\sum_{a\in\mathcal A}1/a=O(1)$. Thus this tail costs
$O(XL^{3-K})$. Choose $K>B_0+4$.

For each remaining $j$ the divisibility conditions are separate.
Use [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20),
with the following choices on dyadic intervals.

| Variable | Coefficient | Size bound |
|---|---|---|
| $n=p$ | Prime indicator in its interval | $N_0\asymp X^P$ |
| $m'=cqd$ | Product indicator of the three other intervals | $M_0N_0\asymp X$ |
| $q_1=a$ | Prime indicator in $\mathcal A$ | $Q_1\ll X^A$ |
| $q_2=r_2$ | Restricted $\lambda_2$, with $j\mid r_2$ | $Q_2\le X^{1/4}$ |
| $q_3=r_3$ | Restricted $\lambda_3$, with $j\mid r_3$ | $Q_3\le X^{\theta-1/4}$ |

Use the upper endpoint for $A$ and the appropriate endpoint for $P$
in inequalities over a box. The fixed residue is $\epsilon$ and
all moduli are odd. The coefficients are 1-bounded. The prime
variable $p$ is above $X^{1/(\log\log X)^3}$ and satisfies the
Siegel–Walfisz condition of Definition 4.3 by the
[prime interval argument](HIT_SPLITS.md#2-why-the-short-factor-matters).
The main term in that proposition has no coprimality loss here,
even when $r_2,r_3$ share a prime.

The three required inequalities hold with some fixed $\xi>0$,

$$
 Q_1\le N_0X^{-\xi},\qquad
 N_0^2 Q_2 Q_3^2\le X^{1-15\xi},\qquad
 N_0^2 Q_2^5 Q_3^2\le X^{2-40\xi}.
$$

Indeed $A<P$, and the last two exponents on the left are bounded
by $2P+2\theta-1/4$ and $2P+2\theta+3/4$. Both have strict slack
precisely when $P+\theta<5/8$. See `distribution_window`.
The proposition saves an arbitrary power of $L$, enough for all
$j\le L^K$, the dyadic subdivisions and the $O_\rho(L^4)$ product
boxes. This proves (6).

### Main term and constant

The cited linear sieve with fixed precision parameter $\delta>0$
uses finitely many signed remainders of the form (6). For
$s=\log H_0/\log v=5\theta+o(1)>2$ it gives a lower main term

$$
 Y V(v)(f(s)-O(\delta)),\qquad
 V(v)\sim\frac{\mathfrak S e^{-\gamma_0}}{\log v},\qquad
 f(s)=\frac{2e^{\gamma_0}\log(s-1)}s \quad(2<s\le4).
$$

Here $\gamma_0$ is Euler's constant. The formula for $f$ follows
by integrating the equations of Lemma A.1. The factor at 2 in
$\mathfrak S$ comes from omitting 2 in $V$. After sieving, the
cost of removing nonsquarefree neighbors is $O(X/u)$ over the
whole range. A remaining square divisor has prime base above $u$,
and each neighbor has at most four choices for $a$. The four
positions on $t$ have bounded multiplicity as well.

For one sign this gives a coefficient $2\log(5\theta-1)/\theta$
on the unsieved mass expressed in units of $X/L$, with the
final count in units of $\mathcal N$. More explicitly, on the
chosen exponent boxes the mass of $Y$ divided by $X/L$ tends,
after removing the product mesh, to

$$
 (1-2\eta)\int \frac{dC\,dA\,dP\,dQ}{C A P Q(1-C-P-Q)}.
$$

Indeed for fixed $c,p,q$ the prime number theorem counts $d$
in the product interval with length $(1-2\eta)X/(cpq)$ and
logarithm $(1-C-P-Q+o(1))L$. Restricting to inner product boxes
changes the two endpoints by at most factors $(1+\rho)^4$, so
the lost normalized mass tends to zero with $\rho$. The remaining
prime sums have reciprocal measures $dr/r$, including
$\sum_a 1/(a-1)$ by an error $O(1/u)$. All exponents stay bounded
away from zero.

First let $X$ tend to infinity with the boxes, margins and sieve
precision fixed, then send $\delta,\rho,\eta$ to zero. Exhaust
(5) from inside by disjoint boxes and take $\theta$ up to
$5/8-\sup P$ in each box as the mesh tends to zero. The integrands
are bounded, with the sieve coefficient tending to zero at $P=9/40$.
Including both signs and the two units per position in (4) gives

$$
 \liminf\frac{R_F^-}{\mathcal N}\ge
 4\int_{(5)}\frac{2\log(5\theta-1)}{\theta}
       \frac{dC\,dA\,dP\,dQ}{C A P Q(1-C-P-Q)},
 \qquad \theta=\tfrac58-P . \tag{7}
$$

To check (2) put $h=1/40$, $y=A-1/5$, $z'=P-1/5$. Use

$$
 \frac{1}{CAP}\ge(40/9)^3,\quad
 \frac1{Q(1-C-P-Q)}\ge\frac{4}{(1-C-P)^2}\ge\frac{100}{9},
 \quad \frac2{\theta}\ge\frac{80}{17}.
$$

Also $\log(5\theta-1)=\log(1+5(h-z'))\ge (40/9)(h-z')$
by $\log(1+x)\ge x/(1+x)$. The available lengths for $C,Q$
are $y$ and $y+4h-2z'$, respectively. The remaining integral is

$$
 \int_0^h (h-z')\int_0^{z'} y(y+4h-2z')\,dy\,dz'
       =\frac{2h^5}{15}.
$$

The product of these bounds, including the factor four, is
$320/3011499$. The polynomial integral is checked by exact moments
in [Python](checks/test_adjacent_recovery.py), and the last strict
inequality is also verified by `numerical_constant` in Lean.

Each sign separately gives at least half the constant in (2).
The same argument works for any $L\le W=o(L^2)$.

**Even singleton groups suffice.** At most $2\mathcal C_W$ rows
belong to groups of size at least two. Such rows carry at most
$96\mathcal C_W$ units of recovery by the row cap. Thus (2) holds
unchanged when we sum only over singleton groups. In fact, if $G_1$
counts singleton groups with positive certified recovery, then

$$
 \liminf G_1/\mathcal N\ \ge\ \frac{320}{6\cdot3011499}.
$$

In the interior boxes of (5), fixing the row fixes $c$ and the
largest prime $d$. There are at most three possible $a$ per row,
since four such primes would exhaust the factorization of $m$
and give $m<X^{9/10}$, contrary to $m\ge\eta X-2$ for large $X$.
So the raw positions counted in (7) supply at least one group
per three positions after removing the nonsingleton rows.
The factor six also accounts for the two units per position.

## 4. Recovering the other corrections from trial counts

The next argument is finite. It works even where the asymptotic
lower bound on recovery is numerically uninformative.

### Two common divisors force equality

In a group with $t=bk$, keep a column for each trial $a$ of
$m=t-\epsilon$. The label is now

$$
 (\mathrm{orientation},b,\lfloor k/W\rfloor,a).
$$

If two rows share this label then $a\mid b(k-k')$. We have
$a\ne b$ because these odd primes divide members differing by two.
Hence $a\mid k-k'$. But $|k-k'|<W$, giving equality whenever
$W\le a$. After sieving 2 and 3, the smaller member of a twin
candidate is always $5\bmod6$. With fixed orientation and $b$
invertible modulo six, $k\equiv k'\bmod6$. Since $a>3$,
$6a\mid k-k'$. Thus **$W\le6v$ suffices for all keys**.
This covers $W=\lceil L\rceil$ for large $X$ and for every scan here.

The first pass uses trial $b$ and extra tests on $m$. The second
uses trial $a$ and extra tests on $t$. Their common input $ab$
is short. Equality of labels aligns the two sets of sums exactly,
by `cofactor_unique`, `spaced_unique` and `match_sums`. There is no
test requiring a pair on each side at once. The refined labels are
sparse and carry row-level information. This is a finite way of
evaluating the correction. It does not by itself give an asymptotic
distribution theorem for the refined sums.

### Reading a type from individual trials

For each trial $b$ on $t$ use three local counts.

* $l_b$ counts trials $q>b$ with $bq<\sqrt t$.
* $d_b$ counts all trials $q\ne b$ with $bq<\sqrt t$.
* $s_b$ counts trials $q>b$ with $q<t/(bq)<bq$.

The first two require only $abq\le X$ since $a\le\sqrt m$.
The third is needed only for $a^3\le X$. Indeed if $r=t/(bq)$
then $bq<r^2$, hence $(bq)^3<t^2$ and $abq\le X$.
All the sums can be made with the short pairs alone. When the
other key is too large for the third test, omit that test.

Here is the table of $(l_b,d_b,s_b)$ with the full third count,
in increasing order of the trials. The type names are those of
[the local binary weight](ORDERED_TRIALS.md#1-the-local-binary-weight).

| Type | Ordered signatures |
|---|---|
| Prime | empty |
| Semiprime | $(0,0,0)$ |
| Unbalanced triple $D_3$ | $(1,1,0),(0,1,0)$ |
| Balanced triple $B$ | $(0,0,1),(0,0,0),(0,0,0)$ |
| Four factors $F$, first case | $(3,3,0),(0,1,2),(0,1,1),(0,1,0)$ |
| Four factors $F$, second case | $(2,2,1),(1,2,1),(0,2,1),(0,0,0)$ |

To verify the last two rows order the four primes as $p_1<\cdots<p_4$.
Every pair exceeds every single prime by the fifth-root condition.
The smaller pairs include $12,13$ and exactly one of $14,23$,
where $ij$ denotes $p_i p_j$. The three larger pairs give the
three splits. For a triple, the only smaller pair in the unbalanced
case is $12$, and the only split in the balanced case starts at
$p_1$ with $q=p_2$. This gives the table.

Define three bits at a trial,

$$
 D_b=\mathbf1_{l_b=d_b=1},\qquad
 B_b=\mathbf1_{s_b>0,\ d_b=0},\qquad
 F_b=\mathbf1_{l_b=d_b\ge2}.
$$

Each identifies the smallest trial of exactly the indicated type.
The $B$ bit can only be nonzero at $b^3\le X$ and the $D,F$
bits only at $b^4\le X$. Use subscripts $m,t$ on their sums over
one member. Put $i_m=|P(m)|$, $l_m=\sum_{a\in P(m)} l_a$ and
$s_m=B_m+3F_m$. Then

$$
 \mathbf1_{m\ {\rm prime}}=1-i_m+l_m+2B_m .
$$

Indeed $l_m$ in type order is $0,0,1,0,3$. Substitution in the
[directed credit](EMPTY_GROUPS.md#4-recover-the-negative-cells-too)
gives the exact formula

$$
 E=\sum_{(m,t)}\left[
 2D_t(1-i_m+l_m+3B_m+3F_m)
 +6(B_m+3F_m)B_t+18F_mF_t\right]. \tag{8}
$$

The term $2D_t$ uses $t$ alone. Expand all other products over
trial pairs $a,b$ and use the matching labels. If a $B$ bit is
multiplied by another type bit, that other bit vanishes at keys
above the cube root. Therefore omitting the third count there
cannot change (8). No primality test on $m$ is used in this
calculation. The Lean theorem `degree_table` checks the formula
on all pairs of signatures, including both four-factor cases.

### The original grouped split contribution

Write $\beta_C$ for the number of rows where $b$ is the smallest
trial of a balanced triple and $s_C$ for the left split count from
the [previous estimate](EMPTY_GROUPS.md#4-recover-the-negative-cells-too).
On keys $b^3\le X$ the left count is $\sum_i s(m_i)$ and it
vanishes on the other keys. Put $E_B=6\sum_{(m,t)}s_m B_t$,
computed by the short trial counts of (8). Then (3) gives

$$
 \boxed{E_B-18\sum_C\beta_C(n_C-\beta_C)
 \ \le\ 6\sum_C[s_C-3(n_C-\beta_C)]_+\ \le\ E_B .} \tag{9}
$$

The middle expression is exactly the original grouped credit, with
no extra trial in its labels. The left can be improved by applying
the subtraction group by group and clipping at zero. At logarithmic
width this bounds the original credit within $O(X/L^3)$ of a sum
of matched trial counts. See `split_lower`. This is a relative
estimate. A positive numerical lower bound for $E_B/\mathcal N$
at growing cutoffs remains open.

**Example.** At $x=10^6$ take $t=m+2$, $W=14$, $b=17$ and block 303.
There are two eligible rows.

| $m$ | $t$ | $t/b$ | Left splits | Right bit |
|---|---|---:|---:|---:|
| $72197=23\cdot43\cdot73$ | $72199=17\cdot31\cdot137$ | 4247 | 1 | 1 |
| $72299=197\cdot367$ | $72301=17\cdot4253$ | 4253 | 0 | 0 |

The original group contributes $6[1-3(2-1)]_+=0$. In the first row
the trial pair $(23,17)$ identifies the two splits. The individual
products tested are $17\cdot23\cdot43$ and $23\cdot17\cdot31$.
Both fit. The second row cannot use the same trial 23 because its
cofactor differs by six. This recovers all six units
in this direction.

### A lower bound with one exceptional family

One can also relate (7) to the **original** three grouped credits
$E^-=E_D^-+E_B^-+E_F^-$. Let $S_{F,S}$ count starts with one
four-factor member and one semiprime whose smaller prime is in
$(X^{1/5},X^{9/40})$. Then

$$
 \boxed{\liminf\frac{E^-+3S_{F,S}}{\mathcal N}
       \ge\frac{240}{3011499}.} \tag{9a}
$$

To see this, count only the positions from the interior boxes of
(5), before exhausting the region. Call this count $H_{\rm box}$.
In each such position $d$ is the largest prime of $t$. For each
$a$ there are at most two choices of $c$, since among the other
three primes at least one, $p$, must exceed $a$. The number of
choices of $a$ is at most the trial count on $m$.

| Pair of types | Maximum positions across both orientations | Contribution to $E$ |
|---|---:|---:|
| $F,S$ | 2 | 0 |
| $F,D_3$ | 4 | 6 |
| $F,B$ | 6 | 18 |
| $F,F$ | 16 | 36 |

There are no other cases because $a\mid m$ is a trial. In the first
row only $S_{F,S}$ can contribute. Therefore
$\tfrac32 H_{\rm box}\le E+3S_{F,S}$. From (3) with the three capacities
and coefficients of [the original credit](EMPTY_GROUPS.md#4-recover-the-negative-cells-too)
we have $E-E^-\le42\mathcal C_W$. Divide by $\mathcal N$ and take
the same limits as for (7), in which the contribution was $2H_{\rm box}$.
This proves (9a). It isolates how the argument could fail to give
a positive lower bound for $E^-$ alone. If $E^-=o(\mathcal N)$
along a sequence, that sequence must contain at least
$(80/3011499-o(1))\mathcal N$ starts in the specified semiprime family.

### The residual costs and unnecessary marks

For each recovery contribution at $b=c$ we know $s_b>0$ in the
full signature, whether or not we requested the whole third column.
The contribution itself is only computed when $abd\le X$. On those
positions the table shows that $d_b>0$ holds exactly on $F$.
So the sum of recovery contributions with $d_b>0$ gives precisely
$R_F$. For $J_D$ use the smaller pairs $b<q$ with $bq<\sqrt t$.
Among such pairs, $D_b=1$ characterizes the unbalanced triples.
Sum $2\mathbf1_{bqX<at}D_b$ for the trial $a$ on the opposite
member. This gives precisely $J_D$. These evaluations use only the
short pair products and the common labels.

Finally, on a prime key $b$ let $w_C$ count marks
$bX<at,\ ab^2>X$. Let $T_C$ count rows where $b$ is one of
the two largest primes of a balanced triple. A row has at most two
marks. Let $v_C$ count marks with $d_b>0$. Such a mark cannot have
a companion since balanced triples have no smaller pair. Consequently

$$
 Z_{\rm new}=3\sum_C \max\{v_C,\ w_C-2T_C\}\le Z_* .
$$

The maximum avoids double counting and never weakens the old
capacity bound. See `protected_marks`. At the widths covered by
the matching argument, the following score uses only short tests,

$$
 \boxed{Y_{\rm new}=S_0+Z_{\rm new}+R_F+J_D+E,\qquad
       3N-Y_{\rm new}=Z_*-Z_{\rm new}\ge0.} \tag{10}
$$

Thus every remaining lost unit comes from the mark comparison.
By [the mixed-pair bound](EMPTY_GROUPS.md#1-what-is-lost-in-grouping)
it costs at most $6\sum_C T_C(n_C-T_C)$, which is $O(X/L^3)$
at logarithmic width.

## 5. Full-window comparison

These are integer counts for $W=\lceil L\rceil$. Both $E_B$ columns
include the multiplier six. The last column is $\lceil Y_{\rm new}/3\rceil$.

| $x$ | $R_F^-$ | $R_F$ | Grouped $E_B^-$ | $E_B$ | $Y_{\rm new}$ | Lower bound on $N$ |
|---:|---:|---:|---:|---:|---:|---:|
| $10^4$ | 0 | 0 | 12 | 12 | 597 | 199 |
| $10^5$ | 6 | 15 | 216 | 288 | 3,564 | 1,188 |
| $10^6$ | 357 | 425 | 2,916 | 3,450 | 23,622 | 7,874 |
| $10^7$ | 2,771 | 3,840 | 25,572 | 32,220 | 168,618 | 56,206 |
| $10^8$ | 46,935 | 62,365 | 274,296 | 339,114 | 1,249,026 | 416,342 |
| $2\cdot10^8$ | 72,543 | 99,600 | 476,214 | 603,720 | 2,291,478 | 763,826 |
| $5\cdot10^8$ | 201,632 | 263,610 | 1,200,462 | 1,461,324 | 5,220,048 | 1,740,016 |
| $10^9$ | 393,056 | 503,031 | 2,323,464 | 2,789,316 | 9,739,014 | 3,246,338 |

At $10^9$, the new score is
$-200123+5777928+503031+47690+3610488=9739014$.
The direct check gives $N=3424499$. The entire remaining difference
of 534,483 in (10) is the gap between 6,312,411 unnecessary mark
units and the certified 5,777,928. Most of the gain over the previous
score of 9,006,580 comes from (8).

## 6. Verification and limits

[AdjacentRecovery.lean](BitstringSieve/AdjacentRecovery.lean)
proves the finite witness, grouping and matching lemmas, the
credit table for the six signatures, the exponent inequalities and
the rational comparison. The reduction of prime factorizations to
the six signatures, the analytic sieve proof, the integral and the
assembly of the particular short counts in (8)–(10) are on paper.
The theorem `corrected_score` in Lean uses the original empty-group
gain and the exact residual and credit totals.

The [C++ scan](checks/adjacent_recovery.cpp) evaluates each matched
key in one visit because each has at most one start. The
[Python check](checks/test_adjacent_recovery.py) makes the two
passes independently and matches in reverse order through $10^6$.
It checks all 16 [records](checks/adjacent_recovery.csv) against the
previous data. The [shared sieve](checks/eligible_pairs.hpp) supplies
the base sample. Columns `Rlo,Rmix,witnesses,R` give the grouped
recovery, its mixed pair count, $H$ and $R_F$. Columns `Blo,Bmix,B`
give the grouped split credit, its mixed pair count and $E_B$.
Columns `D,F,J` give the other two directed credits and $J_D$.
Columns `gain,enhanced` compare the old capacity bound on
unnecessary marks with $Z_{\rm new}$. The count `N` is diagnostic.

Run `lake build` in the Lean directory. From `checks` run

```sh
g++ -std=c++17 -O3 -Wall -Wextra adjacent_recovery.cpp -o adjacent_recovery
./adjacent_recovery > adjacent_recovery.csv
python3 -B test_adjacent_recovery.py
```

Equation (2) gives an unconditional positive contribution of the
right order to the original score. It does not show that the
combined score is positive. In particular for the witnesses of (5)
the neighboring member can still be a semiprime $m=a r$ with $r$
prime. Such a member contributes no $E_B$ credit. A further lower
bound on the subfamily with $m$ a balanced triple would give
positive $E_B$ credit in the **reverse** orientation, since the
four-factor member then supplies three splits. That requires
additional control of the factorization of $m/a$ beyond roughness.

The [two-prescribed-prime argument](COFACTOR_SIEVE.md) forces a
second trial on the neighbor. It gives a positive contribution at a
lower cutoff and an explicit first-prime error for the full five-type
credit at the fifth root. The balanced-triple subfamily above
remains open.
