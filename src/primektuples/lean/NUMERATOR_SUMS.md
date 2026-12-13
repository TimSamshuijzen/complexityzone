# Summing the numerators at a fixed denominator

The [one-member scores](CUBIC_ROTATIONS.md#61-where-the-numerator-sums-cancel)
give a useful way to distinguish a large local contribution
from a collective bias. I obtain three results for the gap-two
auxiliary sum.

* At **each** denominator the total absolute mass is
  $O(K^{-7/12+o(1)})$. The previous bound for one denominator
  was $O(K^{-5/21+o(1)})$. The new exponent allows removal
  of any $K^{23/40}$ denominators, including those with
  the largest signed sums, within the previous error.
* Let $D_2,D_4$ be the ordered signed products of two and
  four fractions with disjoint sets of integer coordinates,
  as defined below. The remaining cancellation is equivalent to
  $D_4\ge 3D_2^2-o(1)$. The correlation of **two** different
  numerators at the same denominator cancels from this test
  algebraically. All connected overlaps of three or four
  fractions have power-saving bounds. The disjoint comparison
  itself is open.
* For inversion-symmetric weights a second route would be
  to find small signed sums on a fraction of the subsets of
  integers used on both axes. [Section 5](#5-keeping-a-random-set-of-integers-on-both-axes)
  quantifies how small a fraction would suffice.

The interval argument is uniform in the grid direction. It
counts a product on one side of the ratio and uses a short
Fourier sum to turn the other side into a product as well.
Section 6 evaluates the signed terms on the actual archived
sample. The estimates below are analytic arguments for review.
The [Lean companion](BitstringSieve/MixedNumeratorSums.lean)
verifies finite steps. The Hardy–Littlewood conjecture remains open.

## 1. Fractions and signed weights

Use the [same arithmetic law and normalization](CUBIC_ROTATIONS.md#1-the-three-masses).
Thus $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$\Gamma=\mathbb F_p^\times/\{\pm1\}$, $\zeta$ is a nonidentity
cube root of unity, $J=\lfloor\sqrt p/2\rfloor$, and
$I=[K,2K)\cap\mathbb Z$. The grid labels $Y_z=y-\tau x$
for $z=(x,y)\in I^2$ are distinct and nonzero on every
admissible sample. Inadmissible samples give zero weights.
At anchor $i=(b,z)$ the first input is
$\xi_i=\gamma\tau s(b)Y_z$, where $s$ is a fixed nonzero
rational linear form on the primitive vector box of height
$O(K^2)$. The two shapes use the same sample.

Write $C_0,C_6,C_{30}$ for the averaged masses at
$[\xi_{i'}/\xi_i]=g$. These use all clean pairs, six distinct
rows and six distinct columns, and additionally 30 distinct
inputs, respectively. The same bounded anchor weight
$|W|\le1$ is used in each list. Use $C=C_{30}$ unless
specified. Set
$$
     a(g)=\frac{C(\zeta g)+C(\zeta^2 g)-2C(g)}3 .
$$
Each band member has a unique positive reduced representation
$g=[u/v]$, $1\le u,v\le J$, $\max(u,v)>K$, since $2J^2<p$.
Keep a member if its cubic orbit has one or two band members.
Write $a_{uv}=a([u/v])$ there, zero elsewhere, and put
$$
 S_v=\sum_u a_{uv},\qquad A_v=\sum_u |a_{uv}|,\qquad
 S=\sum_v S_v,\qquad M=\sum_v A_v .
$$
Two-member orbits contribute **both** differences. Empty
and full orbits contribute zero in total. For $W=1$ the
[separation estimate](CUBIC_ROTATIONS.md#5-which-orbits-still-matter)
gives $\Delta(F)=S+O(K^{-1/130+o(1)})$.
We may also impose the earlier orbit deletions. The bounds
and identities about $S$ below hold separately for each
occupancy or any sublist of the fractions. The comparison
with $\Delta(F)$ uses their combined sum with only
controlled deletions.

## 2. A product count in both directions

For every unit $c$ and fixed $U\asymp K^2$, I get
$$
 \boxed{\sum_{u=1}^{U} |C([cu])|
           +\sum_{u=1}^{U}|C([c/u])|\ll K^{-7/12+o(1)}.}       \tag{1}
$$
This covers all three lists and all the allowed $W$.
Changing $c$ by any cubic rotation is harmless. Smaller
initial intervals are covered by enlargement.

### 2.1. Two counts on one grid

Clear a fixed denominator of $s$. Its integer value $\ell$
satisfies $0<|\ell|\le L$ for $L\asymp K^2$, with $O(K^2)$
vectors per value by fixing one coordinate. The common
denominator cancels. For any $w\ne0$ count triples
$(\ell,z,u)$ in these ranges satisfying either congruence
$$
    \ell uY_z=w,\qquad\text{or}\qquad \ell Y_z=wu.               \tag{2}
$$
Each count is $O(K^{2+o(1)})$. For the first, fix $z$.
The nonzero integer product $\ell u$ is $O(p)$ and in
one residue class, so there are $O(1)$ lifts. Each lift
has $K^{o(1)}$ signed divisor pairs. Sum over $K^2$ cells.

For the second, put $c=w^{-1}$ and $e_p(x)=\exp(2\pi i x/p)$.
We need the mass of $c\ell Y_z$ in $[1,U]$. Set
$$
 T=1+\lfloor p/(6U)\rfloor,\qquad
 P(x)=\left|\sum_{j=0}^{T-1}e_p(jx)\right|^2
     =\sum_{|t|<T}(T-|t|)e_p(tx).
$$
For $1\le x\le U$ every summand before squaring has real
part at least $1/2$. Thus $P(x)\ge T^2/4$ on the interval
and $P(x)\ge0$ everywhere.

There is a second nonnegative majorant on the grid.
Take $m=K+\lfloor K/2\rfloor$ and $s_0=m(1-\tau)$.
For every $z$ there are at least $K^2/4$ pairs $z_1,z_2$
in the grid with $z_1-z_2=z-(m,m)$, by the two integer
overlap lengths. They satisfy
$Y_{z_1}-Y_{z_2}+s_0=Y_z$. Different $z$ use disjoint
sets of these ordered pairs. Hence the second count $N$
in (2) satisfies
$$
 \begin{aligned}
 \frac{K^2T^2}{16}N
 &\le \sum_{\ell,z_1,z_2} P(c\ell(Y_{z_1}-Y_{z_2}+s_0))\\
 &=\sum_{\ell,|t|<T}(T-|t|)e_p(c\ell t s_0)
                    |\widehat Y(c\ell t)|^2,\qquad
 \widehat Y(k)=\sum_z e_p(kY_z).
 \end{aligned}                                                    \tag{3}
$$
Here $u$ is unique for any contributing $(\ell,z)$.
The zero frequency costs $O(TLK^4)$. Every nonzero
frequency $k=c\ell t$ occurs $K^{o(1)}$ times, again
by the divisor bound since $LT=O(p)$. Taking absolute
values and using grid injectivity gives
$$
    \sum_{k\bmod p}|\widehat Y(k)|^2=pK^2,\qquad
    N\ll\frac{T(LK^4+K^{o(1)}pK^2)}{K^2T^2}
       \ll K^{2+o(1)}.
$$
This proves (2). The projection direction may be chosen
arbitrarily subject to admissibility.

### 2.2. Applying the anchor estimates

Use the [colored lists and their second moments](CUBIC_ROTATIONS.md#21-anchor-estimates-with-fixed-colors)
for $C_6$, or separate colors on the two shapes for $C_0$.
With lists $b_i,b'_{i'}$ the required majorant is a constant
times
$$
     K^{-8}\mathbb E\sum_{i,i'} |b_i b'_{i'}|\,E_{ii'},\qquad
     \mathbb E\sum_i |b_i|^2,\ \mathbb E\sum_{i'}|b'_{i'}|^2
                   \ll K^{41/12}.
$$
Here $E_{ii'}$ counts admissible $u$ for the given ratio
list. For $[\xi_{i'}/\xi_i]=[cu]$, fixing $i'$ gives the
first congruence of (2) in the unknown $i$. Fixing $i$
gives the second in the unknown $i'$. Each sign gives
one nonzero right-hand parameter. The reciprocal interval
exchanges these roles. Restoring vector multiplicity
bounds both degrees by $K^{4+o(1)}$.

Cauchy over edges and then samples gives
$K^{-8+4+41/12+o(1)}$, as claimed. For $C_{30}$ add the
[total cross-input error](CUBIC_ROTATIONS.md#2-a-bound-for-selected-ratios)
$\|C_{30}-C_6\|_1\ll K^{-1+o(1)}$. Each interval is
injective modulo sign since $2U<p$ for large $K$.

### 2.3. Consequences for numerator sums

The unrestricted first moment from the same colored lists
and (1) give
$$
 \boxed{M\ll K^{4/5},\qquad
       \max_v A_v+\max_u\sum_v |a_{uv}|\ll K^{-7/12+o(1)}.}    \tag{4}
$$
For any $R$ selected denominators even the mass of **all
three rotations** of all represented members costs
$O(RK^{-7/12+o(1)})$. One may therefore discard every
orbit meeting any $K^{7/12-\epsilon}$ denominators or
numerators at cost $o(1)$. At $R=\lfloor K^{23/40}\rfloor$
the cost is $O(K^{-1/120+o(1)})$, smaller than the errors
in both versions of [the earlier reduction](CUBIC_ROTATIONS.md#5-which-orbits-still-matter).
This replaces its $K^{0.26}$ cutoff. Selection can use the
averaged values of $S_v$.

In particular $\sum_v A_v^3\le M(\max_v A_v)^2
\ll K^{-11/30+o(1)}$. For the square the corresponding
exponent is still $13/60$. Its precise signed split is
$$
 B=\sum_v S_v^2
   = \underbrace{\sum_{u,v}a_{uv}^2}_{L_2}
    +\underbrace{\sum_v\sum_{u\ne u'}a_{uv}a_{u'v}}_{P_2}.     \tag{5}
$$
The [squared deviations](CUBIC_ROTATIONS.md#4-squared-differences-within-the-triples)
give $L_2\ll K^{-472/315+o(1)}$, improved to
$K^{-19/12+o(1)}$ for $W=1$. An improved upper bound for $P_2$
is the difficulty. In particular $P_2\ge-L_2$,
but (4) alone does not force $P_2=o(1)$.

## 3. Removing the unknown pair term

First use only distinct denominators. For $r=2,4$ let
$$
     D_r=\sum_{v_1,\ldots,v_r\ \mathrm{distinct}}
                       S_{v_1}\cdots S_{v_r}.
$$
The tuples are ordered. Expanding by coincidences, or
using Newton's identities, gives
$$
 \begin{aligned}
 D_2&=S^2-B,\\
 D_4&=S^4-6BS^2+3B^2+8S\sum_v S_v^3-6\sum_v S_v^4,\\
 3D_2^2-D_4&=2S^4-8S\sum_v S_v^3+6\sum_v S_v^4.                \tag{6}
 \end{aligned}
$$
This eliminates **all** of (5), even if its second term
is large. By (4) the last two sums of powers are bounded
in magnitude by $K^{-11/30+o(1)}$ and $K^{-19/20+o(1)}$.
In particular
$$
 \boxed{S=o(1)\quad\Longleftrightarrow\quad
      3D_2^2-D_4=o(1)\quad\Longleftrightarrow\quad
      D_4\ge 3D_2^2-o(1).}                                     \tag{7}
$$
For the last implication divide (6) by $1+S^4$.
The error tends to zero uniformly since $|S|/(1+S^4)\le1$.
This forces $S^4/(1+S^4)\to0$. This division matters
because we have no prior $O(1)$ bound for $S$.

The distinct-denominator sums still allow a fraction
and its reciprocal, whose scores are equal for symmetric
anchor weights. We next remove that dependence and permit
a larger exclusion around each integer.

## 4. Disjoint integer coordinates across cubic orbits

Index the retained fractions by $i$ and use $w_i=a_{uv}$.
Give each index the set $E_i$ of all numerators and
denominators of **all band members in its orbit**, including
the other member in a two-member orbit. There are at most
four integers in each $E_i$. Call two indices conflicting
when $E_i\cap E_j\ne\varnothing$. This includes $i=j$.
Thus compatible tuples have different cubic orbits and
no integer is used by two of them in either role.

More generally, on the integers in $[1,J]$ choose a symmetric
reflexive relation with at most $R$ neighbors per integer.
Conflict means that some $x\in E_i$ is related to some
$y\in E_j$. Equality corresponds to $R=1$. The relation
$|x-y|\le\lfloor K^{1/6}\rfloor$ is another example.
Write $c_{ij}$ for the conflict indicator and put
$$
 \begin{aligned}
 D_r &=\sum_{i_1,\ldots,i_r} w_{i_1}\cdots w_{i_r}
           \prod_{a<b}(1-c_{i_ai_b}),\\
 B_c &= \sum_{i,j}w_i w_j c_{ij},\qquad
 d=\max_i\sum_j |w_j|c_{ij}\ll R K^{-7/12+o(1)} .               \tag{8}
 \end{aligned}
$$
Indeed, for each of $O(R)$ integers in the neighborhood
of $E_i$, use (1) with that numerator or denominator and
all three rotations. This pays for the **whole** orbit
touching the integer, including any score assigned to
a different fraction. The definition of $D_r$ in (8)
now replaces that of Section 3.

For $r=3,4$ define the connected sums
$$
 Q_r=\sum_{i_1,\ldots,i_r} w_{i_1}\cdots w_{i_r}
          \sum_{\substack{H\ {\rm connected}\\
                         {\rm on}\ \{1,\ldots,r\}}}
              (-1)^{|E(H)|}\prod_{ab\in E(H)} c_{i_ai_b}.
$$
Here $H$ is a simple graph on the **positions**. Indices
may repeat. For any one connected graph drop all but the
edges of a spanning tree after taking absolute values.
Sum a leaf at cost at most $d$ given its parent. Iterating
leaves one root of mass $M$. Therefore
$$
 |Q_3|\le4Md^2,\qquad |Q_4|\le38Md^3 .                           \tag{9}
$$
The counts are three paths and one triangle on three
vertices, and $16+15+6+1$ connected graphs on four
vertices grouped by increasing edge count.

Expand the product in (8) and group the chosen graph by
connected components. A singleton gives $S$, an edge gives
$-B_c$ and a larger component gives $Q_r$ of its size.
Disjoint components factor since the summation indices
in the expansion have no further restrictions. This gives
$$
 \begin{aligned}
    D_2 &= S^2-B_c,\\
    D_4 &= S^4-6B_c S^2+3B_c^2+4S Q_3+Q_4,\\
    \boxed{3D_2^2-D_4} &= \boxed{2S^4-4S Q_3-Q_4}.             \tag{10}
 \end{aligned}
$$
For equal denominators only, $Q_3=2\sum_v S_v^3$,
$Q_4=-6\sum_v S_v^4$, recovering (6). In the one-member
case with $w_{uv}=w_{vu}$, the equality relation on
**both** coordinates gives $B_c=4B-2L_2$. Indeed four
choices of the common endpoint give $4B$. Equal and
reversed ordered fractions are each counted twice, and
$u=v$ never occurs in the band.

For the general relation (9) gives
$$
     |Q_3|\ll R^2 K^{-11/30+o(1)},\qquad
     |Q_4|\ll R^3 K^{-19/20+o(1)}.
$$
Thus (7) holds also for (8) whenever
$R\le K^{11/60-\epsilon}$. For example we can require every
integer of one orbit to be farther than $K^{1/6}$ from
every integer of any other orbit. The two errors in (9)
are then $O(K^{-1/30+o(1)})$ and $O(K^{-9/20+o(1)})$.

For the combined list with $W=1$, this proves the following
criterion for the original auxiliary sum.
$$
   \boxed{\Delta(F)=o(1)\quad\Longleftrightarrow\quad
              D_4\ge 3D_2^2-o(1).}                              \tag{11}
$$
It requires no separate estimate on $B_c$. Each $D_r$
uses **products of averaged weights**, equivalently
independent arithmetic samples for the $r$ factors.
Within each factor the two shapes retain their common
sample. The two pairs in $D_2^2$ are unrestricted relative
to one another. Only $D_4$ imposes compatibility across
all four positions. Proving that comparison is the remaining
arithmetic problem.

## 5. Keeping a random set of integers on both axes

There is another test for the numerator correlation. It
also explains why deleting the same integers from the two
axes can give a different result. Assume $a_{uv}=a_{vu}$,
as for $W=1$ with an inversion-invariant selection. The
diagonal is zero. Retain each integer independently with
probability $1/2$, using the **same** set $H$ on both axes.
This is auxiliary randomness after the arithmetic average.
Put $X=\sum_{u,v\in H}a_{uv}$ and let $\epsilon_v$ be $+1$
on $H$ and $-1$ otherwise. Then
$$
 X-\frac S4
  = \underbrace{\frac12\sum_v \epsilon_v S_v}_{Y}
    +\underbrace{\frac14\sum_{u,v}a_{uv}\epsilon_u\epsilon_v}_{Z},
 \qquad
 \operatorname{Var}X=\frac B4+\frac{L_2}{8}
                    =\frac{P_2}4+\frac{3L_2}{8}.               \tag{12}
$$
In the product of two quadratic terms only the same
and reversed ordered pairs survive. The linear and
quadratic parts are orthogonal. Thus the unequal-numerator
term controls the variance up to a power-saving error.

### 5.1. A criterion using a small fraction of subsets

The following implication holds for each fixed
$0\le\delta<7/12$ as $K$ grows.
$$
 \boxed{\mathbb P_H(|X|\le K^{-7/12})\gg K^{-\delta}
      \quad\Longrightarrow\quad
      |S|+\sqrt B\ll K^{-7/12+\delta+o(1)}.}                    \tag{13}
$$
In particular a proportion $\gg K^{-1/2}$ would suffice
for a saving of $K^{-1/12+o(1)}$ on the retained signed
sum. For the original $\Delta(F)$ one would still have
to include the separation error. No such lower bound on
the probability is assumed in the earlier results or
established here.

Here is a proof. Write $h=\max(K^{-7/12},\max_v |S_v|)$,
so $h\le K^{-7/12+o(1)}$ by (4). The quadratic remainder
satisfies $\mathbb E Z^4\ll L_2^2$. Indeed four undirected
edges without loops survive the sign average only when
every vertex has even degree. There are either two paired
edges, including a quadruple edge, or a four-cycle. The
former cost $O(L_2^2)$. The latter cost at most a constant
times $\sum_{u,v}(\sum_j |a_{uj}a_{jv}|)^2\le L_2^2$ by
Cauchy and symmetry. Consequently
$$
   \mathbb P(|Z|>h)\ll K^{-944/315+7/3+o(1)}
                       =K^{-209/315+o(1)}=o(K^{-7/12}).
$$
This uses even the weaker bound for $L_2$ in Section 2.3.

When $B>0$, any interval of radius $2h$ has probability
$O(h/\sqrt B)$ for $Y$. To see this take $T=1/(2h)$.
The characteristic function satisfies
$$
 \left|\mathbb E e^{itY}\right|
    =\prod_v |\cos(tS_v/2)|\le e^{-t^2B/8}
                      \qquad (|t|\le T)
$$
by $\cos x\le e^{-x^2/2}$ for $|x|\le1/4$. The nonnegative
kernel
$$
  T^{-1}\int_{-T}^T (1-|t|/T)e^{itx}\,dt
             =\left(\frac{\sin(Tx/2)}{Tx/2}\right)^2
$$
is bounded below by a positive constant for $|x|\le2h$.
Apply it to $Y$ minus the interval center and integrate
the Gaussian bound to get the claim.

The hypothesis of (13) therefore forces
$\sqrt B\ll hK^\delta$, since
$\mathbb P(|S/4+Y|\le2h)\gg K^{-\delta}$. Finally
$\mathbb E e^{tY}\le e^{t^2B/8}$ by $\cosh x\le e^{x^2/2}$.
Exponential Markov on both tails gives
$\mathbb P(|Y|>\sqrt{B\log K})\le2K^{-2}$. The event
$|S/4+Y|\le2h$ must meet the complement of these tails.
This proves (13). If $B=0$ all $S_v$ vanish.

The same proof with $h$ enlarged to include any
$\eta_K\to0$ shows that a **fixed positive fraction** of
subsets with $|X|\le\eta_K$ forces $B=o(1)$ and $S=o(1)$.
For the last step use a fixed sufficiently large multiple
of $\sqrt B$ in the tail bound. Conversely if $S=o(1)$
and $P_2=o(1)$, (12) gives $\mathbb E X^2=o(1)$, so an
appropriate $\eta_K\to0$ works for almost all subsets.
This criterion tests both the signed sum and the pair
correlation. Equation (11) only tests the signed sum.

## 6. What the fixed denominators show

I used the [archived 30-input masses](checks/cubic_rotations.csv)
for $K=6$, $p=1297$, $J=18$, 11 active vectors, the
nonparallel weight and the original full scale and direction
average. The [sampling details](CUBIC_ROTATIONS.md#6-direct-arithmetic-check)
and [denominator totals](checks/rotation_denominators.csv)
are unchanged. There are no height or largest-score deletions
beyond the band here. For all tables I multiplied each difference
by $256\cdot10^9$ before taking products. Thus the second,
third and fourth powers use the corresponding powers of
that multiplier.

### 6.1. Unequal numerators at the same denominator

| Band members | Fractions | $S$ | $L_2$ | $P_2$ | $B$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 102 | 4.242239 | 6.353574 | 0.773610 | 7.127184 |
| 2 | 60 | −0.306629 | 2.957891 | 0.775081 | 3.732972 |
| Both | 162 | 3.935610 | 9.311466 | 3.501163 | 12.812629 |

Despite [substantial cancellation in absolute mass](CUBIC_ROTATIONS.md#61-where-the-numerator-sums-cancel),
the unequal-numerator contribution is positive on both
lists. The combined $P_2$ also contains the two orders
of the cross term between occupancies.

For one-member orbits the three largest $|S_v|$ account
for most of the imbalance.

| Denominator | Fractions | $S_v$ | $S_v^2-\sum_u a_{uv}^2$ |
| --- | ---: | ---: | ---: |
| 1 | 6 | 1.179363 | 1.11134 |
| 13 | 9 | 1.702749 | 2.01505 |
| 18 | 3 | 1.169974 | 0.78732 |
| Other 15 together | 84 | 0.190153 | −3.14010 |

Every term at 1 and 18 is positive. Two of the nine
at 13 are negative. The large term at $18/13$ is repeated
at $13/18$ by inversion. The three groups carry 95.5%
of the signed total at this size. They were selected
after inspecting this one sample. The last line omits
only the indicated **denominators**, with no deletion
at the corresponding numerators.

Deleting the same three integers on **both** axes leaves
70 fractions and gives $S=-2.332808$, $P_2=-1.946879$.
For the deleted set $D$ the new sum is
$S-2\sum_{v\in D} S_v+\sum_{u,v\in D} a_{uv}$. The final
term restores the double deletion of the two orientations
of $1/18$ and $13/18$. Among [all 816 choices](checks/numerator_sums_trim.csv)
of three integers, none makes $S$ negative by denominator
deletion alone, while 51 do so on both axes. The chosen
triple gives the lowest $S$ under each rule. This is a
selection effect in a single sample and gives no trend in $K$.

Averaging over all $2^{18}$ subsets instead, the two
variance contributions in (12) are $1.781796$ and $0.794197$.
The quadratic term is still substantial at this size.

### 6.2. The comparison with disjoint products

| List | Conflict | $D_2$ | $D_4$ | $3D_2^2-D_4$ | $2S^4$ |
| --- | --- | ---: | ---: | ---: | ---: |
| One member | Same denominator | 10.869407 | −82.784305 | 437.216325 | 647.754601 |
| One member | Any common integer | 2.195003 | 271.673837 | −257.219729 | 647.754601 |
| Both | Same denominator | 2.676400 | −169.963076 | 191.452431 | 479.820058 |
| Both | Any common integer | 2.146929 | 157.784643 | −143.956734 | 479.820058 |

The [full table](checks/numerator_sums.csv) also gives
$Q_3,Q_4$ as `T,Q`. With only 18 integers the connected
terms in (10) can even reverse the sign. Applying the
asymptotic criterion to this single grid without those
corrections would be misleading.

### 6.3. Reproduction and scope

From the Lean directory run

```text
python -B checks/numerator_sums.py
python -B checks/numerator_sums.py --trim
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [calculation](checks/numerator_sums.py) forms the
ordered fourfold sum by fixing the first pair and summing
the final edge in their common compatible set. It computes
the connected terms separately by graph type. The
[tests](checks/test_numerator_sums.py) check all 64 possible
conflict graphs on four indices with loops imposed, compare
against literal ordered tuples, verify the archived numbers
and the numerator split, check (3) on small grids, and
test (12) on all $2^{18}$ subsets for the one-member list.
The calculation reuses the archived trace masses.

[MixedNumeratorSums.lean](BitstringSieve/MixedNumeratorSums.lean)
checks a finite frequency multiplicity inequality, the
difference square, the unequal-index split, a leaf bound,
three- and four-vertex algebra, elimination of the pair
term, the one-sided inequality, the subsampling expansion
and exponent arithmetic.
The interval majorant, trace bounds, graph summation
argument, probability estimates and asymptotic statements
are outside Lean.

## 7. Next question

For one-member orbits with inversion symmetry, (5) and
(10) give $D_2=S^2-4P_2-2L_2$ for the common-integer
exclusion. The most direct next target is an upper bound
for $P_2$ after excluding large denominator sums. In the
example its sign changes under just three deletions. A
uniform $P_2=o(1)$ on a suitably trimmed symmetric list
would reduce cancellation there to the disjoint **pair**
sum alone. Equation (11) gives a separate route if this
two-numerator correlation persists.

The [fourfold comparison](FOURFOLD_RELATIONS.md) now
allows removal of all multiplicatively dependent rational
quartets and short modular relations. It separates the
two pure occupancy sums from their relative sign.
