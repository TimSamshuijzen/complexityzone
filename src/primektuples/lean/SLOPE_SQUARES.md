# A square of slopes and separation of the two shapes

The [mixed four-cycle and six-cycle question](ANCHOR_PIN.md#7-next-question)
has a power-saving answer. I get
$$
 \boxed{\mathbb E(\mathcal A\mathcal B)\ll K^{3/20},
 \qquad |\mathcal T(E)|\ll K^{-1/40}.}                           \tag{1}
$$
This includes all pairs of slope vectors. It settles the
case of one anchor row shared with a private row when the
column triples are disjoint, and the transposed case.

The main idea is to **enlarge the set of slopes before
expanding the four-cycle trace**. Its positivity permits a
Cartesian square. The contribution with both rows and both
columns distinct is now a sum of squares. Its expectation
costs $O(K^{-1})$. We need the third moment only on the
original primitive sample.

Two consequences for the gap-two problem follow below.

* With arbitrary bounded weights on the anchor pair, **all
  pairs of shapes sharing a row or a column** contribute
  $O(K^{-1/130}(\log(2K))^{1/26})$, taking absolute values
  after the restricted shape sum at each anchor pair.
* In the remaining term for $\Delta(F)$ we may require six
  distinct rows, six distinct columns and 30 distinct trace
  inputs. We can even forbid a set of up to $K^{0.49}$
  ratios for each comparison of inputs across the shapes.
  The error in the earlier reduction stays $O(K^{-1/144+o(1)})$.

The signed sum on this separated set is still open. These
are analytic arguments for review, using the previous moment
estimates. The [Lean companion](BitstringSieve/MixedSlopeSquares.lean)
checks finite steps. The conclusions concern one auxiliary
sum, and the Hardy–Littlewood conjecture remains open.

## 1. The mixed moment

### 1.1. Sample and traces

Use the [original arithmetic law](ANCHOR_PIN.md#1-the-sum-and-its-replacement).
Thus $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$I=[K,2K)\cap\mathbb Z$, $G_p=\mathbb F_p^\times$. The
coprime $d,e$ are uniform in $(K^2,2K^2]$ with
$(de,1080p)=1$. Take a uniform sign $\sigma$, put
$\gamma=2\sigma g_0/(1080e^3)$ with $g_0$ fixed nonzero,
and take $\tau$ uniform in $(e/d)G_p^2$. Both matrices
use this same sample $\omega=(\gamma,\tau)$. Put
$$
 L_\tau(x,y)=\tau(y-\tau x),\qquad f_a(x,y)=f(\gamma a L_\tau(x,y)),
$$
with $f$ the real normalized rank-two Kloosterman trace.
Set all arrays to zero if the grid labels are repeated or
zero, retaining the original probabilities. We have $|f_a|\le2$.

For any nonzero slopes $a,c$ define
$$
 M_{ac}=f_a\circ f_c,\quad G_{ac}=K^{-1}M_{ac}M_{ac}^{\mathsf T},
 \quad U_{ac}=K^{-1}\operatorname{tr}G_{ac}^2,\quad
 B_{ac}=K^{-1}\operatorname{tr}G_{ac}^3 ,
$$
where $\circ$ denotes entrywise multiplication. The original
indices are $b$ in any prescribed active subset of the
primitive box of height $O(K^2)$ and $j=t,r$. The fixed
rational linear forms $s,t,r$ are pairwise independent, and
their three values are distinct and nonzero. A subscript
$bj$ on a matrix statistic denotes the slope pair
$(s(b),j(b))$. Write
$$
 \mathcal A=1+K^{-4}\sum_{b,j}U_{bj},\qquad
 \mathcal B=1+K^{-4}\sum_{b,j}B_{bj}.
$$
The [cube of the average](TWO_ROOT_TAIL.md#21-controlling-the-negative-part-before-transfer)
and [six-cycle estimates](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate)
give
$$
 \mathbb E\mathcal A^3+\mathbb E\mathcal B\ll 1,\qquad
 \mathbb E\mathcal B^2\ll K^{4/5}.                               \tag{2}
$$

### 1.2. Complete just the two slope lists

Take $\Lambda$ to be the union of the values of $s,t,r$ on
the active subset. Fixed rational coefficients and the box
size give $|\Lambda|\ll K^2$ by clearing a common denominator.
Each ordered slope pair appears at most once per role, since
the linear map for that role is invertible modulo $p$ for
large $p$ and reduction is injective on the box. In particular
$$
      0\le \mathcal A-1\le 2 K^{-4}
                    \sum_{a,c\in\Lambda} U_{ac}.                \tag{3}
$$
This uses the nonnegativity of each full trace, including
pairs added in passing to $\Lambda^2$, even when $a=c$.
There is no requirement that the enlarged set come from
primitive vectors.

For an ordered rectangle $R=(x,u,y,v)\in I^4$ let
$$
 H_R(a)= f_a(x,y)f_a(u,y)f_a(x,v)f_a(u,v).
$$
Keep multiplicities for repeated coordinates. Expanding
the right side of (3) without the factor two gives exactly
$$
 K^{-4}\sum_{a,c\in\Lambda}U_{ac}
   = K^{-7}\sum_{R\in I^4}\left(\sum_{a\in\Lambda}H_R(a)\right)^2
   = D+W .                                                       \tag{4}
$$
Here $D$ includes $x=u$ or $y=v$ and $W$ includes just
$x\ne u,\ y\ne v$. Both are nonnegative. At most $2K^3$
rectangles contribute to $D$, so $D\ll1$ pointwise.

For each rectangle in $W$ and $a\ne c$ some polynomial
among the eight trace inputs occurs exactly once. Within
one slope all four are distinct. If none were singletons,
the two sets of four polynomials would coincide. Comparing
quadratic coefficients would give
$\{ax,au\}=\{cx,cu\}$, forcing $(a-c)(x+u)=0$.
This is impossible for large $p$ as $0<x+u<4K$.

By the [quadratic trace estimate](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
the absolute value of the **direction mean** of $H_R(a)H_R(c)$
is $O(p^{-1/2})$, uniformly at fixed $d,e,\sigma$.
The geometric input there is the independence criterion and
even-rank monodromy in [Fouvry, Kowalski and Michel, Lemma 2.4](https://arxiv.org/pdf/1405.2293#page=10)
and [Section 3.2](https://arxiv.org/pdf/1405.2293#page=17).
The quadratic pullback and square-class restriction are
accounted for in that earlier estimate. This argument uses
a singleton before evaluation at $\tau$ and keeps the grid
test. The equal slopes cost $O(1)$ each. Consequently
$$
 \boxed{\mathbb E_\tau W
   \ll K^{-7}K^4\big(|\Lambda|+|\Lambda|^2p^{-1/2}\big)
   \ll K^{-1}.}                                                 \tag{5}
$$
The order of operations matters. Restricting the rectangle
sum to distinct coordinates before (3) would remove the
pointwise positivity that justified enlarging the slope set.

### 1.3. Interpolate only the excess

Put $R_*=(\mathcal A-1-2D)_+$. Then
$0\le R_*\le 2W$ and $R_*\le\mathcal A$.
Use (5) for its first moment and (2) for its third.
Two applications of Cauchy give
$$
 \begin{aligned}
 \mathbb E R_*^2 &\le(\mathbb E R_*\,\mathbb E R_*^3)^{1/2}
                      \ll K^{-1/2},\\
 \mathbb E(\mathcal A\mathcal B)&\le
 \mathbb E((1+2D)\mathcal B)
       +(\mathbb E R_*^2\,\mathbb E\mathcal B^2)^{1/2}
       \ll 1+K^{-1/4+2/5}\ll K^{3/20}.
 \end{aligned}                                                    \tag{6}
$$
No third moment for the artificial square is needed.
All products of the traces in the mixed moment are
nonnegative. Thus the same upper bound applies to the
[separated slope quadruples](ANCHOR_PIN.md#6-removing-pairs-with-short-relations),
with or without the earlier sample restriction.

In the notation of [the one-pin bound (15)](ANCHOR_PIN.md#41-the-mixed-moment)
we therefore have, uniformly in the event $E$ and bounded
anchor weight,
$$
 |\mathcal T(E)|\ll K^{-1/10}
    (1+(\mathbb E\mathbf1_E\mathcal A\mathcal B)^{1/2})
       \ll K^{-1/10+3/40}=K^{-1/40}.
$$
This proves (1). The transposed case has exactly the same
two traces. In particular the previous loss $K^{1/30}$
has been replaced by decay.

## 2. All row and column intersections

### 2.1. Statement

Use the [two ordered shapes](CROSSING_CELLS.md#1-the-two-comparisons-on-shapes)
through $i=(b,x,y)$ and $i'=(b',u,v)$. A shape has private
corners $(X_j,Y_j)$ for $j=t,r$ and internally distinct row
and column triples. Its weight is the product of the two
rectangle weights
$$
 T_{j,i}(X,Y)=M_{bj}(x,y)M_{bj}(x,Y)M_{bj}(X,y)M_{bj}(X,Y),
$$
with weight zero unless its 15 slots are clean. The two
copies of the $s$ input at the anchor count once in this
test. Write $w_i(P)$ for this weight and
$$
 A_i=K^{-2}\sum_P w_i(P),\qquad
 J_{ii'}(\mathcal U)=K^{-4}\sum_{P,P'}w_i(P)w_{i'}(P')
                                       \mathbf1_{\mathcal U}.
$$
Averages $\int_i=K^{-6}\sum_i$ and
$\langle\cdot\rangle=\mathbb E_\omega\int_i\int_{i'}$
use the full original mass. Put $\mathcal O$ for the event
that the two row triples intersect **or** the two column
triples intersect. Then
$$
 \boxed{\langle |J_{ii'}(\mathcal O)|\rangle
           \ll K^{-1/130}(\log(2K))^{1/26}.}                    \tag{7}
$$
This allows any bounded multiplier depending on the sample
and both anchors. The absolute value comes after the
restricted sum over shapes.

First take $x=u$. All shape pairs qualify. At a fixed row
write $[h]_x=K^{-5}\sum_{b,y}h(b,x,y)$. By
[the rooted second moment and the anchor estimate (13)](ANCHOR_PIN.md#32-averaging-the-errors),
$$
 K^{-1}\mathbb E\,\overline{[|A_i|]_x^2}
 \ll K^{-1}\mathbb E\,\overline{(C_x+\mathcal A)^2}
 \ll K^{-1/5}.                                                  \tag{8}
$$
Here $C_x=1+K^{-4}\sum_{b,j}(G_{bj}^3)_{xx}$, the bar
averages $x$, and
[$\mathbb E\,\overline{C^2}\ll K^{4/5}$](ANCHOR_PIN.md#2-a-second-moment-with-a-common-root).
The same argument for $y=v$ covers the union, even if the
anchor cells coincide. We now take $x\ne u,\ y\ne v$.

### 2.2. Exact patterns

An intersection pattern is a partial bijection between
the row triples and another between the column triples.
Each axis has $1+9+18+6=34$ possibilities. Apart from
(8) we estimate the contributions with **exactly** the
specified matches. A pin identifies a private coordinate
with an opposite anchor coordinate. Write $a,b_0$ for
the numbers pinned on the left and right and $m$ for
the number of private-to-private matches on either axis
combined.

The following table accounts for all $34^2$ patterns.
The first row is bounded as a union by (8). Counts in the
other rows refer to separate anchor lines.

| Configuration | Count | Upper bound apart from a constant |
| --- | ---: | ---: |
| Common anchor line | 427 | $K^{-1/5}$ |
| $a+b_0\ge2$ or $a+b_0=1,\ m\ge2$ | 624 | $K^{-7/24}$ |
| One pin, no private match | 8 | $K^{-1/40}$ |
| One pin and one private match, same rectangle on pinned side | 16 | $K^{-7/24}$ |
| One pin and one private match, different rectangles on pinned side | 32 | $K^{-3/10}$ |
| No pins, one private match | 8 | $K^{-1/130}(\log(2K))^{1/26}$ |
| No pins, two to four private matches | 40 | $K^{-1/3}$ |
| No shared coordinate | 1 | Excluded from (7) |

For the 624 patterns use the
[prescription count (11)](CROSSING_CELLS.md#41-matches-involving-an-anchor-coordinate).
Without excluding extra matches the bound in powers of $K$
is
$$
 -\frac{a+b_0}{2}+\frac{\lambda(a+m)+\lambda(b_0+m)}{48},
 \qquad
 \lambda(0)=34,\quad\lambda(1)=17,\quad\lambda(h)=0\ (h\ge2).
$$
Indeed, once the $m$ common private values have been chosen
the two shape sums separate. The two prescription bounds
pay for the $K^m$ choices. The exponent is at most $-7/24$
and every consistent extension still falls in this class.
Finite inclusion-exclusion thus gives the exact patterns.

The case of one pin alone is (1), including interchange of
the roles or a single specified role. In the case of one
pin and one private match on the same rectangle, the two
coordinate types must differ. This is precisely a
[private corner on a side](CROSSING_CELLS.md#44-a-private-corner-on-the-other-shapes-side).
Its unrestricted bound is $O(K^{-7/24})$. All additional
matches belong to the 624 cases just handled. With only
one private match and no pins, use the
[aligned-pair estimate (4)](ALIGNED_EDGES.md#1-statement),
which also holds for fixed rectangle roles and for columns.
In using these estimates a bound for all bounded weights
gives the absolute value in (7) by choosing the sign of
the restricted sum at the anchor pair.

### 2.3. Colored rectangles

It remains to justify the two rows of the table with 32
and 40 patterns. They all have at least two matches.
Drop the two cleanliness masks for now. With $h=a+b_0+m$
matches, a fixed pair of anchor cells allows $O(K^{8-h})$
choices of free coordinates. Each mask failure costs
$O(K^{-4})$ in normalized vector mass by the
[projective collision count](CROSSING_CELLS.md#31-cleanliness-errors-and-the-bounds-with-at-least-two-pins).
After $K^{-4}$ for the two shapes this gives $O(K^{-h})$
in (7).

Give every distinct row position of the pattern a different
prescribed color, including both anchor rows. Do the same
independently for columns. Uniform independent colors on
the actual coordinates, with as many colors on an axis as
distinct positions there, impose the exact pattern after
averaging and multiplying by a fixed constant. An unwanted
coincidence would require two colors at one position.
Keep the coloring fixed for the following bounds, including
the anchor restrictions.

Use $V_i$ for a free rectangle sum divided by $K$, $P_i(X)$
for one with fixed private row summed over its column and
divided by $K$, and the transpose for a fixed private
column. The matrix $T_i$ of a rectangle with both coordinates
fixed has no normalization. Suppress the role indices.
All private coordinates run through their prescribed color
classes, with zero elsewhere. For each fixed sample,
$$
 \int_i |V_i|^2\ll\mathcal B,\qquad
 \int_i\|P_i\|_2^2\ll\mathcal A,\qquad
 |P_i(X)|\ll1.                                                  \tag{9}
$$
The first is the [colored rectangle estimate](PRIVATE_ROW.md#32-the-two-remaining-rectangle-sums).
For the second, the strip is a bounded factor times an
entry of $H=K^{-1}M[:,Y]M[:,Y]^{\mathsf T}$ with the assigned
column class $Y$. Sum squares over the private row and
average the anchor row. This costs
$\operatorname{tr}H^2/K\le\operatorname{tr}G^2/K$ by
$0\le H\le G$. The transpose has the same traces.

Write $S=\sum_X P_i(X)P'_{i'}(X)$ for a common private
coordinate, and $T=K^{-2}\sum_{X,Y}T_i(X,Y)T'_{i'}(X,Y)$
for a common private corner. Uniformly in the coloring,
$$
                   \langle S^2\rangle\ll K^{-3/5},
             \qquad \langle T^2\rangle\ll K^{-2}.                \tag{10}
$$
The first follows from the [colored strip calculation (15)–(17)](PRIVATE_ROW.md#4-cancellation-across-the-common-row).
It uses only the coordinate projections and applies to
either axis. For the second use the
[common-corner count (13)](CROSSING_CELLS.md#42-a-common-private-corner).
Fixed colors only shorten the lists of corners and preserve
the same singleton alternatives. In particular vectors
with a shared scalar still cost $O(K^{-2})$ in the square.

Finally, up to bounded diagonal factors and projections,
$T_i$ is $M_{bj}$ times a bounded scalar. Hence
$$
 \|T_i\|_F\ll K,\qquad
 \|T_i\|_{\rm op}\ll (K\|G_{bj}\|_{\rm op})^{1/2}
                  \le K^{2/3}B_{bj}^{1/6}.                     \tag{11}
$$
The last inequality uses $\|G\|_{\rm op}^3\le\operatorname{tr}G^3$.

For the 32 cases the colored contribution is a bounded
pinned strip times $S$ times one free rectangle. Cauchy
using (9), (10) and $\mathbb E\mathcal B\ll1$ gives
$O(K^{-3/10})$.

### 2.4. The 40 patterns with only private matches

Use four vertices, the two rectangles on each side.
Each match is an edge between the corresponding rectangles.
Each vertex has at most one row and one column edge. Paths
therefore alternate coordinate types, and two edges on the
same pair of vertices represent a common corner. The
following list includes all configurations.

* **Two disjoint single edges** (8 patterns) give $S_1S_2$,
  of cost $O(K^{-3/5})$ by (10).
* **One double edge** (4) gives $T V_i V'_{i'}$. The second
  norm of $V_iV'_{i'}$ costs $O(K^{2/5})$ by (9) and (2),
  first integrating the anchors separately at fixed sample.
  The cost is $O(K^{-3/5})$ by (10).
* **A path of length two** (8) gives, up to transpose,
  $K^{-1} V_i (P'_{i'})^{\mathsf T}T_i \widetilde P'_{i'}$,
  where the tilde denotes a column strip. By (9), (11)
  and Cauchy over each anchor separately, the cost is
  $O(K^{-1/3}\mathbb E\mathcal B^{2/3}\mathcal A)=O(K^{-1/3})$.
  Indeed $\int_i |V_i|B_{bj}^{1/6}\ll\mathcal B^{2/3}$
  and the two strip norms integrate to $O(\mathcal A)$.
  Use (2) for the sample mean.
* **A double and a single edge** (8) give $TS$, costing
  $O(K^{-13/10})$ by (10).
* **A path of length three** (8) contracts two strips with
  two internal rectangle matrices. Its absolute value is
  bounded by $K^{-2}\|P_i\|_2\|T_i\|_{\rm op}
  \|T'_{i'}\|_{\rm op}\|P'_{i'}\|_2$.
  Each side uses $\int_i \|P_i\|_2 B_{bj}^{1/6}
  \ll\mathcal A^{1/2}\mathcal B^{1/6}$. The cost is
  $O(K^{-2/3}\mathbb E\mathcal A\mathcal B^{1/3})=O(K^{-2/3})$.
* **Two double edges** (2) give $T_1T_2$, costing $O(K^{-2})$.
* **A four-cycle** (2) gives $K^{-4}$ times the trace of
  a product of four rectangle matrices with transposes.
  Use a Frobenius norm on one matrix from each side and
  operator norms on the other two. By (11) this costs
  $O(K^{-2/3}\mathbb E\mathcal B^{1/3})=O(K^{-2/3})$.

These bounds are uniform in the coloring. Averaging the
colors and restoring the masks finishes (7).

## 3. Separating the trace inputs as well

Even with six rows and six columns, different scalars can
map different cells to the same trace input. The following
bound keeps the restriction $\mathcal O^c$ and the arbitrary
bounded anchor weights throughout. It adapts the
[fixed-slot argument](CUBIC_LINES.md#5-all-cross-matches-with-their-overlaps)
to the case of weights depending on both anchors.

For each of the $15^2$ comparisons across the two shapes
choose a set of at most $H$ forbidden nonzero ratios,
$1\le H\le K^{1/2}$. The sets may depend on the sample
and the two slot names. They are fixed before the anchors
and shapes are summed. Let $\mathcal L$ require that no
cross ratio of trace inputs belong to its forbidden set.
Then
$$
 \boxed{\langle |J_{ii'}(\mathcal O^c\cap\mathcal L^c)|\rangle
                     \ll K^{-1+o(1)}H^2.}                       \tag{12}
$$
In particular equality can be excluded by taking the set
$\{1\}$ in every comparison.

### 3.1. Fix coordinates before taking the direction mean

Apply inclusion-exclusion over the comparisons, with **one
condition per pair of slots**, regardless of $H$. Fix a
nonempty set of comparisons to be imposed simultaneously.
Enforce $\mathcal O^c$ by six independent row colors and six
column colors in the sense of Section 2.3, meaning that each
coordinate is colored independently and uniformly from its
axis's six colors. Keep all six assignments different on each
axis. The acceptance probability is $6^{-12}$ for a separated
pair and zero otherwise.

At one side let $h$ count the private coordinate positions
and $e_0$ the anchor coordinate positions appearing among
its selected slots. Thus $0\le h\le4$, $0\le e_0\le2$ and
$h+e_0\ge2$. For a fixed anchor $i$ and fixed values $q$ of
these $h$ private coordinates, let $Y_{i,q}$ be the colored
clean sum over the remaining positions, normalized by $K^{-2}$.
We have
$$
 \mathbb E\int_i\sum_q |Y_{i,q}|^2
             \ll 1+K^{2-h}.                                     \tag{13}
$$
Indeed, the list length at each assignment is at most
$K^{4-h}$. For the unmasked sum, the
[fixed-list square bound (8)](CROSSING_CELLS.md#31-cleanliness-errors-and-the-bounds-with-at-least-two-pins)
is $O(K^{-h}+K^{2-2h})$ after averaging vectors and sample.
It applies for all $h$ here, including zero and one, since
we keep both terms of that estimate. The squared mask
error is $O(K^{-2h})$ by (7) there. Sum over at most $K^h$
assignments. All color lists are independent of direction.
No trace input has been fixed in taking this mean.

### 3.2. Degrees of the matching relation

At a fixed admissible sample, form the bipartite graph
on assignments $(i,q),(i',q')$ cut out by all the selected
comparisons. Each assignment fixes all inputs involved on
that side, so the remaining shape sums factor on each edge.
Fix one opposite vertex. Each selected slot on our side
has at most $H$ possible input values, using any incident
comparison, with inversion if necessary.

Choose slots covering the $h+e_0$ appearing positions. The
first covers two and one can add a slot for each uncovered
position. Thus $r\le h+e_0-1$ slots suffice. For $e_0=0$
there are only two possible physical cells, the private
corners. In that case $h=2$ or $4$ and $r\le h/2$.
For any chosen tuple of $r$ values the
[input multiplicity bound (5)](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input)
gives $O(K^{3+o(1)})$ choices for the vector and first cell.
The other cells are determined by grid injectivity once
the vector is known. Add the $2-e_0$ unused anchor
coordinates. Hence the number of neighbors on this side is
$$
                    \ll K^{5-e_0+o(1)}H^r.                       \tag{14}
$$

Apply Cauchy over graph edges with weight $K^{-12}$ and
over the sample. In the squared factor for either side,
use (14) for the **opposite** side. The product of the
two factors is unchanged if we pair each degree bound
with the norm on its own side instead. By (13) each
regrouped squared factor is bounded by
$$
 K^{-1-e_0+o(1)} H^r(1+K^{2-h})
                     \ll K^{-1+o(1)}H^2.                         \tag{15}
$$
For $h\le2$, use $h+e_0\ge2$ and $r\le h+e_0-1$.
For $h>2$ and $e_0=0$ use the two-corner observation.
For $h>2$ and $e_0=1,2$ use respectively $r\le4,5$
and $H^2\le K$. This proves (12) after averaging colors
and summing the bounded number of comparison patterns.
The absolute value can be taken separately at each anchor
pair by the triangle inequality over the fixed assignments.

### 3.3. The remaining signed term

Use the [original height test](LARGE_HEIGHT.md#1-the-sum-and-the-cutoff)
and [large-anchor event $\mathcal E$ of (14)](ANCHOR_TAILS.md#5-returning-to-the-signed-sum).
For $H\le K^{0.49}$, (7) and (12) give
$$
 \boxed{\begin{aligned}
 \Delta(F)={}&
 \Big\langle \mathbf1_{xv\ne uy}\mathbf1_{\mathcal E}
 F\left(\frac{s(b')}{s(b)}\,\frac{v-\tau u}{y-\tau x}\right)
              J_{ii'}(\mathcal O^c\cap\mathcal L)\Big\rangle\\
 &\quad + O(K^{-1/144+o(1)}).
 \end{aligned}}                                                  \tag{16}
$$
Indeed $1/130>1/144$ and $1-2(0.49)>1/144$.
The large tests continue to use the original clean anchors.
For example one may exclude in every slot comparison all
ratios of rational height at most $K^{0.24}$, including 1.
There are $O(K^{0.48})$ of these. The two shapes then have
14 physical cells, 30 distinct input values and just the
two required doubled occurrences, one at each anchor.

Equation (16) gives no cancellation within this last
correlation. Even after all the exclusions both shapes
use the same direction and denominator scale.

## 4. Numerical and formal checks

### 4.1. The square of slopes

Use the [original inner box](PRIVATE_ROW.md#71-the-original-signed-test)
of primitive $(m,n)$ with $1\le m,n\le\lfloor K^2/8\rfloor$,
$(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and the full denominator,
sign and direction law. The [slope archive](checks/slope_squares.csv)
uses (4), with $W_{\rm same}$ the $a=c$ part of $W$.
The added ones in $\mathcal A,\mathcal B$ remain on
inadmissible grids. No rescaling is applied in this table.

| $K$ | $p$ | $\#\Lambda$ | $\mathbb E D$ | $\mathbb E W$ | $\mathbb E W_{\rm same}$ | $\mathbb E(\mathcal A\mathcal B)$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 11 | 0.544428 | 0.052769 | 0.052682 | 1.219690 |
| 6 | 1297 | 16 | 0.515865 | 0.048846 | 0.048856 | 1.157499 |
| 7 | 2437 | 28 | 0.794509 | 0.057858 | 0.057843 | 1.166870 |
| 8 | 4099 | 46 | 1.201491 | 0.066877 | 0.066886 | 1.178407 |
| 9 | 6571 | 59 | 1.210104 | 0.062540 | 0.062541 | 1.162084 |
| 10 | 10009 | 77 | 1.329479 | 0.061253 | 0.061258 | 1.152487 |

The difference between the two $W$ columns is the signed
contribution of unequal slopes. Their means are close even
though (5) allows both parts at the same order. The script
checks (3) at each admissible sample. The largest observed
fraction $(\mathcal A-1)/(2(D+W))$ ranges from 0.0180 to
0.0744 across the six sizes. In fact $R_*$ is zero throughout
these runs. The enlargement is loose in this small box and
these data cannot measure the upper tail of the excess.

### 4.2. Direct separation

The [coordinate archive](checks/separate_axes.csv) uses the
same inner box and the signed test in (16) with nonparallel
anchors. It classifies each full clean anchor by
$|A_i|>K^{1/18}$ before summing vectors, with no product
cutoff. Here we test just the coordinate split (7), omitting
$\mathcal E$ and $\mathcal L$. The columns are $10^9$ times
the archive entries, which include the factor 256. The last
column takes absolute values of the separated sum at each
sample and number of large anchors before averaging.

| $K$ | Full signed sum | Shared coordinate | Separated | Separated, absolute after grouping |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 119.544398 | 114.366418 | 5.177980 | 380.881580 |
| 7 | 3.123105 | 4.928432 | −1.805328 | 704.155815 |

For an unordered nonparallel cell pair in different rows
and columns the number of pairs of disjoint row and column
patterns is $(\binom{K-2}2\binom{K-4}2)^2$. This gives
36 patterns on each of 435 pairs at $K=6$, and 900 on each
of 861 pairs at $K=7$. The two assignments of private
columns and both rectangle orders are included after
checking cleanliness. Reversal of the full pair uses
inversion symmetry of the signed test. The overlap column
is the full sum minus the directly computed separated sum.

At $K=7$ the full sum and the separated part have opposite
signs. In particular (7) is an asymptotic absolute bound.
It gives no small relative error for these finite totals.

### 4.3. Reproduction

Run from the Lean directory. The first two commands print
CSV. The coordinate calculation defaults to $K=6$ and takes
longer at $K=7$.

~~~text
python -B checks/slope_squares.py 10
python -B checks/separate_axes.py 7
python -B checks/coordinate_patterns.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
~~~

The [pattern enumeration](checks/coordinate_patterns.py)
classifies all 1,156 pairs of partial bijections. The
[tests](checks/test_slope_squares.py) verify the square
against both full Gram traces and ordered rectangle sums,
check the no-swap property on a small prime, and check (15)
by finding minimum covers of all 32,767 nonempty slot
selections. They compare path and cycle contractions with
direct sums and check signed separation by enumerating
ordered clean shapes. They
regenerate the $K=5$ slope and $K=6$ separation runs
and compare common statistics to the
[cycle](checks/anchor_pin_cycles.csv) and
[physical overlap](checks/crossing_cells.csv) archives.

[MixedSlopeSquares.lean](BitstringSieve/MixedSlopeSquares.lean)
checks the scaled row-pair obstruction, the full four-cycle
identity, exchange and positivity for the enlarged square,
the two estimates for the excess, the fourth-power form of
the mixed Cauchy bound and exponent arithmetic. The trace
estimates, analytic inequalities and asymptotic results
are outside Lean.

## 5. Next question

With (16) the remaining dependence is arithmetic. I would
study the signed sum as a function of the ratio of the two
first inputs at the anchors. For each such ratio compare
the mass at that ratio with the masses at its two cubic
rotations. The height test sees just this difference.
An estimate should keep the common direction and denominator
scale in both shapes, since neither the coordinate exclusions
nor the input comparisons separate that part of the law.

The [cubic rotation estimates](CUBIC_ROTATIONS.md) remove
sparse collections of triples and extend the rational height
cutoff while preserving the error in (16). They leave a
signed sum over the remaining partial triples.
