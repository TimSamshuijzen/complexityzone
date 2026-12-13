# An anchor row shared with a private row

Consider the [next one-row overlap](ALIGNED_EDGES.md#7-next-question).
The shared row is the first anchor row and a private row of
the second shape. All six columns are distinct. The reverse
ordering and the transposed geometry admit the same bounds.

I obtain three results for this configuration.

* The exact sum equals a product involving the **original clean
  first anchor**, a prescribed strip and a free rectangle, with
  error $O(K^{-1/10})$. See (4).
* The unrestricted bound is $O(K^{1/30})$. Applying the
  [previous prescription bounds](CROSSING_CELLS.md#3-the-cost-of-prescribing-private-coordinates)
  separately gives $K^{17/24-7/48}=K^{9/16}$. The improvement
  uses the mean square of the six-cycle with **one root fixed
  before squaring**, averaged over roots.
* Up to $O(K^{-1/1000})$ only the joint conditions in (17)
  and (18) remain. A sufficient condition for a power saving
  is $\mathbb E(\mathcal A\mathcal B)\ll K^{1/5-\delta}$ for
  some fixed $\delta>0$. The available bound here is
  $O(K^{4/15})$. In [Section 6](#6-removing-pairs-with-short-relations)
  I remove slope quadruples admitting a nonzero relation
  of height at most $K^{0.64}$ from that sufficient estimate.

The [subsequent square of slopes](SLOPE_SQUARES.md) bounds
the mixed moment by $O(K^{3/20})$ and gives $O(K^{-1/40})$
for the full overlap. This is an analytic argument for review in the
auxiliary gap-two problem. The [Lean file](BitstringSieve/MixedAnchorPin.lean)
checks finite steps only.

## 1. The sum and its replacement

Keep the [original sampling law and normalization](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction).
Take $I=[K,2K)\cap\mathbb Z$, $p\asymp K^4$ prime,
$p\equiv1\bmod6$. The coprime denominators $d,e$ are uniform
in $(K^2,2K^2]$ with $(de,1080p)=1$. Take a uniform sign
$\sigma$, $\gamma=2\sigma g_0/(1080e^3)$ with $g_0$ fixed
and nonzero, and $\tau$ uniform in $(e/d)(\mathbb F_p^\times)^2$.
Both anchors use the same sample $\omega=(\gamma,\tau)$.

For any prescribed subset of the primitive box of height
$O(K^2)$ retain vectors $b$ with nonzero distinct values
of the pairwise independent fixed rational linear forms $s,t,r$.
With $j=t,r$ and $f$ the normalized rank-two Kloosterman trace put
$$
 M_j(x,y)=f(\gamma s(b)\tau(y-\tau x))f(\gamma j(b)\tau(y-\tau x)),
 \qquad G_j=M_jM_j^{\mathsf T}/K .
$$
We have $|M_j|\le4$. Set the matrices to zero when the labels
$\tau(y-\tau x)$ on the grid are repeated or zero, retaining
the probability of these samples.

Write $i=(b,x,y)$, $i'=(b',u,v)$. At fixed sample define
$$
 [h]_x=K^{-5}\sum_{b,y}h(b,x,y),\qquad
 \overline a=K^{-1}\sum_x a_x,\qquad
 \int_i h=\overline{[h]_x}.
$$
Each measure has bounded mass. Write
$$
 R_{j,i}(X,Y)=M_j(x,y)M_j(x,Y)M_j(X,y)M_j(X,Y).
$$
A shape $P$ has two private corners $(X_j,Y_j)$,
$j=t,r$, with distinct row and distinct column triples.
Its weight $w_i(P)$ is the product of those two rectangles,
zero unless the 15 input slots are distinct after merging
the two copies of the $s$ input at the anchor. Set
$A_i=K^{-2}\sum_P w_i(P)$. Use primes for the second shape.

Require $x\ne u$, and impose the following intersection
condition $\mathcal R$.
$$
 \{x,X_t,X_r\}\cap\{u,X'_t,X'_r\}=\{x\},\qquad
 \{y,Y_t,Y_r\}\cap\{v,Y'_t,Y'_r\}=\varnothing .                  \tag{1}
$$
For an event $E$ on samples, the sum is
$$
 \mathcal T(E)=\mathbb E\mathbf1_E
   \int_i\int_{i'} W_{ii'}\mathbf1_{x\ne u,\,y\ne v}
    K^{-4}\sum_{P,P'} w_i(P)w_{i'}(P')\mathbf1_{\mathcal R}.      \tag{2}
$$
Any $|W_{ii'}|\le1$ fixed by the sample and anchors is allowed.
This includes the [height test](LARGE_HEIGHT.md#1-the-sum-and-the-cutoff)
$\mathbf1_{xv\ne uy}F((s'/s)(v-\tau u)/(y-\tau x))$
and tests on the original clean $A_i,A'_{i'}$.

Use unrestricted rectangles with just their own axes removed.
For the right rectangle whose private row is fixed at $x$,
let $m=M'_k(u,v)M'_k(x,v)$. Define
$$
 \begin{aligned}
 V_{j,i}&=K^{-1}\sum_{X\ne x,\,Y\ne y} R_{j,i}(X,Y),\\
 P'_{k,i'}(x)&=K^{-1}\sum_{Y\ne v} R'_{k,i'}(x,Y)
       =m(G'_{k,ux}-m/K).
 \end{aligned}                                                    \tag{3}
$$
Here $P'$ with a role subscript denotes the prescribed strip.
Then uniformly in $E,W$,
$$
 \boxed{\mathcal T(E)=
 \mathbb E\mathbf1_E\int_i\int_{i'} W_{ii'}\mathbf1_{x\ne u,\,y\ne v}
       A_i\sum_{k\ne l}P'_{k,i'}(x)V'_{l,i'} + O(K^{-1/10}).}    \tag{4}
$$
The sum takes both orders of $t,r$. Each of the two terms
can be treated separately. The error estimate allows absolute
values at each sample and anchor pair after summing the shapes.

## 2. A second moment with a common root

Suppress vector and role indices within a single matrix. Write
$$
 d_x=(G^2)_{xx},\quad c_x=(G^3)_{xx},\quad g_{xu}=|G_{xu}|,\quad
 D_x=1+K^{-4}\sum_{b,j}d_x,\quad C_x=1+K^{-4}\sum_{b,j}c_x.
$$
Use the sample quantities
$$
 \mathcal A=\overline D,\quad \mathcal B=\overline C,\quad
 \mathcal Q=\overline{C^2},\quad \mathcal H=\overline{D^4},\quad
 \mathcal J=K^{-4}\sum_{b,j}\sum_{x\ne u}g_{xu}^{13}.
$$
Thus $\mathcal A,\mathcal B$ are normalized traces of powers
two and three with an added 1. Positivity gives
$d_x^2\le G_{xx}c_x\ll c_x$, so $D_x^2\ll C_x$ and
$\mathcal A^2\le\overline{D^2}\ll\mathcal B$.
The earlier [cycle estimates](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate),
[cube of the mean](TWO_ROOT_TAIL.md#21-controlling-the-negative-part-before-transfer),
[fourth moment](ROW_ENERGY_TAIL.md#1-two-positive-moments) and
[shifted thirteenth moment](ALIGNED_EDGES.md#1-statement) give
by bounded-mass Hölder
$$
 \mathbb E\mathcal B+\mathbb E\mathcal A^3\ll1,\quad
 \mathbb E\mathcal B^2\ll K^{4/5},\quad
 \mathbb E\mathcal H\ll K^{3/4},\quad
 \mathbb E\mathcal J\ll K^{-2}\sqrt{\log(2K)}.                   \tag{5}
$$
For transposed matrices the traces are unchanged, the
rooted fourth moment argument exchanges the two axes in the
completion, and the [shifted estimate](ALIGNED_EDGES.md)
also covers the transpose. The stronger six-cycle estimate
needed here is
$$
 \boxed{\mathbb E\mathcal Q\ll
   1+K^{-4}\mathbb E\sum_{b,j}\overline{c^2}\ll K^{4/5}.}        \tag{6}
$$
The first inequality is Cauchy. The point of the second is
that averaging $x$ **after** squaring costs no extra power
in the bound. Here is the proof.

### 2.1. The two cycles sharing a row

Expand
$$
 c_x=K^{-3}\sum_{a,b_0,y,z,w}
     M(x,y)M(a,y)M(a,z)M(b_0,z)M(b_0,w)M(x,w).
$$
Let $Z_x$ be the part with both triples distinct internally.
Complete the parameters as in the
[simple six-cycle calculation](PRIVATE_ROW.md#22-completing-the-simple-six-cycle),
using $M(x,y)=f(u_0(x+\lambda y))f(v_0(x+\lambda y))$ on
$\lambda u_0 v_0(u_0-v_0)\ne0$ without a grid restriction.
A pair in $\overline{Z^2}$ has **five** row slots, including
the common root, and **six** column slots. The normalizing
factor is $K^{-7}$. Let $T$ denote the unnormalized complete
sum of the pair over the three parameters.

Equal physical cell sets have $O(K^6)$ choices. The first
cycle fixes all coordinates of the second up to permutations.
Otherwise a singleton cell gives $T\ll p^2$ in absolute value.
Outside $O(1)$ directions the labels of distinct cells are
distinct and nonzero. The two scalar sums then each cost
$O(\sqrt p)$ by [Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18),
and deleting the scalar diagonal costs $O(p)$ per direction.
At most four different column values cost $O(K^9)$ lists
and can be handled at this precision after separating equality.

On the remaining lists we count exceptions to $|T|\ll p^{3/2}$.
Use every finite extension of size $q$ with the lifted
character. Over valid fixed row lists the second moment in
all six column slots is $O(q^9)$ by the
[transposed section argument](PRIVATE_ROW.md#22-completing-the-simple-six-cycle).
Each column slot still has two distinct incident rows.
In the reverse section with fixed valid columns and at least
five different column values we have
$$
       \sum_{\mathbf x\in\mathbb F_q^5}|T(\mathbf x,\mathbf y)|^2
       \ll q^5(q^3+q^6q^{-5/2})\ll q^{17/2}.                    \tag{7}
$$
Indeed the square gives two parameter triples. In each
private row there are two distinct shifts. At the common
root there are four incident column occurrences with at
least two different values occurring just once. At any row
an unmatched slope gives a singleton affine map. Even with
equal unordered slope pairs, avoiding a singleton forces
the two distinct singly occurring shifts from the first
triple to match shifts of the second. Subtraction fixes the
ratio of directions to one of boundedly many values. Thus
only $O(q^3)$ pairs can fail at any one of the five rows.
For all other pairs the five independent row sums each save
$\sqrt q$ by the [affine trace estimate](https://arxiv.org/pdf/1405.2293#page=17).
This proves (7), with the sum extended to all row lists by
positivity before expansion.

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one. As in the
[original completion](PRIVATE_ROW.md#22-completing-the-simple-six-cycle),
the compact direct image of 24 phases with twist 12 has
integral weights and bounded complexity. Identifying one
row variable and fixing sections preserve the uniform
degree bounds in this construction. The global second
moment on the valid open set is $O(q^{14})$ by summing
the column sections. The weight-four loci have dimensions
at most $14-4=10$ globally, $9-4=5$ with rows fixed and
$\lfloor17/2\rfloor-4=4$ with columns fixed. They have
bounded degree. Take a common constant in the threshold
for the three estimates.

### 2.2. Counting the exceptions and transferring

A bounded-degree nonzero polynomial vanishes on the global
exceptional values. Separate nonzero rescalings of the row
and column lists preserve $T$ by reindexing the parameters.
Thus a nonzero bihomogeneous component also vanishes there
for all large $p$. We need
$$
   \#\{\text{exceptional lists in }I^5\times I^6\}
         \ll K^{49/5}.                                          \tag{8}
$$
Here the roles of the two sections matter. A factor in
only one group costs $O(K^9)$ using the other section.
For a mixed irreducible factor specialize the **five rows**
and factor in the **six columns**. The
[varying-hyperplane argument](EVEN_RATIOS.md#52-mixed-factors-and-varying-hyperplanes)
with $H=\lfloor K^{1/5}\rfloor$ discards $O(H^2 K^4)$
row lists. In detail the six test lines are in column
space. Each rational test slope of height at most $H$
gives a nonzero polynomial in five row variables by the
same Bézout identity. Discarded valid rows have $O(K^5)$
exceptional columns each. On the other rows the
[nonlinear homogeneous bound](EVEN_RATIOS.md#51-a-nonlinear-homogeneous-polynomial-in-six-coordinates)
costs $O(K^{24/5})$ per row list, and each linear factor
costs $O(K^5/H)$ by spacing along its test line. Hence
$K^9+H^2K^9+K^5(K^{24/5}+K^5/H)\ll K^{49/5}$, proving (8).

Consequently
$$
 p^{-3}\sum_{\lambda,u_0,v_0}^{*}\overline{Z^2}
 \ll K^{-7}\big(K^6+(K^9+K^{49/5})p^{-1}+K^{11}p^{-3/2}\big)
 \ll K^{-6/5}.                                                  \tag{9}
$$
The [short-denominator transfer](PRIVATE_ROW.md#23-returning-to-the-original-sample)
costs $K^2$ on the nonnegative square. The parameter ratio
fixes the primitive direction up to bounded multiplicity,
$\lambda=-1/\tau$ fixes $\tau$, and the scale fixes at most
three $e$ per sign. The result is $O(K^{4/5})$ on the
arithmetic sample including the vector normalization.

### 2.3. Repeated coordinates

A repeated row costs $O(d_x)$ after summing all columns,
using the bounded diagonal of $G$. Its squared average
is controlled by $d_x^2\ll c_x$ and (5). Intersections
of a row and a column coincidence, and the all-equal
column case, each have $O(K^3)$ choices at a fixed root
and contribute $O(1)$.

For the other column coincidences let $m_y$ be column $y$
and put $L=K^{-1}\sum_y m_ym_y^{\mathsf T}\|m_y\|^2/K$.
Then $0\le L\le16G$. Either $y=z$ or $z=w$ gives
$(LG)_{xx}$ after summation. Its square is at most
$(L^2)_{xx}d_x\ll \|G\|_{\rm op} d_x$ because $L_{xx}\ll1$.
For this matrix put $a_0=\operatorname{tr}G^2/K$. Averaging
over $x$ costs $O(K^{1/2}a_0^{3/2})$ by the Frobenius
bound. The remaining coincidence $y=w$ gives
$K^{-2}\sum_y M(x,y)^2 m_y^{\mathsf T}Gm_y\ll a_0$.
Both estimates suffice by the [bounded sampled third moment
of $a_0$](TWO_ROOT_TAIL.md#21-controlling-the-negative-part-before-transfer).
This completes (6). The transposed case follows by exchanging
rows and columns in the completion and reindexing
$(\lambda,u_0,v_0)\mapsto(1/\lambda,\lambda u_0,\lambda v_0)$.

## 3. Restoring the original first anchor

### 3.1. Exact colors and single-rectangle errors

Fix the two anchor cells on separate rows and columns
and one choice of $k,l$. First drop both cleanliness tests
inside (2), keeping $W$ fixed. For each shape, a collision
of different forms imposes one projective condition on its
vector, with boundedly many primitive lifts as in the
[earlier cleanliness bound](PRIVATE_ROW.md#31-restoring-cleanliness-costs-little).
Equal forms at different cells cannot collide. There are
$O(K^4)$ left shapes and $O(K^3)$ right shapes before the
factor $K^{-4}$ in (2). The vector cost of either failure
is $O(K^{-4})$, so the total error is $O(K^{-1})$.

Independently color each row other than $x,u$ with three
equiprobable colors and each column other than $y,v$ with
four. Give the three free row slots distinct prescribed
colors, and do the same for the four private column slots.
Use a factor 3 for each required free row and 4 for each
required column. The row pinned to $x$ requires no color.
The expectation of the product
$V^*_{t,i}V^*_{r,i}P'^*_{k,i'}(x)V'^*_{l,i'}$
with those restrictions is exactly the sum with (1)
and the two masks dropped. A repeated free coordinate
cannot meet the color requirements.

Write $\Delta$ for the colored value minus (3), and
$\|\cdot\|_4$ here for the fourth norm **in the colors**.
For one matrix let $\widetilde d_y$ be the row statistic
of the transpose. Uniformly in the opposite anchor,
$$
 \|\Delta V_{j,i}\|_4^2\ll 1+d_x+\widetilde d_y,\qquad
 \|\Delta P'_{k,i'}(x)\|_4\ll K^{-1/2}.                         \tag{10}
$$
Deleting the opposite anchor axes in a free rectangle
removes at most $2K$ terms at cost $O(1)$. For the strip
the other anchor column costs $O(K^{-1})$. On the remaining
coordinates write each normalized selector as one plus
a centered bounded variable. There are a row sum, a column
sum and a bilinear sum in these centered variables. In the
row sum a coefficient is the strip (3) with at most two
columns omitted. The sum of squares is $O(1+d_x)$. The
column sum has the transposed bound. The bilinear
coefficients are $O(K^{-1})$ each with total square $O(1)$.
A linear form in independent bounded centered variables
has fourth moment at most a constant times the squared
sum of squared coefficients by expansion. Apply this twice
to the bilinear sum using the triangle inequality in
$L^2$ for the sum of squares after the first step.
The strip has only a column sum with $O(K)$ coefficients
of size $O(K^{-1})$. This proves (10).

### 3.2. Averaging the errors

Use $C_x^+=C_x+\mathcal A$. Then
$\overline{C^+}\ll\mathcal B$ and
$\overline{(C^+)^2}\ll\mathcal Q$. We have
$$
 \begin{aligned}
 [|V_j|^2]_x &\ll C_x,&
 [\|\Delta V_j\|_4^2]_x&\ll D_x+\mathcal A,&
 [\|V_j^*\|_4^2]_x&\ll C_x^+,\\
 \int_{i'}\mathbf1_{u\ne x}\big(|P'_k(x)|^2+
             \|P'^*_k(x)\|_4^2\big)&\ll D_x/K .
 \end{aligned}                                                    \tag{11}
$$
For the first bound, restoring both axes costs $O(1)$
and gives $M_j(x,y)(G_j M_j)_{xy}$. The mean over $y$ of
$|(G_j M_j)_{xy}|^2$ is $c_x$. For the second use (10)
and equality of the row and column means of $d$.
The strip bound follows by summing $g_{xu}^2$ over $u$
and using (10). For factors depending on both anchors,
these estimates apply to the pointwise envelopes in
(10) and the triangle inequality. These envelopes are
independent of the other anchor except for the required
row $x$ in the strip.

Telescope the four factors from colored to unrestricted,
using Hölder in the colors for each product. The common
coloring creates no independence assumption between factors.
Use Cauchy at row $x$ for the two left factors and over
$i'$ for the other two. The three types of errors are
bounded, up to constants, by
$$
 \begin{array}{ll}
 \Delta P' & K^{-1/2}\mathbb E\mathcal B^{3/2},\\
 \Delta V\ \text{on the left} &
 K^{-1/2}\mathbb E\sqrt{\mathcal B}
     \ \overline{\sqrt{C^+(D+\mathcal A)D}},\\
 \Delta V'\ \text{on the right} &
 K^{-1/2}\mathbb E\sqrt{\mathcal A}\ \overline{C^+\sqrt D}.
 \end{array}                                                       \tag{12}
$$
The second is bounded by the first using
$\overline{D^2}\ll\mathcal B$. The third is
$O(K^{-1/2}\mathbb E\mathcal A\sqrt{\mathcal Q})$
by row Cauchy. All three are $O(K^{-1/10})$ by (5) and (6).

To put back the first clean anchor, color just its two
private rows and two private columns with two colors each,
excluding its own axes. The same telescope for two factors
and the cleanliness count give
$$
 [|A_i-V_{t,i}V_{r,i}|]_x
    \ll \sqrt{C_x^+(D_x+\mathcal A)}+K^{-2},
 \qquad [|A_i|]_x\ll C_x^+.                                     \tag{13}
$$
Multiplying the first bound by the mean right product
costs at most the second bound of (12) up to constants.
This proves (4).

## 4. What still has to cancel

### 4.1. The mixed moment

By (11) and (13) the absolute contribution of the product
in (4), even restricted to a subset of its terms after the
rectangle sums, is at most a constant times
$$
 K^{-1/2}\mathbb E\mathbf1_E\sqrt{\mathcal B}\
          \overline{C^+\sqrt D}
 \ll K^{-1/2}\mathbb E\mathbf1_E
             \sqrt{\mathcal B\mathcal A\mathcal Q}.              \tag{14}
$$
The part from adding $\mathcal A$ to $C_x$ alone costs
$O(K^{-1/2})$ by (5). By Cauchy and (6) we obtain
$$
 \boxed{|\mathcal T(E)|\ll K^{-1/10}
       \big(1+(\mathbb E\mathbf1_E\mathcal A\mathcal B)^{1/2}\big).} \tag{15}
$$
Now Hölder and (5) give
$$
 \mathbb E\mathbf1_E\mathcal A\mathcal B
 \ll (\mathbb E\mathbf1_E\mathcal B^{3/2})^{2/3}
 \ll K^{4/15}.
$$
This proves the unrestricted $O(K^{1/30})$ bound. It also
gives two sufficient estimates for decay. Either one on the
remaining event below would suffice, for some $\delta>0$.
$$
 \mathbb E\mathbf1_E\mathcal A\mathcal B\ll K^{1/5-\delta}
 \quad\text{or}\quad
 \mathbb E\mathbf1_E\mathcal B^{3/2}\ll K^{3/10-\delta}.         \tag{16}
$$
The first keeps track of how the four-cycle and six-cycle
averages occur together. The second uses a single statistic.

### 4.2. Necessary sample and row conditions

In the product in (4) retain just the samples satisfying
$$
 \boxed{\begin{gathered}
 K^{0.59}<\mathcal B<K^{1.01},\qquad
 K^{0.19}<\mathcal A<K^{0.41},\qquad
 \mathcal Q>K^{1.38},\\
 \overline{C\sqrt D}>K^{-1/25}\sqrt{\mathcal Q\mathcal A}.
 \end{gathered}}                                                 \tag{17}
$$
On these samples restrict each summand to
$$
 \boxed{\begin{gathered}
 C_x>K^{0.74},\qquad D_x>K^{0.19},\qquad |A_i|>K^{0.74},\\
 |V'_{l,i'}|>K^{0.28},\qquad K^{-0.41}<|G'_{k,ux}|<K^{-0.12}.
 \end{gathered}}                                                 \tag{18}
$$
The resulting signed product differs from $\mathcal T(\mathrm{all})$
by $O(K^{-1/1000})$. In particular (17) has probability
$O(K^{-0.59})$ by (5). The probability bound alone does
not control the size of its contribution.

Here are the costs, all for the positive majorant before
the remaining summation with signs.

* Below the lower cutoff on $\mathcal B$, its $3/2$ moment
  on that event is $O(K^{0.295})$ by the first moment.
  Above the upper cutoff use the second moment to get
  $O(K^{0.8-1.01/2})$, the same bound. In (15) the cost
  is $O(K^{-1/10+0.295/3})=O(K^{-1/600})$.
* For small $\mathcal A$ the mixed moment costs $O(K^{0.19})$.
  Above $K^{0.41}$ it is $O(K^{0.4-0.41/2})$ by Cauchy
  with the third moment of $\mathcal A$. Both give savings
  of at least $1/400$ in the exponent.
* For $\mathcal Q\le K^{1.38}$ use
  $\sqrt{\mathcal Q}\le K^{1.38/6}\mathcal Q^{1/3}$ in (14)
  with Hölder weights $1/2,1/6,1/3$ for $\mathcal B,\mathcal A^3,
  \mathcal Q$. The exponent is $-1/2+1.38/6+0.8/3=-1/300$.
  Failure of the last test in (17) gains $K^{-1/25}$ on
  $K^{1/30}$ after separating the added $\mathcal A$.
* Put $T=K^{0.74}$. For either $C_x\le T$ or $|A_i|\le T$
  let $X_x$ be the restricted $[|A_i|]_x$. In the first
  case use $\mathcal A<K^{0.41}$ already obtained. Thus
  $X_x\ll T$ in either case and $\overline X\ll\min(T,\mathcal B)$.
  Row Cauchy bounds the cost by
  $K^{-1/2}\mathbb E\sqrt{\mathcal B}\sqrt{T\overline X\mathcal A}$
  up to constants. Using
  $\overline X\ll T^{1/3}\mathcal B^{2/3}$ gives
  $O(K^{-1/2}T^{2/3})$ by (5).
* For small $D_x$ use (14) before row Cauchy. The cost
  is $O(K^{-1/2+0.19/2}\mathbb E\mathcal B^{3/2})=O(K^{-1/200})$.
  For small $|V'_{l,i'}|$ replace $\sqrt{\mathcal B}$ by
  $K^{0.28}$ in the first expression in (14). Row Hölder
  and interpolation give
  $\overline{C^+\sqrt D}\ll
  \mathcal B^{3/4}\mathcal Q^{1/8}\mathcal H^{1/8}$.
  Hence the exponent is $-1/2+0.28+0.8/8+0.75/8=-0.02625$.
* For the small edge in (18), bound (3) by $O(K^{-0.41})$.
  The cost is $O(K^{-0.41}\mathbb E\mathcal B^{3/2})=O(K^{-0.01})$.
  For the upper tail write
  $D_x^{\rm high}=K^{-4}\sum_{b,j}\sum_{u\ne x}
  g_{xu}^2\mathbf1_{g_{xu}\ge K^{-0.12}}$.
  Cauchy on the $O(K)$ normalized mass at a fixed row gives
  $\overline{(D^{\rm high})^2}\ll K^{9(0.12)}\mathcal J$ by
  $g^4\le K^{9(0.12)}g^{13}$ on this set. There the strip
  is $O(g)$, so replace $D$ by $D^{\rm high}$ in (14) before row
  Cauchy. The result is bounded by a constant times
  $K^{-1/2}\mathbb E\sqrt{\mathcal B\mathcal Q}
    (K^{9(0.12)}\mathcal J)^{1/4}$, which by (5) and (6)
  is $O(K^{-13/100}(\log(2K))^{1/8})$.

### 4.3. A test for alignment via pairs of rows

One can test the last condition of (17) using the individual
Gram entries. Put $Z=I_K+K^{-4}\sum_{b,j}G_j\circ G_j$ with
entrywise product $\circ$. The matrix $Z$ is positive
semidefinite since each summand is a Gram matrix of
tensor squares. Also $Z\mathbf1=D$. Cauchy first with
weight $C$ and then in the quadratic form of $Z$ gives
$$
 (\overline{C\sqrt D})^4\le
 \mathcal B^2(\overline{CD})^2
 \le \mathcal B^2\mathcal A\, C^{\mathsf T}Z C/K .
$$
Thus the remaining samples satisfy
$$
 K^{-4/25}\mathcal Q^2\mathcal A/\mathcal B^2
 < C^{\mathsf T}Z C/K
 \ll \mathcal Q+K^{9/13}\mathcal J^{2/13}
                    \mathcal B^{18/13}\mathcal Q^{4/13}.         \tag{19}
$$
For the upper bound the diagonal costs $O(\mathcal Q)$.
Use Hölder with weights $2/13,11/13$ on
$g_{xu}^2 C_x C_u$ off the diagonal, followed by
$\overline{C^{13/11}}\le\mathcal B^{9/11}\mathcal Q^{2/11}$.
This bound makes explicit which off-diagonal entries can
support concentration of the two row statistics.

## 5. Arithmetic calculation

### 5.1. Exact intersections

Use the [original inner box and signed test](PRIVATE_ROW.md#71-the-original-signed-test).
Take all active primitive $(m,n)$ with $1\le m,n\le\lfloor K^2/8\rfloor$,
$(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and the full denominator,
sign and direction law. The large test uses $|A_i|>K^{1/18}$
on the full clean anchor, with no product cutoff.

The [exact archive](checks/anchor_pin.csv) adds both orderings
of (1). In this table the anchor side owns the shared row
as its anchor, while the pinned side uses it as a private
row. Entries are $10^9$ times the archived values, which
already include the factor 256. The last column takes the
absolute value **after** summing with signs at each fixed
sample, shared row and large status.

| $K$ | $p$ | Vectors | Neither | Anchor only | Pinned only | Both | Signed total | Absolute after grouping |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 1297 | 11 | −3.096159 | −2.075029 | −2.276096 | 8.750493 | 1.303209 | 1747.44044 |
| 7 | 2437 | 22 | −0.657085 | −1.753657 | 1.517902 | 1.269160 | 0.376319 | 2571.54159 |

Both private column assignments and both role orders are
included, testing the 15 slots in each order. For each
unordered nonparallel pair of physical anchors on different
rows and columns, put $n=K-2$. There are two choices of
which anchor row is shared, $\binom n2$ choices for its
private rows and $n-2$ choices for the last private row.
The column count is $\binom n2\binom{n-2}2$. This gives
144 patterns for each of 435 pairs at $K=6$ and 1800 for
each of 861 pairs at $K=7$. The reversal of each whole
ordered pair is included by inversion symmetry of $F$.

### 5.2. The product and the sample conditions

The [product archive](checks/anchor_pin_product.csv) evaluates
(4) with the same signed test. The next columns successively
impose the large clean anchor, large free rectangle, lower
edge cutoff and upper edge cutoff of (18). They omit the
sample and row energy tests so the individual restrictions
can be seen. Units are the same as in the first table.

| $K$ | Product | Anchor | Rectangle | Lower edge | Both edge cuts |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 335.613528 | 464.055559 | 436.642782 | 381.724075 | 105.491483 |
| 7 | 2.623436 | 0.721383 | 2.625769 | 3.160691 | −19.744114 |

The product is a poor numerical approximation at these sizes.
For example at $K=6$ disjointness uses every column. The
error in (4) is asymptotic and absolute. It offers no small
relative error for these signed totals.

The [cycle archive](checks/anchor_pin_cycles.csv) uses the
added ones of Section 2, including on excluded grids. There
is no factor 256 or rescaling by $10^9$ here. The last
column is the maximum over samples.

| $K$ | $\mathbb E\mathcal A$ | $\mathbb E\mathcal B$ | $\mathbb E\mathcal Q$ | $\mathbb E(\mathcal A\mathcal B)$ | $\mathbb E\mathcal B^{3/2}$ | Max $\mathcal B$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1.050273 | 1.159813 | 1.361668 | 1.219690 | 1.251473 | 1.619728 |
| 6 | 1.037560 | 1.115094 | 1.248763 | 1.157499 | 1.178283 | 1.421804 |
| 7 | 1.040410 | 1.121213 | 1.260560 | 1.166870 | 1.187700 | 1.299058 |
| 8 | 1.043799 | 1.128704 | 1.276357 | 1.178407 | 1.199483 | 1.259131 |
| 9 | 1.040412 | 1.116791 | 1.248605 | 1.162084 | 1.180405 | 1.240916 |
| 10 | 1.038464 | 1.109694 | 1.232338 | 1.152487 | 1.169106 | 1.207482 |

No sample reaches even the lower cutoff on $\mathcal B$
in (17). The small inner box gives an overall factor
$2\#\{b\}/K^4$ on the mean over matrices. The added ones
also make the alignment ratio
$\overline{C\sqrt D}/\sqrt{\mathcal Q\mathcal A}$ close
to one here. These sizes provide no evidence about the
tail in (16).

### 5.3. Reproduction and formal scope

Run from the Lean directory. Each calculation prints CSV.
The first command takes the longest and defaults to $K=6$
when the argument is omitted.

~~~text
python -B checks/anchor_pin.py 7
python -B checks/anchor_pin_product.py 7
python -B checks/anchor_pin_cycles.py 10
python -B -m unittest discover -s checks -p "test_*.py"
lake build
~~~

The [tests](checks/test_anchor_pin.py) check set intersections,
the signed contraction against direct ordered clean shapes,
the product factors against explicit rectangle sums, and
the rooted cycle and positive quadratic form against matrix
calculations. They regenerate the two $K=6$ signed calculations
and the $K=5$ cycle statistics, and compare the sample mean
and maximum of $\mathcal B$ with the
[earlier archive](checks/private_row_gram.csv).

[MixedAnchorPin.lean](BitstringSieve/MixedAnchorPin.lean)
checks the strip identity, centered expansion, telescope,
positive quadratic form and its Cauchy bound, the off-diagonal
factorization, the row cutoff and exponent arithmetic.
The trace estimates, counting, analytic inequalities and
asymptotic conclusions are outside Lean.

## 6. Removing pairs with short relations

There is a further reduction of the sufficient mixed moment
in (16). It concerns pairs of **matrices** inside that moment.
It does not impose a new restriction on the original weight $W$.

For an index $a=(b,j)$ write
$U_a=\operatorname{tr}G_a^2/K$, $V_a^{(3)}=\operatorname{tr}G_a^3/K$
and $(S_a,T_a)=(s(b),j(b))$. Clear one fixed common denominator
from the forms so that both slope coordinates are integers
of size $O(K^2)$. This scaling in the slope tests leaves all
ratios and linear relations unchanged. For $r\in\mathbb F_p^\times$
write $h(r)$ for the least $\max(|n|,|m|)$ with $r=n/m\bmod p$
and $p\nmid m$. Set $\rho_a=T_a/S_a$.

Let $\mathcal G$ consist of ordered pairs $a,a'$ satisfying
all the following.

1. Both $h(\rho_a),h(\rho_{a'})>K^{1.88}$, and
   $h(\rho_a/\rho_{a'}),h(\rho_a\rho_{a'})>K^{1.96}$.
2. Every ratio of a coordinate of $(S_a,T_a)$ to a coordinate
   of $(S_{a'},T_{a'})$ has height greater than $K^{1.92}$.
3. No nonzero integer quadruple of maximum norm at most
   $K^{0.64}$ annihilates $(S_a,T_a,S_{a'},T_{a'})$ modulo $p$.

For every sample event $E$ and every $\epsilon>0$,
$$
 \boxed{\mathbb E\mathbf1_E\mathcal A\mathcal B
 = K^{-8}\mathbb E\mathbf1_E
       \sum_{(a,a')\in\mathcal G} U_a V_{a'}^{(3)}
         +O_\epsilon(K^{14/75+\epsilon}).}                     \tag{20}
$$
In particular proportional slope pairs and exact cross
coincidences have already been handled at this precision.
The error exponent is $1/75$ below $1/5$.

### 6.1. A weighted count

The constant and linear terms from the added ones cost
$O(1)$ in expectation. For a relation between the two index
sets with maximum left and right degrees $K^4\alpha$ and
$K^4\beta$, Hölder on the relation and the sample gives
$$
 K^{-8}\mathbb E\sum_{a\sim a'} U_a V_{a'}^{(3)}
 \le
 \left(\alpha K^{-4}\mathbb E\sum_a U_a^3\right)^{1/3}
 \left(\beta K^{-4}\mathbb E\sum_{a'}(V_{a'}^{(3)})^{3/2}\right)^{2/3}
 \ll \alpha^{1/3}\beta^{2/3}K^{4/15}.                            \tag{21}
$$
Here we use the single-matrix estimates underlying (5),
interpolating the first and second moments of the trace
of the cube. All terms are nonnegative, so any sample
restriction can be dropped for this estimate.

Each value of $\rho_a$ has bounded multiplicity by the
[primitive lift count](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
There are $O(H^2)$ residues of height at most $H$. An
individual failure of the first height test therefore
selects $O(K^{3.76})$ indices on one side. Even in the
weaker position in (21) this saves $K^{0.24/3}$.
For a fixed vertex either test involving both $\rho$ values
has degree $O(K^{3.92})$ in each direction, saving $K^{0.08}$.

For the coordinate ratios fix a nonzero coordinate $N$
on one side. A ratio with the other coordinate $N'$ of
height at most $H=K^{1.92}$ lifts to an ordinary rational
equality, since the cross products have size $O(K^2H)=o(p)$.
Write $N'/N=n/m$ in lowest terms with $m>0$. Then $m$
divides $N$, leaving $O_\epsilon(H K^\epsilon)$ possibilities
for $N'$. Here the elementary divisor bound follows by
absorbing $a+1$ into $q^{a\epsilon/2}$ at each prime power
$q^a$ except for finitely many small primes, each costing a
bounded factor. A fixed coordinate leaves $O(K^2)$ vectors
by one linear equation. The resulting degree in either
direction is $O_\epsilon(K^{3.92+\epsilon})$.

### 6.2. Four coefficients

Put $H=K^{0.64}$. A modular relation of this size again
lifts to an integer equality. A relation supported on one
side alone has already been counted by the individual
height test. Fix the left index and both coefficients on
its side, in $O(H^2)$ choices of coefficients. Write the
nonzero right coefficient pair as $d_0(m,n)$ with $d_0>0$
and $(m,n)$ primitive. For $L=\max(|m|,|n|)$ there are
$O(L)$ primitive pairs and $O(H/L)$ choices of $d_0$.

For each choice the right slope pair lies on an integer
line $mS_{a'}+nT_{a'}=\mathrm{constant}$ with consecutive
integer solutions spaced by $L$ in maximum norm. There
are $O(1+K^2/L)$ solutions in the box. Each lifts to at
most one vector per role by independence of the forms.
The degree is therefore
$$
 \ll H^2\sum_{L\le H} L(H/L)(1+K^2/L)
 \ll K^2H^3\log(2H)\ll K^{3.92}\log(2K).
$$
The same count holds in reverse. Equation (21) now gives
(20) since $4/15-0.08=14/75$.

## 7. Next question

I would pursue the mixed moment on $\mathcal G$ restricted
to (17). Expanding the traces leaves a four-cycle and a
six-cycle using the same direction and denominator scale.
The remaining slope quadruples have no short linear relation.
The question is whether this separation gives a saving
strictly greater than $1/15$ over the unrestricted Hölder
estimate in (21). That would close this overlap by (15)
without requiring cancellation from the height test.

The [mixed-moment estimate](SLOPE_SQUARES.md#1-the-mixed-moment)
now supplies this saving on all slope pairs. Positivity
allows enlargement before the four-cycle expansion.
