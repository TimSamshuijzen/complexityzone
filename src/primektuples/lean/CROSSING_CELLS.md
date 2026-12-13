# Two anchors and the cells they share

For anchors in different rows and columns the two sets of
sides intersect in exactly two cells. The
[previous question](ANCHOR_TAILS.md#71-next-question) asks
whether these crossings can explain a large contribution
from two exceptional anchored sums on the same sample.

There are three different comparisons.

* **Side energies.** For the same vector with two different
  private forms, deleting the crossings reduces the mean
  product of the centered side sums by $2/K^2+O(K^{-3})$.
  With the same private form on both sides the change is
  $6/K^2+O(K^{-3})$. At $K=8$ the first product times $K^2$
  goes from $1.93475$ to $-0.01058$ in the full inner box.
* **Products of shapes.** Expand the two anchors and keep
  pairs of shapes that both use a crossing. Their signed sum
  costs $O(K^{-7/24})$. The same bound holds for pairs
  sharing **any physical cell** when the anchor cells differ.
  Both bounds allow an arbitrary bounded weight depending
  on the sample and both anchors,
  including the large-value tests from the previous note.
  The absolute value can be taken separately at each anchor
  pair **after** the restricted shape sum.
* **Absolute tail with a substantial correction.** Here the
  absolute values come earlier. One can delete both
  crossings from both sides of a sufficient positive
  estimate, with a threshold adjustment and an error
  $O(K^{-5/36})$. The resulting positive estimate remains
  open.

These are asymptotic arguments for review, using the earlier
trace and moment estimates. They concern the auxiliary
gap-two problem. They do not prove decay of the whole signed
sum or the Hardy–Littlewood conjecture.

## 1. The two comparisons on shapes

Use the [gap-two sample law](DIRECTION_LAGS.md#1-the-probability-law-and-the-estimate)
and the [single-anchor notation](ANCHOR_TAILS.md#1-cutting-the-two-rectangles-apart).
Here $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$I=[K,2K)\cap\mathbb Z$, $G=\mathbb F_p^\times$. The coprime
$d,e\in(K^2,2K^2]$ are uniform subject to $(de,1080p)=1$,
$\sigma$ is a uniform sign, $\gamma=2\sigma g_0/(1080e^3)$
with $g_0$ fixed and $\tau$ is uniform on $(e/d)G^2$ given
the denominators. Use the **same** sample $\omega=(\gamma,\tau)$
at both anchors. Use zero on grids where the labels
$L_\tau(v,w)=\tau(w-\tau v)$ are not distinct and nonzero.
Keep the original probability denominator.

A vector $b$ belongs to the prescribed subset of the primitive
box of height $O(K^2)$. The three fixed rational linear forms
$s,t,r$ are pairwise independent. Write their values at $b$
by the same letters. Restrict to nonzero distinct values.
For $a\in I^2$ write $g_j(a)=f(\gamma j L_\tau(a))$, where
$f$ is the real normalized rank-two Kloosterman trace.
For $i=(b,z)$ with $z=(x,y)$ a shape has private corners
$c_1=(X_1,Y_1),c_2=(X_2,Y_2)$ with distinct row triple
$x,X_1,X_2$ and distinct column triple $y,Y_1,Y_2$. Put
$$
 R_z(X,Y)=\{x,X\}\times\{y,Y\},\qquad
 T_{j,i}(X,Y)=\prod_{a\in R_z(X,Y)} g_s(a)g_j(a).
$$
A shape $P$ occupies seven physical cells
$C(P)=R_z(c_1)\cup R_z(c_2)$. Its weight $w_i(P)$ is
$T_{t,i}(c_1)T_{r,i}(c_2)$ if the 15 labelled slots are clean,
and zero otherwise. The two $s$ inputs at $z$ count as a
single slot in this check. Set
$$
 A_i=K^{-2}\sum_P w_i(P),\qquad
 J_{ii'}(\mathcal U)=K^{-4}\sum_{P,P'} w_i(P)w_{i'}(P')
                               \mathbf1_{\mathcal U(P,P')}.       \tag{1}
$$
In particular $J_{ii'}(\mathrm{all})=A_i A_{i'}$. A shared
physical cell means the same grid coordinates, irrespective
of scalar values or trace inputs. Cleanliness is checked
separately within each shape.

Use $\langle\cdot\rangle$ for $\mathbb E_\omega K^{-12}$
times the sum over $b,z,b',z'$. Restrictions on this sum have
zero weight outside their set, without renormalization.
An anchor pair is nonparallel if $xy'\ne x'y$. Write
$\mathcal H$ for the event $C(P)\cap C(P')\ne\varnothing$.
When $x\ne x'$ and $y\ne y'$ put
$$
             D=\{(x,y'),(x',y)\},\qquad
 \mathcal X=\{C(P)\cap C(P')\cap D\ne\varnothing\}.
$$
Set $\mathcal X$ empty on common lines. Then
$$
\boxed{\begin{aligned}
 \langle |J_{ii'}(\mathcal X)|\rangle &\ll K^{-7/24},\\
 \langle \mathbf1_{xy'\ne x'y}|J_{ii'}(\mathcal H)|\rangle
                                         &\ll K^{-7/24}.
\end{aligned}}                                                     \tag{2}
$$
The second bound actually holds for $z\ne z'$.
The first requires **both** shapes to use the same crossing.
Deleting every shape that touches either crossing would be a
larger change. Section 5 treats that change for the correction
problem.

In [equation (14) of the anchor note](ANCHOR_TAILS.md#5-returning-to-the-signed-sum)
let $\mathcal E$ be the retained event there, including
$|A_i A_{i'}|>K^{17/90}$. With the same test $F$, first
scalars $\ell_b$ and fractional linear map $M$, (2) gives
$$
 \Delta(F)=
 \left\langle \mathbf1_{xy'\ne x'y}\mathbf1_{\mathcal E}
 F((\ell_{b'}/\ell_b)M(\tau))\,J_{ii'}(\mathcal H^c)\right\rangle
                 +O(K^{-1/144+o(1)}).                            \tag{3}
$$
The event $\mathcal E$ still uses the original anchors.
Equation (3) localizes the remaining signed problem to
pairs of shapes occupying 14 distinct cells.

## 2. What the crossings contribute to side energies

For this section use **uniform ordered cells** with $x\ne x'$
and $y\ne y'$, including parallel cells. Fix $b,b'$,
$d,e,\sigma$ and take $j\in\{t,r\}$ on the first vector and
$k\in\{t',r'\}$ on the second. Let
$$
 B_z=\{(x,Y):Y\ne y\}\cup\{(X,y):X\ne x\},\qquad
 w(a)=g_s(a)^2g_j(a)^2-1,\qquad
 T(z)=K^{-1}\sum_{a\in B_z} w(a).
$$
Use $w'$ and $T'(z')$ for the other scalar pair. On excluded
grids set these fields equal to zero. This is the side
statistic $S_j$ of [the energy calculation](ANCHOR_TAILS.md#32-locating-the-fluctuations-on-two-lines)
minus the admissibility indicator. Centering here subtracts
the independent trace mean, with no fitting to the sample.
A superscript $\circ$ removes $D$ from both side sets, with
unchanged normalization.

Put $\nu=|\{s,j\}\cap\{s',k\}|$ in the field. Then
$$
 \boxed{K^2\mathbb E_{z,z',\tau}
       \big(T(z)T'(z')-T^\circ(z)T'^\circ(z')\big)
                 =2(2^\nu-1)+O(K^{-1}).}                        \tag{4}
$$
The difference after multiplying by $K^2$ consists of the
ordered cell pairs in $B_z\times B_{z'}$ with at least one
member in $D$. There are $O(K)$ such pairs and exactly two
equal-cell pairs. At each equal cell the
[quadratic polynomial moment estimate](ANCHOR_TAILS.md#21-the-trace-input)
gives $2^\nu-1+O(K^{-2})$. Each shared scalar contributes
one fourth moment equal to 2, and each other scalar one
second moment equal to 1.

For unequal cells the same estimate gives $O(K^{-2})$
unless two inputs agree as polynomials in $\tau$. For
example, compare $(x,y')$ to the other anchor's side.
On column $y'$ equality would force equal scalars and
equal cells. On row $x'$ it would require
$\alpha x=\beta x'$ for prescribed nonzero scalar values
and then $\alpha y'=\beta Y'$ fixes the other column.
The row relation holds for only $O(K^{-1})$ of the ordered
row pairs. The other configurations interchange coordinates
or anchors. Thus the **average number** of unequal-cell
exceptions is $O(K^{-1})$ and boundedness suffices for
those. This proves (4). For ordinary vectors in the
[single-vector sense](CUBIC_LINES.md#3-fixing-one-or-more-cell-positions)
with $b=b'$, there are no such exceptions even at fixed
separate anchors.

The sum left after deletion has $O(K^2)$ terms. The
singleton or centered moment estimate alone permits an
error of order one after scaling by $K^2$. Formula (4)
therefore identifies the change, leaving the size of the
residual as a separate question.

### 2.1. Computing the change without looping over anchor pairs

Let $n=K-1$. On the cell space let $B$ be the adjacency
matrix of the sides and $P$ the adjacency matrix for pairs
with separate rows and columns. For fixed fields $w,w'$ the
scaled before and removed numerators, with denominator
$K^2 n^2$ for the number of ordered anchor pairs, are
$$
 \langle Bw,P Bw'\rangle_{\rm dot},\qquad
 2n\langle Bw,Bw'\rangle_{\rm dot}
 -2n^2\langle w,w'\rangle_{\rm dot}
 -2\langle w,Pw'\rangle_{\rm dot}.                               \tag{5}
$$
For each fixed $z$ every side cell occurs in $D$ exactly
$n$ times as $z'$ varies. Each individual crossing has
$n^2$ possible partners, and ordered pairs of different
crossings run through all ordered separate cells in both
orders. Expanding the change gives (5).
On constants, the sum of the mean-zero row and column
spaces, and the space with all line sums zero, the eigenvalues
of $B$ are $2n,n-1,-2$ respectively. Those of $P$ are
$n^2,-n,1$ because $P=\mathbf1\mathbf1^\top-I-B$. These
identities give the [three projections](checks/crossing_sides.py)
used below.

## 3. The cost of prescribing private coordinates

In this section $\|\cdot\|_q$ uses
$K^{-6}\mathbb E_\omega\sum_{b,z}$ for one anchor. Extra
free cell or vector variables can be averaged with the
corresponding counting weights $K^{-2}$ or $K^{-4}$.
All these measures have bounded mass. For a list of $h$
distinct coordinates among $X_1,Y_1,X_2,Y_2$ with prescribed
values, let $A_i[h]$ be (1) restricted to those prescriptions
in the single-anchor sum. Use zero for invalid assignments.
The choice of prescribed positions is fixed. Their values
may depend on the two physical anchors or on additional
coordinate indices fixed before averaging, independently of
vectors and sample.

Here is the bound used to count coincidences.
$$
\begin{array}{c|ccccc}
 h &0&1&2&3&4\\ \hline
 \|A_i[h]\|_2\ \ll & K^{17/24} & K^{-7/48} & K^{-1}
                  & K^{-3/2} & K^{-2}
\end{array}                                                       \tag{6}
$$
For $h=0$ this is the
[averaged second moment](DIRECTION_LAGS.md#21-a-first-absolute-moment)
after rescaling by $K^2$. The gain at $h=1$ will matter even
for two anchors in completely different rows and columns.

### 3.1. Cleanliness errors and the bounds with at least two pins

For an unrestricted list of $O(K^{4-h})$ ordered corner
pairs through $z$, the absolute cost of internal cleanliness
in $K^{-2}$ normalization has bounds
$$
 \sup_b |\mathrm{error}|\ll K^{2-h},\qquad
 K^{-4}\sum_b |\mathrm{error}|\ll K^{-2-h}.                     \tag{7}
$$
In this statement a collision means an equality between
slots of **different** forms. The count also works for lists
of overlapping rectangles when checking each rectangle
separately. For each fixed pair of corners, the
[internal collision count](CUBIC_LINES.md#51-collisions-within-one-copy)
gives $O(1)$ primitive vectors per comparison on an admissible
grid. Equal forms at different cells cannot collide. This
proves (7) pointwise in the sample and anchor cells.
Multiplying the two bounds and taking a square root gives
an $L^2$ norm of $O(K^{-h})$.

For $h\ge2$ first ignore the internal mask. For ordinary
vectors two distinct ordered corner pairs have a singleton
polynomial in the $t$ or $r$ rectangle, by the
[fixed-position argument](CUBIC_LINES.md#3-fixing-one-or-more-cell-positions).
The same reasoning allows extra overlaps of the two rectangles
inside an ordered pair. For any chosen list of $m$ distinct
ordered pairs independent of the direction, the squared
norm, after $K^{-2}$ normalization, is bounded by
$$
                \ll K^{-4}(m+K^{-2}m^2).                       \tag{8}
$$
Here $m$ may be a uniform upper bound. The $O(K^2)$
exceptional vectors among $O(K^4)$ possible vectors cost
at most the second term by boundedness. For $m\ll K^{4-h}$
and $h\ge2$ this gives $O(K^{-h})$ for the squared norm.
Together with (7) this proves the last three columns of (6).

### 3.2. One prescribed row or column

For the unmasked single rectangle, write
$$
 V_{j,i}=K^{-1}\sum_{X\ne x,\,Y\ne y}T_{j,i}(X,Y),\qquad
 P_{j,i}(u)=K^{-1}\sum_{Y\ne y}T_{j,i}(u,Y)
$$
for $u\ne x$, and use the transpose for a prescribed
column. Retain the activity and grid masks. We need
$$
 \|V_j\|_2\ll1,\qquad \|V_j\|_6^6\ll K^{17/6},\qquad
 \|V_j\|_4\ll K^{17/48},\qquad
 \|P_j(u)\|_4\ll K^{-1/2}.                                     \tag{9}
$$
The first bound is the
[one-rectangle square](DIRECTION_LAGS.md#21-a-first-absolute-moment).
For the second, $V_j$ is $K$ times the rectangle average
in the [short-denominator transfer](COMMON_HEIGHTS.md#4-using-the-short-denominator).
That bound for the sampled sixth moment gives
$K^6 K^{-19/6}=K^{17/6}$. This step needs the original
average over the denominators. Cauchy between degrees two
and six yields the fourth norm in (9).

For the last bound, at an ordinary vector, any column
occurring just once in a fourth power gives a singleton
at its opposite corner. There are $O(K^2)$ quadruples with
no column occurring once. The $O(K^4)$ others cost $O(K^{-2})$
per tuple in the direction mean. Divide by $K^4$.
The exceptional vectors cost $O(K^{-2})$ in the fourth
moment since $P_j(u)$ is bounded pointwise. This is uniform
in the prescribed coordinate.

If $X_1=u$ is prescribed, first use the product $P_t(u)V_r$.
The $O(K^2)$ pairs sharing a private row or a private column
have $L^2$ norm $O(K^{-1})$ in aggregate by (8). Restoring
cleanliness costs $O(K^{-1})$ by (7). Thus
$$
       \|A_i[1]\|_2\ll K^{-1/2} K^{17/48}+K^{-1}
                              \ll K^{-7/48}.                   \tag{10}
$$
The other three prescriptions have the same proof.

### 3.3. The two crossings

For separate anchor lines, membership of $(x',y)$ in $C(P)$
requires $X_1=x'$ or $X_2=x'$, mutually exclusive. In the
second shape it requires $Y'_1=y$ or $Y'_2=y$. The other
crossing interchanges the roles. The signed sum for a fixed
common crossing therefore factors into two sums with one
prescription each. Cauchy with (10) gives $O(K^{-7/24})$
in mean absolute value. To count the union subtract the
pairs using both crossings. They have two prescriptions on
each side and cost $O(K^{-2})$ by (6). This proves the
first bound in (2).

## 4. Every other physical intersection

Apply inclusion-exclusion to the 49 cell comparisons between
the two labelled seven-cell shapes. A term prescribes a
nonempty set of comparisons. It need not exclude additional
coincidences. In each shape the three row coordinates are
distinct and so are the three columns. Hence a consistent
term prescribes a partial matching between the two row
triples and another between the column triples. Repeated
coordinate equalities are counted once. There are only
boundedly many patterns independent of $K$.

### 4.1. Matches involving an anchor coordinate

Let $a$ be the number of private coordinates of the first
shape equated to an anchor coordinate of the second, and $b_0$
the reverse count. Let $m$ be the number of private-to-private
coordinate matches. Write $d_0=1$ if the two distinct
anchors have a common row or column and $0$ otherwise.
This counts the available anchor equality even if the
term does not use it. Necessarily $a+b_0+m+d_0\ge2$, since
a cell match requires both a row and a column.

Sum first over the $O(K^m)$ possible values of the tied
private coordinates. For each assignment the two remaining
shape sums factor, with $a+m$ and $b_0+m$ prescriptions.
All norm bounds in (6) continue to hold under the **average**
over cell pairs with a common line. Indeed, after paying
$O(K^{-1})$ for that relation, each marginal is dominated
by a constant times uniform cell measure, and (9) is uniform
in the extra prescriptions for the strip factor. One may
separate the common-row and common-column cases.

In units of $1/48$ put $\lambda(0)=34,\lambda(1)=17$ and
$\lambda(h)=0$ for $h\ge2$. The exponent from (6) is
$-h/2+\lambda(h)/48$. After Cauchy and summing the tied
values, the cost exponent in the same units is at most
$$
         -24(a+b_0)+\lambda(a+m)+\lambda(b_0+m)-48d_0.           \tag{11}
$$
If $a+b_0+d_0>0$ the bound is at most $-14$ except for
$$
                   a+b_0=1,\quad m=1,\quad d_0=0.              \tag{12}
$$
Indeed, for $d_0=1$ the worst cost has a single private
match and no anchor prescription. For $d_0=0$ and at least
two pins the losses sum to at most 34. With one pin, at
least two private matches remove both losses. In (12)
there is just one matched cell, a private corner on one
side and a side cell on the other. We sum that case below.

### 4.2. A common private corner

If $a=b_0=d_0=0$, a matched cell has to be a private
corner on **both** sides. Only two cells in either shape
have two private coordinates. Thus the comparison prescribes
one or two common private corners. For one common corner,
taking absolute values separately at its $O(K^2)$ possible
positions would lose the saving in (6).

Fix the two rectangle roles $j,k$ using that corner.
Take $\mathcal C=(I\setminus\{x,x'\})\times(I\setminus\{y,y'\})$
and put
$$
               S_{jk}=K^{-2}\sum_{c\in\mathcal C}
                         T_{j,i}(c)T_{k,i'}(c).
$$
We have
$$
                         \|S_{jk}\|_2\ll K^{-1}.                \tag{13}
$$
The norm here averages both vectors, both cells and the
sample. Pairs for which the sets $\{s,j\}$ and $\{s',k\}$
share a scalar cost $O(K^{-2})$ in the square. For each
first vector and each comparison, there are $O(K^2)$
possible second vectors solving one fixed linear equation
in the short box. Use boundedness for these pairs.

Otherwise, in expanding the square nominate the $s$ slot
at $c=(X,Y)$ in its first rectangle. It cannot equal
another slot at $c$ as a polynomial, since the four scalar
values are distinct. It cannot equal a slot at an anchor
or side in **either** copy unless
$$
 sX\in\{\alpha x,\alpha x':\alpha\in\{s,j,s',k\}\}
 \quad\text{or}\quad
 sY\in\{\alpha y,\alpha y':\alpha\in\{s,j,s',k\}\}.
$$
There are $O(K)$ exceptional corners in this union of lines.
For any other $c$, a match requires the opposite corner
of the other copy, which has only $O(1)$ possible positions
by the two coefficients. Apply the same reasoning with
the copies exchanged. At most $O(K^2)$ ordered pairs
avoid the singleton test, including the case of two
exceptional corners. The remaining $O(K^4)$ terms cost
$O(K^{-2})$ each by the quadratic trace estimate with 32
factors. This proves (13).

For clarity about the masks, at a fixed common corner each
side in (1) has $h=2$. Replacing both clean weights by
their unmasked counterparts costs $O(K^{-2}K^{-1})$ per
position by (7), (6), (8) and Cauchy. Summed over the
positions this is $O(K^{-1})$. For an unmasked shape the
other rectangle can have any private corner except on the
row or column of $c$. Write $V,V'$ for those two full
sums in (9), and $D_c,D'_c$ for their deleted strips
with the intersection counted once. The contribution is
exactly
$$
 K^{-2}\sum_{c\in\mathcal C} T_{j,i}(c)T_{k,i'}(c)
                             (V-D_c)(V'-D'_c).                 \tag{14}
$$
Terms containing a deleted strip cost $O(K^{-1/2})$ after
summing positions by (9) and Cauchy. The remaining term
is $S_{jk} V V'$, whose first absolute moment is at most
$$
              \|S_{jk}\|_2\|V\|_4\|V'\|_4
                  \ll K^{-1+17/24}=K^{-7/24}.                 \tag{15}
$$

### 4.3. Two common private corners

Now both shapes have $h=4$ once the positions are fixed.
The same removal of cleanliness costs $O(K^4 K^{-4}K^{-2})$
by (7) and (6). With the masks removed, the two positions
sum independently except that they must be on different
rows and columns. Restoring those excluded pairs costs
$O(K^3 K^{-4})$ by boundedness. The independent sum factors
as the product of two quantities in (13), with the prescribed
rectangle roles, so costs $O(K^{-2})$ by Cauchy.

### 4.4. A private corner on the other shape's side

In (12), interchange the shapes or transpose the grid as
needed. The matched cell is $(X,y')$ in the first rectangle
of the comparison, and the other rectangle uses it on its
side with private corner $(X,Y')$. Here $X\ne x,x'$ and
$Y'\ne y'$. No other equality is imposed. Once $X$ is
specified we have $h=2$ on the first side and $h=1$ on the
second. Removing both cleanliness masks costs in total
$$
              \ll K(K^{-2}K^{-7/48}+K^{-1}K^{-1})\ll K^{-1}
$$
by (6)–(7), since (10) holds also before enforcing cleanliness.

Use (14) with the two factors $T_{j,i}(X,y')$ and
$T_{k,i'}(X,Y')$, summing over $X,Y'$ and deleting strips
through the respective private corners in the two other
rectangles. The deleted strips again cost $O(K^{-1/2})$.
The key is to retain the sum over $X$ inside
$$
           K^{-2}\sum_{X,Y'} T_{j,i}(X,y') T_{k,i'}(X,Y').
$$
This has the same $O(K^{-1})$ second norm as in (13).
Nominate the $s'$ polynomial at $(X,Y')$. Except for $O(K)$
positions on a bounded number of lines, it cannot match
a polynomial at any cell with row $x,x'$ or column $y,y'$.
All cells of the first rectangle have this property, in
both copies of the square. In its own rectangle the other
scalar at the private corner is different. Thus outside
the exceptional lines a match requires the private corner
of the other copy of the second rectangle. The same count
as in (13) applies. In particular it works here even for
vectors sharing a scalar. Applying (15) proves the desired
$O(K^{-7/24})$ bound in this last case. This finishes (2).

## 5. Removing both crossings from the correction problem

The [positive target at two large anchors](ANCHOR_TAILS.md#71-next-question)
takes absolute values of individual anchored sums. Restrict
the brackets in this section to separate, nonparallel cells.
Let $R=K^{1/18}$ and $L=K^{1/144}$. To avoid ambiguity about
cancellation between the two errors, write
$$
 M_i=|W_i O_i|+|W_i C_{*,i}|
$$
with the [overlap and cross-collision sums](ANCHOR_TAILS.md#1-cutting-the-two-rectangles-apart).
Here $W_i=g_s(z)^2g_t(z)g_r(z)$, $W_i O_i$ is the signed
sum over pairs of internally clean rectangles sharing a private
row or column, and $W_i C_{*,i}$ is the signed sum failing the
extra cross checks on disjoint private rows and columns. Both
use $K^{-2}$ normalization. Now delete **every** shape touching
$D$ at either crossing from each sum individually. Write
$A_i^\circ,M_i^\circ$ for these versions. They depend on
the other cell but use no traces there or at either crossing.
The original test of grid admissibility stays in place.

Then
$$
 \|A_i-A_i^\circ\|_2\ll K^{-7/48},\qquad
 \|M_i-M_i^\circ\|_2\ll K^{-1},\qquad
 \|M_i^\circ\|_2\ll1.                                            \tag{16}
$$
The first bound follows from (6) by the union of the four
private-coordinate prescriptions, with intersections included.
For $W_i O_i$ there are only $O(K^2)$ ordered pairs sharing
a private line and meeting a crossing. First use (8), then
restore internal cleanliness by (7). For $W_i C_{*,i}$ the
difference uses $O(K^3)$ possible pairs and requires a
collision of different scalar values. Apply (7) directly
with $h=1$. The reverse triangle inequality now proves the
second assertion. For the third use the
[bounded correction moments](ANCHOR_TAILS.md#2-uniform-bounds-for-the-strips-and-corrections)
and the second assertion.

Write $H_t(a)=a\mathbf1_{a>t}$ for $a\ge0$. The target of
the earlier note equals the left hand side below.
$$
\begin{aligned}
 &\left\langle |A_i|\mathbf1_{R<|A_i|\le L M_i}
                         H_R(|A_{i'}|)\right\rangle\\
 &\quad\le 4L\left\langle H_{R/(2L)}(M_i^\circ)
                          H_{R/2}(|A_{i'}^\circ|)\right\rangle
                         +O(K^{-5/36}).                           \tag{17}
\end{aligned}
$$
Indeed, the first factor on the left is at most
$L H_{R/L}(M_i)$. For nonnegative $a,b$ use
$H_t(a)\le2H_{t/2}(b)+2|a-b|$. Move the first threshold,
then the second on the remaining main term. By (6), (16)
and Cauchy the total error is
$$
        \ll L(K^{-1}K^{17/24}+K^{-7/48})\ll K^{-5/36}.
$$
The right hand side of (17) still uses one common sample.
The two deleted sums may depend on many of the same field
values. No independence has been used or deduced.

## 6. Numerical checks

Use the original inner box $1\le m,n\le\lfloor K^2/8\rfloor$,
$(m,n)=1$, $(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and the active
vectors and sample weights of the
[previous calculation](ANCHOR_TAILS.md#6-what-the-finite-distribution-shows).
No conditioning on grid admissibility is made.

### 6.1. The side products

The [side table](checks/crossing_sides.csv) reports (4),
using **all** ordered cell pairs on separate lines. The
first two comparisons average over one active vector. The
third averages over ordered distinct active vectors.
All three product columns include the factor $K^2$.
The model is the average of $2(2^\nu-1)$, with the actual
scalar equalities in each box.

| $K$ | $p$ | Vectors | Pair | Before | Removed | After | Model removed |
| ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 5 | 631 | 7 | Same, $t,t$ | 5.32662 | 5.46604 | −0.13942 | 6 |
| 6 | 1297 | 11 | Same, $t,t$ | 5.40474 | 5.51275 | −0.10800 | 6 |
| 8 | 4099 | 41 | Same, $t,t$ | 5.68715 | 5.77924 | −0.09209 | 6 |
| 5 | 631 | 7 | Same, $t,r$ | 1.68762 | 1.70673 | −0.01911 | 2 |
| 6 | 1297 | 11 | Same, $t,r$ | 1.88915 | 1.89183 | −0.00268 | 2 |
| 8 | 4099 | 41 | Same, $t,r$ | 1.93475 | 1.94532 | −0.01058 | 2 |
| 5 | 631 | 7 | Distinct, $t,r'$ | 0.65551 | 0.66390 | −0.00839 | 0.76190 |
| 6 | 1297 | 11 | Distinct, $t,r'$ | 0.51399 | 0.50712 | 0.00687 | 0.56364 |
| 8 | 4099 | 41 | Distinct, $t,r'$ | 0.33271 | 0.30035 | 0.03236 | 0.30732 |

The after column is small at these sizes. This observation
concerns centered side products averaged over anchors without
any tail selection. It cannot be transferred directly to
large anchored rectangle sums.

### 6.2. The signed shape products

The [signed table](checks/crossing_cells.csv) uses the
original nonparallel test $F$ with the archive factor of
256, before any product cutoff. The following entries are
in $10^{-9}$ units with that factor. The number of large
anchors uses $|A|>R$ for each original vector and cell.
Crossings are the union $\mathcal X$. Other shared means
$\mathcal H\setminus\mathcal X$, including all physical
overlaps when the anchors have a common line.

| $K$ | Large anchors | Crossings | Other shared | Disjoint | Total |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 0 | 1.040147 | 14.892270 | −27.507368 | −11.574951 |
| 5 | 1 | 190.292603 | −153.005945 | 54.025728 | 91.312387 |
| 5 | 2 | −68.546288 | −1420.206631 | −56.969585 | −1545.722502 |
| 5 | All | 122.786462 | −1558.320303 | −30.451225 | −1465.985066 |
| 6 | 0 | −5.324489 | −1.732728 | 8.184140 | 1.126922 |
| 6 | 1 | −29.000347 | 56.423851 | −11.329410 | 16.094094 |
| 6 | 2 | 151.381740 | −43.558548 | −5.499809 | 102.323382 |
| 6 | All | 117.056904 | 11.132574 | −8.645079 | 119.544398 |

At $K=6$ the disjoint sum has the opposite sign from the
total. At $K=5$ common lines force an overlap because each
shape uses three positions on the common line. Even over
all nonparallel cell pairs only 7.51% of the geometric
shape pairs at $K=5$ and 22.34% at $K=6$ are disjoint,
before scalar and cleanliness tests. Thus (2) should not be
read as a numerical approximation at these sizes.

The [enumeration](checks/crossing_cells.py) folds the two
assignments of $t,r$ to the private corners **after** checking
the 15 inputs in each order. It retains the full seven-cell
set as a bit mask. Disjointness is a matrix of bitwise
intersection tests for each pair of cells. Crossing weights
are computed independently from the two individual incidence
tests and their intersection. The code groups by first scalar
after classifying each anchor. Reversal gives an equal term
since the height band is invariant under inversion. Every
unrestricted total by number of large anchors is checked
against the [previous signed archive](checks/anchor_tails_pairs.csv).
Only the side calculation was run at $K=8$. The dense shape
matrices here are limited to $K\le6$.

### 6.3. Reproduction and formal scope

Run from the Lean directory, preferably with one BLAS thread
per worker. Both scripts print CSV on standard output and
accept an optional maximum $K$.

```text
python -B checks/crossing_sides.py
python -B checks/crossing_cells.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [side tests](checks/test_crossing_sides.py) compare (5)
with direct deletion on arbitrary fields. The
[shape tests](checks/test_crossing_cells.py) enumerate ordered
clean shapes and their seven-cell sets directly at $K=4$,
compare each folded anchor with the original algorithm,
exhaust the coordinate matching cases, verify the tables
and regenerate the $K=5$ split.

[MixedCrossingCells.lean](BitstringSieve/MixedCrossingCells.lean)
proves the intersection description, incidence factorization,
two-event inclusion-exclusion, finite moment interpolation,
one- and two-corner expansions, matching exponent inequality,
threshold comparison, side-product algebra and exponent
arithmetic. The analytic input, counting arguments connecting
the arithmetic family to the inequalities, and decay estimates
are outside Lean.

## 7. The next dependence to isolate

Equation (3) still allows two disjoint shapes to use the
same rows or columns. For example, two private rows can be
equal while all their column positions are different.
Prescribing that row on both sides and summing over its $K$
positions would give $K^{1-7/24}$ from (10). This loses
the saving.

A more specific target is the signed sum with just **one
common private row** and disjoint column triples. After
fixing which rectangle uses that row, one encounters
$$
            \sum_X P_{j,i}(X)P_{k,i'}(X)
$$
multiplied by the two remaining rectangle sums, with exclusions
for overlaps. A direct second moment of this row inner product
has $O(K^6)$ summands before the $K^{-4}$ normalization, so the
$O(K^{-2})$ singleton bound alone gives no decay. The row
correlation tests dependence through a shared coordinate
even when all physical cells are different.

The [one-row calculation](PRIVATE_ROW.md) averages the
anchor columns first. This gives a mean square saving
for the row inner product and isolates the samples still
needed for the weighted estimate.
