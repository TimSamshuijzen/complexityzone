# Multiplicative relations in the disjoint fourfold comparison

Where could the factor three in the [fourfold criterion](NUMERATOR_SUMS.md#4-disjoint-integer-coordinates-across-cubic-orbits)
come from? There are three ways to pair four positions.
One might suspect that exact matches of ratios or products
in those pairings account for the comparison. I get a
power saving for **all such matches**, even in absolute
value at the original phase.

* For the original anchor weight $W=1$, the squared mass
  of the separated list improves from $K^{-19/12+o(1)}$
  to $K^{-129/80+o(1)}$. This crosses the threshold
  $K^{-8/5}$ needed for four factors.
* In both sides of the comparison we may discard every
  quartet of positive fractions that is multiplicatively
  dependent over the rationals. We may also discard short
  relations modulo $p$ up to sign and cubic rotation, even
  with exponents as large as $K^{1/500}$ involving at least
  two positions.
* On the remaining quartets I obtain **one direction** of
  the comparison. The fourfold sum is at most the sum over
  the three pairings plus $o(1)$. The reverse inequality
  would give the desired cancellation. Section 4 describes
  a way to test it using just three of the five possible
  mixtures of orbit occupancies.

These are analytic arguments for review, using the earlier
trace and moment estimates. [Lean](BitstringSieve/MixedFourfoldRelations.lean)
checks finite steps. The gap-two auxiliary sum and the
Hardy–Littlewood conjecture remain open.

## 1. The comparison at the prescribed phase

Use the [sample, anchors and fractions](NUMERATOR_SUMS.md#1-fractions-and-signed-weights)
with $p\asymp K^4$ prime, $p\equiv1\bmod6$,
$\Gamma=\mathbb F_p^\times/\{\pm1\}$, $\zeta$ of order three,
$J=\lfloor\sqrt p/2\rfloor$ and $I=[K,2K)\cap\mathbb Z$.
The two shapes in one mass use the same arithmetic sample.
Use the averaged ratio lists $C_0,C_6,C_{30}$ for all clean
pairs, for six distinct rows and columns, and for those
also having 30 different inputs. In this note $W=1$
unless specified. For each reduced $u_i/v_i$ in the band
$K<\max(u_i,v_i)\le J$ put
$$
 g_i=[u_i/v_i],\qquad
 w_i=\frac{C_{30}(\zeta g_i)+C_{30}(\zeta^2 g_i)-2C_{30}(g_i)}3 .
$$
Keep only orbits with one or two band members. Let $S_1$
and $S_2$ be the respective signed sums, using both scores
of every two-member orbit. The total $S=S_1+S_2$ satisfies
$\Delta(F)=S+O(K^{-1/130+o(1)})$ by
[separation](CUBIC_ROTATIONS.md#5-which-orbits-still-matter).
The $g_i$ are distinct because $2J^2<p$.

Let $E_i$ comprise all integer coordinates of **all band
members** of the orbit of $g_i$. For a quartet of indices,
write $h_{ab}=1$ if $E_{i_a}\cap E_{i_b}$ is empty, zero
otherwise. Define
$$
 P=h_{12}h_{34}+h_{13}h_{24}+h_{14}h_{23},\qquad
 D=\prod_{a<b} h_{ab}.
$$
Write $\sum_4$ for the sum over ordered quartets including
repetitions, with weight $w_{i_1}w_{i_2}w_{i_3}w_{i_4}$.
Thus $\sum_4 D=D_4$ and $\sum_4 P=3D_2^2$ in the earlier
notation. The quantity to make small is
$$
              \Phi=\sum_4(P-D).
$$
The coefficient $P-D$ is 2 on fully disjoint quartets.
It is also 2 if conflicts consist of just one edge or
two opposite edges, since then exactly one pairing fails.
The sign comes from the weights. This sum uses four
independent copies of the arithmetic average.

## 2. A stronger second moment from a row of the Gram matrix

### 2.1. Use the row energy in the fourth power

As in the [rooted moment calculation](ANCHOR_PIN.md#2-a-second-moment-with-a-common-root),
let $N$ be the $K$ by $K$ matrix of products of two
normalized Kloosterman traces at the common slope and
one partner slope. Use the original vector and sample
law, setting $N=0$ on inadmissible grids. Put
$$
 G=NN^{\mathsf T}/K,\qquad d_x=(G^2)_{xx},\qquad
 c_x=(G^3)_{xx},\qquad U=GN .
$$
Use brackets for $K^{-4}$ times the sum over active
primitive vectors and the two roles, with expectation over
the sample and the uniform mean over indicated cell indices.
This is a measure of bounded mass. We need
$$
 \langle d_x^4\rangle\ll K^{3/4},\qquad
 \langle c_x\rangle\ll 1,\qquad
 \langle c_x^2\rangle\ll K^{4/5}.                              \tag{1}
$$
These are the [row fourth moment](ROW_ENERGY_TAIL.md#1-two-positive-moments),
the [six-cycle first moment](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate)
and the [common-root second moment (6)](ANCHOR_PIN.md#2-a-second-moment-with-a-common-root).
In the last bound $c_x$ is squared **before averaging
over vectors or roots**.

Since $|N_{xy}|\le4$, Cauchy in the matrix product and
the identity $UU^{\mathsf T}=KG^3$ give
$$
 |U_{xy}|^2\le16K d_x,\qquad
 K^{-1}\sum_y |U_{xy}|^2=c_x .
$$
Use the maximum in one square and the exact sum in the other.
Two applications of weighted Cauchy give
$$
 \begin{aligned}
 \langle d_xc_x\rangle^4
   &\le \langle c_x\rangle^2\langle c_xd_x^2\rangle^2
    \le \langle c_x\rangle^2\langle c_x^2\rangle\langle d_x^4\rangle,\\
 \langle |U_{xy}|^4\rangle
   &\le16K\langle d_xc_x\rangle
     \ll K^{1+31/80}.                                          \tag{2}
 \end{aligned}
$$
Keeping the fourth moment of $d_x$ here matters. Using
only $\langle d_x^2\rangle\ll1$ would give $K^{1+2/5}$
in the second line, exactly the endpoint without a saving.

### 2.2. Return to the colored anchors

Use the [two colored lists](CUBIC_ROTATIONS.md#21-anchor-estimates-with-fixed-colors)
$b_i,b'_{i'}$ of anchor amplitudes, each with the $K^{-4}$
shape normalization. Here the index $i$ inside the lists
denotes an anchor. We need the following estimate **averaged
over the colors**.
$$
     \mathbb E_{\omega,\mathrm{colors}}\sum_i |b_i|^2
                                      \ll K^{271/80}.           \tag{3}
$$
This suffices since the ratio edges are independent of
the colors. Use the six prescribed colors on each axis
for $C_6$, or separate colorings of the two shapes for
$C_0$. The inverse coloring probabilities are fixed constants.

Indeed, in one rectangle through $(x,y)$, sum over the
private corner and divide by $K$. With both axes restored
the result is $N_{xy}U_{xy}$. Excluding the anchor axes
costs $O(1)$ as this removes at most $2K$ bounded terms.
For the colored rectangle $V^*$ normalize each private
selector by its probability, conditioning on the required
anchor colors. The [fourth norm bound in the colors](ANCHOR_PIN.md#31-exact-colors-and-single-rectangle-errors)
gives
$$
     \|V^*-N_{xy}U_{xy}\|_{L^4(\mathrm{colors})}^2
                        \ll 1+d_x+\widetilde d_y ,
$$
where the tilde uses $N^{\mathsf T}$. To see its applicability,
expand the row and column selectors as one plus a centered
variable. Row coefficients are bounded by a constant times
$|G_{xa}|+K^{-1}$ for private row $a$, by summing the
other coordinate first. Columns have the transposed bound.
For the bilinear part the $O(K^2)$ coefficients are each
$O(1/K)$. Expanding the fourth power of a centered independent
linear sum bounds its fourth norm by a constant times the
Euclidean coefficient norm. For the bilinear part apply
this first on one axis, use the triangle inequality in
$L^2$ for the resulting sum of squares and apply the linear
bound on the other axis. The fixed number of colors only
changes the constants. By $d_x^2\le G_{xx}c_x$ and its
transpose the error has bounded averaged fourth moment.

Before restoring cleanliness, $b_i$ is, up to fixed
color factors and the anchor selectors, $K^{-2}V_t^*V_r^*$.
Use $2|V_t^* V_r^*|^2\le |V_t^*|^4+|V_r^*|^4$. Thus (2)
costs $O(K^{6-4+1+31/80})$ in (3). The
[internal collision estimate](CUBIC_LINES.md#51-collisions-within-one-copy)
costs $O(K^2)$ summed over anchors in absolute value at
each sample. The individual errors are bounded so this
also suffices for their squares. This proves (3), on
either side, without independence between the two rectangles.

### 2.3. The threshold for four factors

For $C_0$ and $C_6$, the [specified input count](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input)
bounds the two degrees at one ratio by $K^{3+o(1)}$.
The [interval counts](NUMERATOR_SUMS.md#21-two-counts-on-one-grid)
bound the degrees at a translated interval or its inverse
by $K^{4+o(1)}$. Apply edge Cauchy with normalization
$K^{-8}$ and then Cauchy over samples and colors using
(3). This yields
$$
 \|C_j\|_\infty\ll K^{-129/80+o(1)},\qquad
 \sum_{u\le J}\big(|C_j([au])|+|C_j([a/u])|\big)
                      \ll K^{-49/80+o(1)}\quad(j=0,6) .         \tag{4}
$$
Here $a$ is any unit. These bounds allow arbitrary bounded
anchor weights. The interval bound passes to $C_{30}$ by
$\|C_{30}-C_6\|_1\ll K^{-1+o(1)}$. We do not use that
transfer for the supremum bound.

For $W=1$ the [positivity argument](CUBIC_ROTATIONS.md#42-the-original-weights-allow-a-further-improvement)
now gives
$$
 \boxed{L=\sum_i |w_i|^2\ll K^{-129/80+o(1)},\qquad
                 M=\sum_i |w_i|\ll K^{4/5}.}                    \tag{5}
$$
Here and below $i$ again indexes fractions. In detail the
unnormalized multiplicative transform $E_\chi$ of $C_0$
is nonnegative and sums to $|\Gamma|C_0(1)$. The
[complete twist bounds](PHASE_ZERO.md#2-completing-the-twisted-energy)
give $E_\chi\ll K^{o(1)}$ outside a bounded number of
characters and $E_\chi\ll K^{4/5}$ on the rest. Parseval
bounds $\|C_0\|_2^2$ by $K^{o(1)}C_0(1)+O(K^{8/5}/|\Gamma|)$.
The squared second norm of $C_6-C_0$ is at most its
supremum norm times its [first norm](SLOPE_SQUARES.md#21-statement)
$O(K^{-1/130+o(1)})$. Finally $\|C_{30}-C_6\|_2^2\ll
K^{-2+o(1)}$. Centering the cubic triples and restricting
to band members does not increase the second norm.
For $M$ use the [unrestricted first moment](NUMERATOR_SUMS.md#23-consequences-for-numerator-sums).

The relevant saving is
$$
             M^2 L\ll K^{8/5-129/80+o(1)}=K^{-1/80+o(1)}.     \tag{6}
$$
The previous exponent here was $8/5-19/12=1/60$.

## 3. Which arithmetic identities disappear

### 3.1. A fixed equation and short relations

Let $\Lambda=\Gamma/\langle\zeta\rangle$ and let $q_i$
be the image of $g_i$ in $\Lambda$. Fix an exponent vector
$e\in[-H,H]^4\cap\mathbb Z^4$ with **at least two nonzero
coordinates** and a target $b\in\Lambda$. Consider
$$
                \prod_{j=1}^4 q_{i_j}^{e_j}=b.                 \tag{7}
$$
The sum of absolute products over all solutions, even
before imposing any disjointness, is at most $3H M^2 L$.

Fix the two indices outside a chosen pair of nonzero
positions. In the two remaining indices, a specified
value on one side permits at most $H$ elements of the
cyclic group $\Lambda$ on the other. Indeed a nonzero
power $a$ has kernel size $\gcd(|a|,|\Lambda|)\le H$.
Each element of $\Lambda$ has only three lifts to $\Gamma$,
and each lift occurs at most once in the list. This
bounds both degrees by $3H$, including repeated indices.
Apply $2|w_i w_j|\le |w_i|^2+|w_j|^2$ over these edges
and sum over the two free indices. This gives the claim.

In particular the absolute cost of **any** equation of
bounded exponents is $O(K^{-1/80+o(1)})$. The same proof
applies to any constraint with uniformly bounded degrees
in two positions after fixing the others. A single
constrained position alone would not give (6).

Taking $b=1$ and the union of (7) over all allowed exponent
vectors costs at most
$$
                     O(H^5 K^{-1/80+o(1)}).                    \tag{8}
$$
For $H=\lfloor K^{1/500}\rfloor$ this is
$O(K^{-1/400+o(1)})$. For $H=K^{o(1)}$ it is
$O(K^{-1/80+o(1)})$. This includes matches of two products
in any orientation, inverse pairs, repeated ratios and
products that agree only up to sign and cubic rotations.
It does not exclude short orders of a single element.

### 3.2. Rational multiplicative dependence of any size

Suppose the four fractions are multiplicatively dependent
in $\mathbb Q_{>0}$, with no bound on the exponents in
that definition. Write their prime valuation vectors as
columns of a matrix. Each entry has magnitude at most
$\log_2 J$. No column is zero, since a band fraction is
reduced and different from one. The rank $r$ is therefore
between 1 and 3. Choose $r$ independent columns and $r$
rows giving a nonzero minor. Express another column in
that basis, clearing the determinant. The coefficients
are minors of magnitude at most
$$
                r!(\log_2 J)^r\ll (\log K)^3 .
$$
The relation, determined by the selected rows, holds on
every row because the chosen columns span. It involves
at least two positions and descends to (7) with $b=1$.
Thus **all rational dependences together** cost
$O(K^{-1/80+o(1)})$. The argument even works if one
first picks any band member from each of the four orbits
and tests those four representatives, since $q_i$ does
not change.

## 4. What the coefficient three tests

Let $\mathcal G$ retain only rationally independent
quartets with no relation (7) for $b=1$ and a specified
$H\ge1$. In this definition rational independence refers
to the four actual fractions. Define
$$
    P_*=\sum_4 \mathbf1_{\mathcal G} P,\qquad
    D_*=\sum_4 \mathbf1_{\mathcal G} D,\qquad
    \Phi_*=P_*-D_* .
$$
The filter acts on **all four positions on both sides**.
$P_*$ need no longer be a square or even nonnegative.
Write $\eta=1/80$ if $H=K^{o(1)}$, and $\eta=1/400$
if $H=\lfloor K^{1/500}\rfloor$. By (8) and Section 3.2
each filtered expression differs from its unfiltered
counterpart by $O(K^{-\eta+o(1)})$.

### 4.1. An unconditional upper bound and the missing lower bound

From (4), the total absolute mass conflicting with any
one index is $d\ll K^{-49/80+o(1)}$. There are at most
four integers in its support. Use the interval bound with
each integer as either coordinate and all three rotations,
which also covers the other member of an orbit.
The [connected graph expansion](NUMERATOR_SUMS.md#4-disjoint-integer-coordinates-across-cubic-orbits)
gives $\Phi=2S^4-4S Q_3-Q_4$, where
$$
       |Q_3|\le4Md^2\ll K^{-17/40+o(1)},\qquad
       |Q_4|\le38Md^3\ll K^{-83/80+o(1)} .
$$
Consequently
$$
 \boxed{\Phi_*=2S^4+
    O\left(K^{o(1)}(K^{-\eta}+|S|K^{-17/40})\right).}           \tag{9}
$$
For $|S|\le1$ the error is $O(K^{-\eta+o(1)})$. For
$|S|>1$ it is $o(S^4)$ uniformly. This proves
$$
 \boxed{D_*\le P_*+O(K^{-\eta+o(1)}),\qquad
        \Delta(F)=o(1)\ \Longleftrightarrow\
                         D_*\ge P_*-o(1).}                      \tag{10}
$$
The first direction is automatic from the positive fourth
power. The reverse requires an arithmetic estimate on the
terms **left after** the exclusions. Exact identities are
too sparse to provide that estimate. These arguments give
no lower bound for either of $P_*,D_*$ separately.

### 4.2. A test using three occupancy classes

Let $\Phi_j$ be the part of $\Phi_*$ with exactly $j$
one-member positions, $0\le j\le4$. Set $x=S_1$, $y=S_2$,
$R=\max(|x|,|y|)$. Then
$$
 \Phi_j=2\binom4j x^j y^{4-j}
      +O\left(K^{o(1)}(K^{-\eta}+R K^{-17/40})\right).           \tag{11}
$$
Indeed, weight each one-member score by a parameter $t$.
For any five fixed distinct $t\in[-1,1]$, (9) holds with
$S=tx+y$. Extract coefficients by inverting the fixed
Vandermonde matrix. For the two pure classes (9) applies
directly with $|x|$ or $|y|$ in the error. This refinement
is useful if they differ greatly in size.

Define
$$
 X=(\max(0,\Phi_4)/2)^{1/4},\quad
 Y=(\max(0,\Phi_0)/2)^{1/4},\qquad
 \sigma=\begin{cases}+1&\Phi_3\ge0,\\-1&\Phi_3<0.\end{cases}
$$
I obtain
$$
 \boxed{\left|\Delta(F)\right|
           = |X+\sigma Y|+O(K^{-\eta/4+o(1)}).}                 \tag{12}
$$
For example with $H=1$ the error is $O(K^{-1/320+o(1)})$.
Thus two pure sizes and **one mixed sign** suffice.

Here are details on uniformity. For $|x|\le1$, (9) gives
$\big|X-|x|\big|\ll K^{-\eta/4+o(1)}$ by taking fourth roots of
nonnegative parts. For $|x|>1$, divide the difference
of fourth powers by a factor at least $|x|^3$ to obtain
the stronger error $O(K^{-\eta+o(1)})$. The same works for
$Y$. If the mixed sign disagrees with that of $xy\ne0$,
put $r=\min(|x|,|y|)$. By (11),
$$
      r^3R\le |x|^3|y|\ll K^{o(1)}(K^{-\eta}+R K^{-17/40}).
$$
For $R\le1$ use $r^4\le r^3R$. For $R>1$ divide by $R$.
Either way $r\ll K^{-\eta/4+o(1)}$. A wrong relative sign
therefore changes the predicted magnitude by at most
$2r$ plus the errors already allowed. Finally the original
separation error is smaller than the error in (12).

For cancellation with both occupancy sums bounded away
from zero, the two pure sizes must approach each other
and the mixed sign must be negative. If the two sums
vanish separately the mixed sign need not stabilize.
There is no independence hypothesis on the occupancies.

### 4.3. Fix the two-member orbit

In this section use just the modular exclusion (7) with
$b=1$. Take $H$ between $6(\log_2 J)^3$ and $K^{1/500}$
for large $K$, so Section 3.2 still removes all rational
dependences. The advantage is that the filter depends
only on the cubic orbits, even if a different band member
is chosen. The estimates below also hold with the modular
test alone for smaller $H$, including $H=1$.

Write $w(g)$ for the centered difference of Section 1
at any ratio. For a two-member orbit $B$ let $m_B$ be
its missing member and $z_B=w(m_B)$. Its two band
weights sum to $-z_B$ exactly. Let $T(B)$ be the sum over
ordered triples of one-member indices $i,j,k$, with weight
$w_i w_j w_k$, of the coefficient $P-D$ with $B$ fixed
in position four. Apply the modular test on all four
positions. Since the support and filter are common to
the two possible choices in $B$, the mixed contribution is
$$
                 \Phi_3=-4\sum_B z_B T(B).                     \tag{13}
$$

There is a uniform estimate for the multiplier of **each**
missing score. Let $Q_{3,1}$ denote the connected three-index
sum for just the one-member list. Then
$$
 \boxed{T(B)=2x^3-Q_{3,1}
    +O\left(K^{o(1)}\left(
       |x|d^2+d^3+H^5 K^{-65/80}+H^3 K^{-1}x^2\right)\right).}          \tag{14}
$$
In particular, for any fixed $\epsilon>0$,
$$
  |S_1|\ge K^{-17/120+\epsilon}
   \quad\Longrightarrow\quad
  T(B)=(2+o(1))S_1^3\quad\text{uniformly in }B.                 \tag{15}
$$
This identifies a sign that is forced, leaving the signs
and balance of the missing scores themselves to study.

For the proof first omit the filter. Pointwise on the four
positions, the expansion of $P-D$ is 2 minus the four
connected triple polynomials minus the connected four-vertex
polynomial. This follows by expanding the two products in
Section 1 in the conflict indicators $1-h_{ab}$. The three
disjoint edge pairs cancel. The triple avoiding position
four contributes $-Q_{3,1}$. Each triple through $B$ has
two other vertices and one free index. Summing along a
tree from its leaves toward $B$ costs $O(d^2)$ and the
free index sums to $x$ with its sign. The connected
four-vertex term costs $O(d^3)$ with the root fixed.

Now remove from the one-member list every index that can
satisfy (7) using only itself and $B$ with nonzero powers
on both. There are $O(H^3)$ such indices by the same
cyclic kernel bound. By (4) and the first-norm transfer
from $C_6$ to $C_{30}$, $|w_i|\ll K^{-1+o(1)}$. Thus the
removed mass $a$ is $O(H^3 K^{-1+o(1)})$. Apply the
unfiltered calculation on the shorter list. Replacing
its signed sum by $x$ in the leading cube costs
$O(a x^2+a^3)$, and restoring $Q_{3,1}$ costs $O(ad^2)$
by rooting at a deleted vertex. Both $a^3$ and $ad^2$
are absorbed by the $H^5 K^{-65/80+o(1)}$ allowance
from (5).

All remaining excluded relations involve at least two
of the three free positions. Summing over the third
costs $M$, so (7) costs at most $O(H^5 ML)$ in total.
Using (5) gives $H^5 ML\ll K^{-321/400+o(1)}$.
Together with $|Q_{3,1}|\ll K^{-17/40+o(1)}$ this proves
(15) by comparison with $|x|^3$.

There is also a weighted estimate that avoids summing
the uniform error over a long list. The total cost of
the modular exclusion with absolute weights is bounded
directly by (8), using the two actual band indices in
each $B$ to majorize $|z_B|$. Hence
$$
 \sum_B |z_B|\,|T(B)-(2x^3-Q_{3,1})|
  \ll K^{o(1)}\left(K^{-\eta}+|x|K^{-17/40}\right).             \tag{16}
$$
Here $Md^3$ is absorbed in $K^{-\eta}$. In particular
the weighted variation about this common value is $o(1)$
whenever the one-member signed sum is bounded.

## 5. Arithmetic check at $K=6$

The [original archived 30-input masses](checks/cubic_rotations.csv)
use $p=1297$, $J=18$, 11 active vectors, the full original
scale and direction law and **the nonparallel weight**.
This last choice differs from $W=1$ in the asymptotic
second-norm proof. The finite identities and relation
tests apply to these scores. The calculation measures
one grid with no further largest-score or short-height
deletions. As in the [preceding comparison](NUMERATOR_SUMS.md#62-the-comparison-with-disjoint-products),
multiply each weight by $256\cdot10^9$ before forming
the fourfold products.

Test multiplicative dependence of the four actual
fractions over the rationals. Separately test (7) for
$b=1$ and $H=1$, in the quotient of order 216. A rational
dependence may need exponents larger than one. Conversely
a congruence need not lift to a rational identity.

| Rational dependence | Short modular relation | Fourfold sum | Three pairings | Difference |
| --- | --- | ---: | ---: | ---: |
| No | No | 40.061640 | 35.280186 | −4.781454 |
| No | Yes | 123.308610 | −778.492188 | −901.800798 |
| Yes | No | −4.357016 | −177.383023 | −173.026006 |
| Yes | Yes | −1.228591 | 934.422934 | 935.651525 |
| Total | | 157.784643 | 13.827909 | −143.956734 |

In the first row the absolute sum with coefficient $P-D$
is $909680.501883$. The small signed difference has a
specific source. Here is that row split by occupancy.

| One-member positions $j$ | $D_*$ part | $P_*$ part | $\Phi_j$ |
| ---: | ---: | ---: | ---: |
| 0 | 0.000000 | 9.484118 | 9.484118 |
| 1 | −0.105453 | 36.797561 | 36.903015 |
| 2 | −29.062975 | 216.182631 | 245.245606 |
| 3 | −94.865194 | 654.565603 | 749.430797 |
| 4 | 164.095262 | −881.749728 | −1045.844990 |

The all-one-member contribution cancels most of the other
four classes. But $\Phi_4$ is negative and $\Phi_3$ positive,
even though $S_1=4.242239$ and $S_2=-0.306629$ have
opposite signs. The errors in (11) would have to be
large in these units. The small combined difference
does not establish the asymptotic comparison, and the
relation classes omitted in (10) still matter here.

### 5.1. Hold the missing member fixed

For (13) use only the modular test at $H=1$, so the two
rational-dependence rows within this modular class must
be added together. The [30 fixed-orbit sums](checks/fourfold_roots.csv)
give the following ranges in the same weight convention.

| Test on the four positions | Minimum $T(B)$ | Maximum $T(B)$ | Negative among 30 |
| --- | ---: | ---: | ---: |
| No relation test | −18.184651 | 35.409458 | 10 |
| Modular exclusion only | −192.160054 | 16.696838 | 28 |

The 30 missing scores sum to $0.306629=-S_2$ up to rounding.
Equation (13) gives $616.998721$, agreeing with
$749.430797-132.432076$ from the two parts of the
[relation archive](checks/fourfold_relations.csv).
This is a stringent finite-size limitation. The grid
has $S_1>0$, yet most filtered triples have negative
sign. The uniform conclusion (15) is asymptotic and
uses the original weight.

### 5.2. Computation

The [calculation](checks/fourfold_relations.py) uses
inversion symmetry to combine each pair $u/v,v/u$.
The support $E_i$ is the same on both, and inversion
preserves both tests by changing the sign of one exponent.
This leaves 81 entries. Keep the two terms in a two-member
orbit separate unless combined by inversion. Enumerate
nondecreasing quadruples. A triple repetition cannot
contribute to a compatible pairing. For the other lists
use multiplicity $24/2^k$ with $k$ repeated pairs. The
full ordered counts in the [archive](checks/fourfold_relations.csv)
also restore the $2^4$ orientations. In the weighted sums
this factor is already in the compressed weights.

The rational test computes the determinant of the Gram
matrix of the four valuation columns in integer arithmetic.
For coordinates through 18 the column 1-norms are at most
8, so the 24-term expansion fits in signed 64-bit integers.
The modular test takes discrete logarithms and checks all
allowed sign patterns up to simultaneous negation.

From the Lean directory run

```text
python -B checks/fourfold_relations.py
python -B checks/fourfold_roots.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_fourfold_relations.py) compare a
sublist against literal ordered products with the reciprocals
unfolded, rational rank by integer elimination, and the
modular test by sixth powers in the prime field. They check
the full totals against the independent graph computation
in [the earlier archive](checks/numerator_sums.csv),
regenerate the new table and check the row and incidence
inequalities. They separately recompute the [fixed-orbit
contraction](checks/fourfold_roots.py) and compare it with
the mixed totals. They reuse the computed trace masses.

[MixedFourfoldRelations.lean](BitstringSieve/MixedFourfoldRelations.lean)
checks a finite row fourth-power estimate, weighted Cauchy
for the root moment, incidence bounds, matching algebra,
an elementary growth bound and the exponents. The color
argument, arithmetic estimates, multiplicative rank
argument and asymptotic conclusions are outside Lean.

## 6. Next question

By (13)–(16) the missing scores are paired with an
essentially common multiplier when the one-member sum
is appreciable. I would now compare the sum at the
unique band members of singly occupied orbits directly
with the sum at the unique **missing** members of doubly
occupied orbits. Both use the same centered mass, but
one set is inside the height band and the other outside
it. The unresolved issue is the arithmetic source of a
common sign and matching magnitudes, or of decay in
both lists separately.

The [comparison on the cubic lattice](ORBIT_NORMS.md)
groups both lists by a primitive norm and bounds the
mass of pairs with nearby labels or small determinants.
It also restores the parallel anchors in the separated
arithmetic sample.
