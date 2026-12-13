# Cubic rotations of the separated correlation

The [coordinate and input separation](SLOPE_SQUARES.md#33-the-remaining-signed-term)
leaves a signed comparison of three masses. I obtain a
restriction on how many triples can carry the answer and a
bound for their squared differences.

* Any $K^{128/63-\epsilon}$ cubic orbits contribute $o(1)$
  even after taking absolute values of their contributions
  separately. They can be selected after seeing the averaged
  masses. The earlier [arbitrary set bound](PRIME_COSETS.md#42-any-selected-nonzero-cosets)
  reached $K^{64/33-\epsilon}$ for the original list.
* One may also exclude **every** orbit with any member of
  rational height at most $K^{41/36-\epsilon}$, using the
  actual structure of rational fractions.
* The sum of squared deviations from the three-member means
  is $O(K^{-472/315+o(1)})$ in counting measure. This applies
  to the separated correlation itself, with all 30 distinct
  inputs. It also improves the [previous second moment](PHASE_ZERO.md#51-a-sparse-set-and-the-energy-variance)
  of the original ratio list.

The key is to count the anchors that have many partners at
the **same direction on both sides**. For large degrees the
numbers of available vertices give a second bound on the
graph norm. It complements the bound from the degrees and
the cubic moment of the anchor weights.

The collective signed correlation is still open. Section 5
gives the exact remaining term for the gap-two height test.
These are analytic arguments for review, using the earlier
trace and moment estimates. The [Lean file](BitstringSieve/MixedCubicRotations.lean)
checks finite steps. The Hardy–Littlewood conjecture remains open.

## 1. The three masses

Use the [arithmetic law](SLOPE_SQUARES.md#11-sample-and-traces).
Here $I=[K,2K)\cap\mathbb Z$, $p\asymp K^4$ is prime,
$p\equiv1\bmod6$, $G=\mathbb F_p^\times$, $\Gamma=G/\{\pm1\}$
and $n=|\Gamma|$. Take uniform coprime $d,e$ in $(K^2,2K^2]$
with $(de,1080p)=1$, a uniform sign $\sigma$, and $\tau$
uniform in $(e/d)G^2$. Both shapes use the sample
$\omega=(\gamma,\tau)$ with $\gamma=2\sigma g_0/(1080e^3)$
for fixed nonzero $g_0$. An inadmissible grid, on which the
labels $\tau(y-\tau x)$ are not distinct and nonzero, has
zero amplitude and retains its probability.

Keep the fixed pairwise independent rational linear forms
$s,t,r$, and any prescribed subset of the active primitive
box of height $O(K^2)$. The anchor $i=(b,z)$ with $z=(x,y)$
has first input $\xi_i=\gamma s(b)\tau(y-\tau x)$.
A shape has two ordered rectangles through $z$, with three
different rows and three different columns. Write $w_i(P)$
for its [clean weight](SLOPE_SQUARES.md#21-statement), a
product of 16 normalized Kloosterman traces with 15 distinct
inputs. At the common cell the $s$ input is used twice.

Let $J_{ii'}(\mathcal U)=K^{-4}\sum_{P,P'}w_i(P)w_{i'}(P')
\mathbf1_{\mathcal U}$. Let $\mathcal U_6$ require all six
rows and all six columns to be distinct, and let
$\mathcal U_{30}$ also require all 30 inputs to be distinct.
For any $|W_{ii'}|\le1$ depending on the sample and anchors,
define
$$
 C_{\mathcal U}(g)=K^{-12}\mathbb E_\omega
  \sum_{i,i'} W_{ii'}\mathbf1_{[\xi_{i'}/\xi_i]=g}
                         J_{ii'}(\mathcal U),\qquad g\in\Gamma . \tag{1}
$$
This normalization agrees with the [original ratio functional](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging)
when all pairs are allowed and $W=1$. The estimates below
also allow the nonparallel and large-anchor tests in $W$.

Take a nontrivial cube root $\zeta$ in $G$. On each orbit
$\{g,\zeta g,\zeta^2 g\}$ write $c_j=C_{\mathcal U}(\zeta^j g)$,
$\bar c=(c_0+c_1+c_2)/3$, and set
$$
 h_j=\mathbf1_{K<\mathfrak h(\zeta^j g)\le J},\qquad
 J=\lfloor\sqrt p/2\rfloor,\quad
 \mathfrak h([a])=\min_{u/v=\pm a\bmod p}\max(|u|,v)
$$
with $v>0$ prime to $p$. The height test is $F=\bar h-h$.
The signed score of this orbit is
$$
 T=\sum_j c_j(\bar h-h_j)
   =-\sum_j(c_j-\bar c)h_j
   =-\tfrac13\sum_{j<k}(c_j-c_k)(h_j-h_k).                      \tag{2}
$$
An empty or full orbit has zero score. If member $j$ has
the unique different occupancy, then
$T=(1-2h_j)(2c_j-c_{j+1}-c_{j+2})/3$ with cyclic indices.
For example a single band member contributes the sum of
the other two masses minus twice its own, divided by three.
This is the [partial-triple identity](PRIME_COSETS.md#6-what-the-kernel-shifts-contribute)
applied **after** separation.

## 2. A bound for selected ratios

For $\mathcal U$ equal to all pairs or $\mathcal U_6$, let
$\Omega\subset\Gamma$ have size $M\ge1$. I get
$$
 \boxed{\sum_{g\in\Omega}|C_{\mathcal U}(g)|
  \ll K^{o(1)}\min\left(K^{4/5},
         K^{-23/21}M^{3/7}+K^{-32/21}M^{3/4}\right).}             \tag{3}
$$
For $\mathcal U_{30}$ add $O(K^{-1+o(1)})$ to the right.
Indeed [the cross-slot estimate (12)](SLOPE_SQUARES.md#3-separating-the-trace-inputs-as-well)
with forbidden set $\{1\}$ gives
$$
             \|C_{30}-C_6\|_1\ll K^{-1+o(1)}.                  \tag{4}
$$
The triangle inequality works here since the ratio in (1)
is fixed at each sample and anchor pair. For the all-pairs
case one can also color the two shapes separately below,
requiring distinct coordinates only within each shape.

### 2.1. Anchor estimates with fixed colors

Enforce $\mathcal U_6$ by the [six colors on each axis](SLOPE_SQUARES.md#31-fix-coordinates-before-taking-the-direction-mean).
Every separated pair receives its prescribed colors with
probability $6^{-12}$. At fixed colors the sums separate
into the two lists
$$
 a_i=K^{-4}\sum_{P\ {\rm colored}}w_i(P),\qquad
 a'_{i'}=K^{-4}\sum_{P'\ {\rm colored}}w_{i'}(P').
$$
They include the assigned anchor colors. Thus it suffices
to bound the following expression uniformly in these lists,
including both signs of each ratio.
$$
 K^{-8}\mathbb E\sum_{i,i'} |a_i a'_{i'}|
                   \mathbf1_{[\xi_{i'}/\xi_i]\in\Omega}.        \tag{5}
$$
All subsequent graph arguments refer to this expression.
Coloring changes the bound by a fixed constant.

Let $\pi_{\gamma,\tau}$ be the original merged probabilities.
The needed estimates, valid on both sides, are
$$
 \begin{aligned}
 \mathbb E\sum_i |a_i|^3&\ll K^{17/6},&
 \mathbb E\sum_i |a_i|^2&\ll K^{41/12},\\
 H_\tau=\sum_\gamma\pi_{\gamma,\tau}\sum_i|a_i|^2&\ll1
               \quad\text{for every }\tau,&
 \mathbb E\left(K^{-4}\sum_i |a_i|\right)^2&\ll K^{4/5}.
 \end{aligned}                                                    \tag{6}
$$
Here $H_\tau$ includes the direction probability.

For clarity, the following details give the uniformity
under the restrictions in the colored lists.

* Before cleanliness the list is a product of two single
  rectangle averages, each with a separate fixed list of
  private corners. For the [sixth moment](COMMON_HEIGHTS.md#2-a-sixth-moment-through-one-cell)
  the complete expansion bounds the absolute values of
  complete sums for valid lists of six rectangles. Fixed
  colors only delete tuples. The nonnegative
  [transfer and product bound](COMMON_HEIGHTS.md#4-using-the-short-denominator)
  therefore give the first estimate. The two private rows
  and columns already have different colors. Restoring
  cleanliness has $O(K^2)$ total absolute cost in the
  $a_i$ convention at every sample by the fixed-shape
  collision count, and the individual errors are bounded.
* The [rectangle square at fixed denominators](DIRECTION_LAGS.md#21-a-first-absolute-moment)
  also allows these sublists, by its singleton count. It
  gives $\mathbb E\sum_i|a_i|\ll K^4$. Interpolate with
  the cubic estimate for the second bound of (6).
* In the [fixed-direction fourth moment](DIRECTION_LAGS.md#31-a-fixed-grid-with-two-complete-scalars)
  the two complete scalar sums are identical and real,
  giving a square for each quadruple of rectangles. Keep
  just the colored quadruples. The same [bounded-fiber transfer](DIRECTION_LAGS.md#32-returning-to-the-original-scales)
  gives $H_\tau\ll1$. The mask error above contributes
  $O(K^2\sum_\gamma\pi_{\gamma,\tau})\ll K^{-2}$.
* For the last estimate the free colored rectangle sums
  divided by $K$ have second moment $O(\mathcal B)$ over
  anchors at each sample by [the colored matrix bound](PRIVATE_ROW.md#32-the-two-remaining-rectangle-sums).
  Cauchy thus gives $K^{-4}\sum_i |a_i|\ll \mathcal B+K^{-2}$
  with the [sample six-cycle mean](SLOPE_SQUARES.md#11-sample-and-traces)
  satisfying $\mathbb E\mathcal B^2\ll K^{4/5}$.

The last estimate bounds (5) by $O(K^{4/5})$ with no
restriction on $\Omega$. The other three estimates will
control the individual parts of the graph.

### 2.2. The two degree lists at a direction

The edge relation in (5) depends on $\tau$ alone. The scale
cancels from the ratio. Define
$$
 \mathcal W(\Omega)=\sum_{a,b\in\Omega}
           \frac1{\mathfrak h(a/b)},\qquad
 V=K^9 M^2+K^{11}\mathcal W(\Omega),\qquad D_0=C K^2 M          \tag{7}
$$
for a sufficiently large fixed $C$. Use $L_d(\tau)$ for
the number of vertices on one side with degree between
$d$ and $2d$ for dyadic levels starting at $D_0$. Write
$L'_e$ on the other side. The low level consists of all
degrees below $D_0$. Empty out inadmissible directions.
For large levels on either side we have
$$
 \boxed{p^{-1}\sum_\tau L_d(\tau)\ll K^{o(1)}V/d^2,\qquad
                         d\ll K^{3+o(1)}M.}                     \tag{8}
$$

Here is the degree argument. Lift $\Omega$ to both signs
in $G$. On the partner side enlarge the first scalars,
after clearing denominators, to the full signed interval
$0<|\ell|\le C_1K^2$, with $O(K^2)$ vectors per value.
For a row count use multipliers from the inverse lifted
set and for a column count use the lifted set. A
majorant for the degree at first label $w$ is the mass
$D_\tau(w)$ of the projection $(P_1,P_2)\mapsto P_2-\tau P_1$
from points $a\ell(x,y)$ with these multipliers $a$ and
$(x,y)\in I^2$, including the vector multiplicity. The
mean over all field values is $O(K^2 M)$, less than
$D_0/2$ by choice of $C$. The [projection variance for
arbitrary multipliers](PRIME_COSETS.md#42-any-selected-nonzero-cosets)
is
$$
 p^{-1}\sum_\tau\sum_w (D_\tau(w)-\operatorname{mean} D_\tau)^2
 \ll K^{o(1)}(K^6M^2+K^8\mathcal W(\Omega)).
$$
Indeed distinct plane points agree in at most one direction.
On a primitive ray of height $h\ll K$ the multiplier
before $a$ has size $O(U)$ with $U=K^3/h$ and divisor
multiplicity $K^{o(1)}$. Equal points on the ray cost
$O(K^{o(1)}(M^2U^2/p+U\mathcal W(\Omega)))$ before restoring
the squared vector multiplicity, by the two-dimensional
lattice count. Sum over $O(h)$ rays per height. The two
signs and inversion change the estimate by at most constants.

On admissible grids the [specified input count](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input)
bounds the number of anchors per first label by
$K^{3+o(1)}$, also for the interval majorant with its
vector multiplicity. Multiply the variance by this
factor and use $|D_\tau(w)-\operatorname{mean}D_\tau|\ge d/2$
on the selected vertices. This proves the first part of (8).
The same multiplicity summed over the allowed ratios gives
the second. The direction law has mass $O(1/p)$ at every
$\tau$, so the bound for $L_d$ also holds in expectation.

### 2.3. When both degrees are large

Write $P_{de}$ for the part of (5) on one pair of large
levels. The graph on these levels has maximum degrees
$2d,2e$. Its bilinear form at fixed sample is bounded by
$2\sqrt{de}$ times the two Euclidean norms of the restricted
lists, by Cauchy over edges. For the left restricted list,
Hölder over anchors and samples gives
$$
 \mathbb E\sum_{i\text{ at }d}|a_i|^2
  \le (\mathbb E L_d)^{1/3}\left(\mathbb E\sum_i|a_i|^3\right)^{2/3}
  \ll K^{17/9+o(1)}(V/d^2)^{1/3}.
$$
With the analogous bound at $e$, Cauchy over samples gives
$$
              P_{de}\ll K^{-55/9+o(1)}V^{1/3}(de)^{1/6}.        \tag{9}
$$
This bound grows with the product of the degrees.

Now the same graph has at most $L'_e$ neighbors per left
vertex and $L_d$ per right vertex. Use these bounds in
the edge Cauchy inequality. The two vertex counts are
constant during the scale average. Thus (6) gives
$$
 \begin{aligned}
 P_{de}&\le K^{-8}\sum_\tau
     \sqrt{L_d(\tau)L'_e(\tau)}\sqrt{H_\tau H'_\tau}\\
       &\ll K^{-4+o(1)} V/(de).
 \end{aligned}                                                    \tag{10}
$$
The second step is Cauchy in $\tau$ with (8) and $p\asymp K^4$.
Both level sizes matter. In particular (10) does not assume
that the rare directions on the two sides are independent.

Raise (9) to $6/7$ and (10) to $1/7$ to cancel $de$. This gives
$$
                     P_{de}\ll K^{-122/21+o(1)}V^{3/7}.          \tag{11}
$$

### 2.4. The other degree levels

If both degrees are low, the operator bound $D_0$ and (6)
give $O(K^{-31/12}M)$. If just the left degree is large,
use its restricted second moment from Section 2.3 and
the full $O(K^{41/12})$ second moment on the right. The
bound is
$$
 \begin{aligned}
 &\ll K^{-8+o(1)}(dD_0)^{1/2}
       K^{17/18}(V/d^2)^{1/6} K^{41/24}\\
 &\ll K^{-277/72+o(1)} V^{1/6}M^{2/3}
 \end{aligned}
$$
by $d\ll K^{3+o(1)}M$. Reversing the sides gives the
same estimate. Summing the logarithmically many levels
therefore bounds (5) by
$$
 \boxed{K^{o(1)}\left(K^{-31/12}M+
        K^{-277/72} V^{1/6}M^{2/3}+
        K^{-122/21} V^{3/7}\right)}                             \tag{12}
$$
up to a fixed factor.

By the [two-step rational height count](PRIME_COSETS.md#2-short-ratios-in-a-subgroup)
$\mathcal W(\Omega)\ll K^{o(1)}(M+M^{7/4}/K)$.
Put $m=\log_K M$. Up to $o(1)$ in exponents, take
$v=\max(11+m,10+7m/4)$ for $V$ since $m\le4+o(1)$.
The exponent in (11) is now
$$
     b(m)=\max(-23/21+3m/7,\ -32/21+3m/4).
$$
For $m\le976/315$ the first two exponents in (12),
$m-31/12$ and $-277/72+v/6+2m/3$, are at most $b(m)$.
It suffices to check $0,4/3,976/315$ by linearity on each
piece. At the last endpoint the mixed bound is smaller by
$17/1512$. Above it use the unrestricted $K^{4/5}$ bound
from (6), since $b(976/315)=4/5$. This proves (3).

## 3. Rational heights admit a longer cutoff

Let $\Omega$ consist of all classes of height at most $H$
with $1\le H\le J$. We may take the union of a bounded
number of fixed multiplicative translates. Put $M_0=H^2$.
Then
$$
 \mathcal W(\Omega)\ll K^{o(1)}(M_0+M_0^2/K^2).
$$
To see this, write a quotient of two representatives as
the ratio of the two unreduced cross products of size
at most $M_0$, times a fixed translate. Each pair of
products comes from at most $K^{o(1)}$ choices by
divisor counting. For a ratio $g$ and translate $c$ the
[lattice count](PRIME_COSETS.md#2-short-ratios-in-a-subgroup)
bounds its multiplicity by a constant times
$K^{o(1)}(M_0^2/p+M_0/\mathfrak h(g/c))$.
Now $\sum_g1/\mathfrak h(g)\ll K^2$ and
$\sum_g1/\mathfrak h(g)^2\ll\log(2K)$ by counting signed
fractions at each height up to $O(\sqrt p)$. Cauchy
handles the two reciprocal heights for any $c$.

In (12) we can take $M\ll M_0$ and
$V\ll K^{o(1)}(K^{11}M_0+K^9 M_0^2)$.
For $1\le H\le K^{41/36}$ this gives
$$
 \sum_{g\in\Omega}|C_6(g)|
   \ll K^{o(1)}(K^{-23/21}H^{6/7}+K^{-41/21}H^{12/7}).           \tag{13}
$$
The comparisons with the first two terms of (12) are
linear in $\log_K M_0$ on $[0,2]$ and $[2,41/18]$.
For $C_{30}$ use (4) as well. In particular $H=K^{1.13}$
costs $O(K^{-8/525+o(1)})$ even when excluding the whole
orbit meeting this height range. Use the three translates
$1,\zeta,\zeta^2$. The estimate concerns the entire mass
of these orbits, including their members above the cutoff.

### 3.1. Any small collection of denominators

The same argument reaches large representatives with
prescribed denominators. Let $\mathcal D\subset[1,J]$ be
any set of $L\ge1$ positive integers. Consider all triples
having a member $[u/v]$ with $1\le u\le J$ and $v\in\mathcal D$.
Use $M_0=JL$ and all three rotations. For each fixed pair
$v,v'$ of denominators a quotient of two such members is
a translate of $u/u'$. By the lattice count the multiplicity
at $g$ costs $O(J^2/p+J/\mathfrak h(g/c))$ with a translate
$c$ depending on $v,v'$ and the rotations. Summing with
weight $1/\mathfrak h(g)$ as in Section 3 gives
$$
          \mathcal W(\Omega)\ll K^{2+o(1)}L^2 .
$$
Thus $V\ll K^{13+o(1)}L^2$ and $M\ll K^2L$. In (12) the
three costs, apart from $K^{o(1)}$, are
$$
          K^{-7/12}L,\qquad K^{-25/72}L,\qquad
                        K^{-5/21}L^{6/7}.
$$
The last dominates for $L\le K^{5/18}$. This gives decay
for any $K^{5/18-\epsilon}$ denominators, selected even by
the size of their averaged contributions. At $L=K^{0.26}$
the cost is $O(K^{-8/525+o(1)})$ again. By inversion the
same proof covers selected numerators. This bound applies
to the whole orbit meeting the selection, with (4) added
for the 30-input version.

## 4. Squared differences within the triples

### 4.1. Arbitrary anchor weights

For any of the lists in (1),
$$
 \boxed{\sum_{\rm orbits}\sum_{j=0}^2 |c_j-\bar c|^2
  =\tfrac13\sum_{\rm orbits}\sum_{j<k}|c_j-c_k|^2
  \ll K^{-472/315+o(1)}.}                                       \tag{14}
$$
In fact the estimate holds before subtracting the means.
First use all pairs or just $\mathcal U_6$. Order the
magnitudes decreasingly. A block of ranks $M$ to $2M-1$
has squared sum at most $M^{-1}$ times the square of the
sum of the first $M$ magnitudes. By (3) the exponent is
$2\min(4/5,b(m))-m$. Its maximum is at $m=976/315$,
since the expression decreases up to $4/3$, increases up
to $976/315$ and then decreases, and the initial endpoint
is $-46/21$. The maximum is $8/5-976/315=-472/315$.
Sum the dyadic blocks. The difference in (4) has second
norm at most its first norm, so this also proves (14)
for $\mathcal U_{30}$. In particular $\sum |T|^2$ is at
most $2/3$ times the left side since the squared norm
of the centered occupancy on a partial orbit is $2/3$.

### 4.2. The original weights allow a further improvement

When $W=1$, the right side in (14) can be replaced by
$O(K^{-19/12+o(1)})$ even after separation. The proof uses
positivity **before** separating the shapes.

For every individual ratio the maximum degree is
$O(K^{3+o(1)})$. By (6), the edge Cauchy bound in (5)
gives for all pairs and for $\mathcal U_6$
$$
           \|C_{\mathcal U}\|_\infty\ll
            K^{-8+3+41/12+o(1)}=K^{-19/12+o(1)}.                \tag{15}
$$
Write $C_0$ here for the all-pairs list with $W=1$. Its
unnormalized multiplicative transform $E_\chi$ is
nonnegative by the [autocorrelation identity](PHASE_ZERO.md#1-centering-the-actual-lists).
Thus $\sum_\chi E_\chi=n C_0(1)$. The
[complete twist estimates (3)](PHASE_ZERO.md#2-completing-the-twisted-energy)
give $E_\chi\ll K^{o(1)}$ outside a bounded number of
characters of bounded order and $E_\chi\ll K^{4/5}$ on
the rest. Parseval gives
$$
 \sum_g |C_0(g)|^2
   \ll K^{o(1)}C_0(1)+K^{8/5}/n\ll K^{-19/12+o(1)}.
$$
This avoids a loss from summing a fractional moment of the
transform. To pass to $C_6$, the [coordinate overlap bound (7)](SLOPE_SQUARES.md#21-statement)
gives $\|C_6-C_0\|_1\ll K^{-1/130+o(1)}$.
By (15) the squared second norm of this error is at most
$K^{-19/12-1/130+o(1)}$. Finally apply (4). This argument
does not assume that the separated lists have a nonnegative
transform.

## 5. Which orbits still matter

For $C_{30}$ retain an orbit only if it satisfies all the
following tests.

1. It has exactly one or two members in the height band.
2. All three heights exceed $K^{113/100}$.
3. It lies outside a selected list of at most
   $\lfloor K^{101/50}\rfloor$ orbits. In particular remove
   those with largest $|T|$ among the first two conditions.
4. It has no band member whose numerator or denominator
   belongs to a selected list of at most $\lfloor K^{0.26}\rfloor$
   of each. In particular these may be selected by the
   magnitude of the sum over the other coordinate.

For any selected set of $q$ orbits,
$\sum_{\rm selected}|T|$ is bounded by the mass of its
$3q$ members. Thus (3) and (4) give decay for every
$q\le K^{128/63-\epsilon}$ because
$-32/21+(3/4)(128/63)=0$. At the cutoff in test 3 the
bound is $O(K^{-37/4200+o(1)})$. Test 2 costs
$O(K^{-8/525+o(1)})$ by (13). Test 1 is exact.

Here are two versions of the resulting statement, with
scores recomputed for the indicated weights.
$$
 \boxed{\begin{aligned}
 \Delta(F)&=\sum_{\rm retained} T\big(C_{30},W=1\big)
                       +O(K^{-1/130+o(1)}),\\
 \Delta(F)&=\sum_{\rm retained} T\big(C_{30},W=W_*\big)
                       +O(K^{-1/144+o(1)}).
 \end{aligned}}                                                 \tag{16}
$$
The first follows directly from (1), (2), (4) and the
coordinate overlap estimate. For the second,
$W_*=\mathbf1_{xy'\ne x'y}\mathbf1_{\mathcal E}$ uses the
[original large-anchor tests](ANCHOR_TAILS.md#5-returning-to-the-signed-sum).
Start with [the previous separated formula (16)](SLOPE_SQUARES.md#33-the-remaining-signed-term)
with only equality forbidden. Both new losses are smaller
than the existing errors, and test 4 costs the same order
as test 2 by Section 3.1. The test on the largest scores
is possible because the set is fixed after computing the
**averaged** list. Selecting fresh orbits at each direction
is not part of this conclusion.

The scores in (16) can each be small while their signed sum
is large. For example Cauchy over $O(K^4)$ orbits with the
stronger estimate of Section 4.2 still costs $K^{29/24+o(1)}$.
The unrestricted $K^{4/5}$ first-norm estimate is better,
but neither gives decay. The gain in (16) is the removal
of exceptional scores and short representatives.

## 6. Direct arithmetic check

I used $K=6$, $p=1297$, the 11 active vectors of the
[original inner box](PRIVATE_ROW.md#71-the-original-signed-test)
with $(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and the full
denominator, sign and direction sample. This is the first
grid size admitting six distinct rows and columns. As in
the [earlier coordinate archive](SLOPE_SQUARES.md#42-direct-separation)
the weight is just the nonparallel test. There is no
large-anchor or product cutoff in this calculation.

The [ratio archive](checks/cubic_rotations.csv) contains
all 648 classes modulo sign. The [score archive](checks/rotation_scores.csv)
groups them into 216 cubic orbits. Of these 78 are empty,
102 have one band member, 30 have two and 6 are full.
The table reports $10^9$ times the signed and absolute
columns of the score archive, which include a factor of 256.
An absolute value is taken **after** averaging the signed
mass of each orbit and applying (2).

| Restrictions | Band members | Signed sum | Sum of absolute scores | Largest absolute score |
| --- | ---: | ---: | ---: | ---: |
| Six rows and six columns | 1 | 5.206006 | 22.416685 | 0.589210 |
| Six rows and six columns | 2 | −0.028026 | 6.788337 | 0.781616 |
| Also 30 distinct inputs | 1 | 4.242239 | 21.870450 | 0.632163 |
| Also 30 distinct inputs | 2 | −0.306629 | 6.062234 | 0.581957 |

The coordinate-only sum $5.177980$ reproduces the earlier
total. After removing the cross coincidences it is
$3.935610$, compared with $27.932684$ in absolute scores.
Here the one-member orbits give the positive contribution.
The two-member orbits cancel more strongly among themselves.
This is one finite sample and gives no trend in $K$.
It measures the scores before tests 2 through 4 of Section 5.

For the comparison I kept all four assignments of each
private row and column pair per vector. At a fixed direction
each allowed ordered shape has a list of 15 inputs before
the common nonzero scale. For each pair of disjoint patterns
a bit mask records the right shapes containing each input.
Taking the union over the 15 left inputs counts a pair
with multiple coincidences just once. The common scale
does not affect equality or the ratio, but stays inside
the weighted product of the two trace amplitudes. Reversed
pairs are added at the inverse ratio. Only the six-coordinate
calculation without the input mask permits summing by first
scalar before comparing the two lists.

### 6.1. Where the numerator sums cancel

On a partial orbit, assign $\bar c-c_j$ to each band
member $j$. Their sum is exactly (2). In the sign quotient
each band member has a unique positive reduced representative
$u/v$ with $u,v\le J$, since a nonzero cross sum or
difference has magnitude at most $2J^2<p$. Group these
differences by $v$ and by the occupancy of the orbit.
The [denominator archive](checks/rotation_denominators.csv)
uses 30 distinct inputs and the same units as the ratio
archive. The following entries are again multiplied by $10^9$.

| Band members | Fractions | Sum of individual magnitudes | Sum of magnitudes after grouping by denominator | Largest group in magnitude |
| --- | ---: | ---: | ---: | --- |
| 1 | 102 | 21.870450 | 7.610674 | $v=13$, $+1.702749$ |
| 2 | 60 | 10.316261 | 6.777001 | $v=9$, $+0.866592$ |

The two-member line uses 60 fractions from 30 orbits. Its
two terms in one orbit can have different denominators, so
the first sum of magnitudes here can exceed the sum of
absolute orbit scores. For one-member orbits about 65% of
the absolute mass cancels within the denominator groups
at this size.

### 6.2. Reproduction and formal scope

Run from the Lean directory. The first command recomputes
the ratio archive on standard output and reports progress
on standard error. The second reads the archived ratios.

~~~text
python -B checks/cubic_rotations.py
python -B checks/rotation_scores.py
python -B checks/rotation_denominators.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
~~~

The [tests](checks/test_cubic_rotations.py) compare both
ratio lists on a small subfamily with literal ordered
rectangle enumeration and set intersections. They check
the full coordinate-only total against the independent
[coordinate calculation](checks/separate_axes.csv), verify
inversion, occupancy, the three-member identities and
the score and denominator archives, and check the degree and exponent
inequalities. The enumeration test uses a subfamily.
It does not independently recompute the full 30-input sum.

[MixedCubicRotations.lean](BitstringSieve/MixedCubicRotations.lean)
checks the two score identities, weighted Cauchy over a
bipartite graph, a degree cutoff, geometric interpolation,
centering and exponent arithmetic. The moment estimates,
geometric counting and asymptotic conclusions are outside
Lean.

## 7. Next question

I would separate the two kinds of partial orbits in (16).
For a one-member orbit the unique band representative is
a reduced fraction $u/v$ with $K^{1.13}<\max(|u|,v)\le J$.
The signed score asks whether the mass at $u/v$ differs
systematically from the mean at $\zeta u/v$ and
$\zeta^2u/v$. A natural first calculation is the signed
sum over numerators at a fixed denominator, keeping both
rotations and the common sample. That would probe the
alignment of the many small scores left by the sparse
bounds.

The [fixed-denominator calculation](NUMERATOR_SUMS.md) now
bounds the full absolute mass per denominator by
$K^{-7/12+o(1)}$ and isolates the signed contribution of
unequal numerators. It also gives a criterion using disjoint
pairs and quadruples.
