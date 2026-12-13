# Three directions on the short rational band

At gap two the [remaining signed correlation](PARTIAL_TRIPLES.md#7-the-remaining-direction-correlation)
compares the same product of traces at three directions.
The square class can change between them. Through Section 6
I keep the prime, both short denominators and the sign fixed.

* For **one expanded pair** with nonparallel common cells the
  signed average, and also its covariance, are
  $O(p^{-1/24+o(1)})=O(K^{-1/6+o(1)})$. This uses the actual
  short fractions in the height band. It works separately
  for moves inside the square class and moves across its boundary.
* The joint moments on those fractions have a simple limit.
  In the case of 30 distinct slot polynomials the masked second
  difference has mean tending to zero and **second moment tending
  to $4/3$**. Its typical size in mean square stays positive.
* A different estimate permits summing over **any**
  $K^{17-\epsilon}$ expanded pairs, including for the two
  occupancies separately. It uses a count of the possible
  polynomial matches among four shapes. The full family can
  have order $K^{20}$ pairs.
* For the full family a second moment taken after averaging
  the short denominator has negligible diagonal, of order
  $O(K^{-7/6})$ in the normalization of Section 8.

The short-fraction argument is in Sections 3–4. The estimates
are analytic arguments for review. Section 7 describes what
has been checked in Lean and in the numerical archive. The
full covariance and the prime-tuple problem remain open.

## 1. The signed average for one pair

Use the [original normalization](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging).
Here $p\asymp K^4$ is prime, $p\equiv1\bmod 6$, $G=\mathbb F_p^\times$,
$C=(e/d)G^2$, $\eta$ is the quadratic character and $\zeta$ is a
nonidentity cube root of unity. Keep $K^2<d,e\le2K^2$ coprime,
$(de,1080p)=1$ and $\sigma=\pm1$ fixed. Write
$$
 J=\lfloor\sqrt p/2\rfloor,\quad
 S=\{\pm m/n:1\le m,n\le J,\ (m,n)=1,\ \max(m,n)>K\}\subset G .
$$
The signed reduced fractions are distinct since $2J^2<p$.
In particular $|S|\asymp p$ by the elementary coprime count.
Let $s=\mathbf1_S$, $r(g)=\sum_{j=0}^2 s(\zeta^jg)$ and
$F=r/3-s$. Extend all three by zero at $0,\infty$.

Recall the [shape and slot convention](CUBIC_LINES.md#11-the-two-copies-of-a-shape).
A shape has two rectangles
$$
 \{x,X_i\}\times\{y,Y_i\},\qquad i=1,2,
$$
with distinct row and distinct column triples in $[K,2K)$.
It comes with a primitive vector $b$ of height $O(K^2)$
and three fixed rational scalar forms, written $l,t,u$ here.
The first form occurs on both rectangles, the second on the
first, the third on the second. There are 15 labelled slots.
The first form at the common cell $z=(x,y)$ occurs twice.
A slot of scalar $a$ and cell $(v,w)$ contributes
$$
 f(P(\tau)),\qquad P(\tau)=\gamma a\tau(w-v\tau),\qquad
 f(q)=p^{-1/2}\sum_{h\in G}e_p(h+q/h).
$$
The common scale $\gamma$ is the [scale of the completed denominator](CUBIC_LINES.md#1-the-completed-denominator),
including any common adjustment for clearing the fixed rational
denominators. Use the clean product of 16 traces, zero on
inactive terms, inadmissible grids and collisions between
different slots **inside** a shape. Discard identically zero
shapes, including ones with identical slot polynomials inside
the shape.

Let $P_*$ denote an ordered pair of such shapes with their
vectors, and $W(\tau)$ the product of their two clean weights.
Polynomials in different shapes may agree. Put
$$
 \begin{aligned}
 B&=(b,z,b',z'),\quad D=xy'-x'y\ne0,\qquad c=l_{b'}/l_b,\\
 M(\tau)&=\frac{y'-x'\tau}{y-x\tau},\qquad
 T=M^{-1}\circ(g\mapsto\zeta g)\circ M,\qquad
 \tau_j(g)=M^{-1}(\zeta^j g/c),\\
 D_{P_*}&=\mathbb E_{\tau\in C} W(\tau) F(cM(\tau)),\qquad
 D^c_{P_*}=\operatorname{Cov}_{\tau\in C}(W(\tau),F(cM(\tau))).
 \end{aligned}
$$
The nonparallel part of the original $\Delta$ is
$K^{-16}\mathbb E_{d,e,\sigma}\sum_{P_*}D_{P_*}$, since each
anchored sum has a factor $K^{-4}$ in addition to the outer
$K^{-8}$. The earlier [removal of the direction mean](PARTIAL_TRIPLES.md#7-the-remaining-direction-correlation)
replaces $D$ by $D^c$ at negligible total cost.

Set $m_j=\mathbf1_C(\tau_j(g))$ and $X_j=m_j W(\tau_j(g))$,
using zero masks at $0,\infty$. The [cycle identity](PARTIAL_TRIPLES.md#7-the-remaining-direction-correlation)
gives
$$
 D_{P_*}=\frac{|S|}{|C|}\mathbb E_{g\in S}
                 \frac{X_1+X_2-2X_0}{3}.                       \tag{1}
$$
For $D^c_{P_*}$ replace $W$ by $W-\mathbb E_C W$ on all of
$C$, including the points where $W$ was zero.

## 2. A joint law on the actual fractions

For any fixed mixed polynomial moment of the traces
$f(P(\tau_j(g)))$ and the three signs $\eta(\tau_j(g))$,
the average over $S$ differs by $O(p^{-1/24+o(1)})$ from
the following model. The bound is uniform for a fixed moment,
with the evaluations at the bounded number of poles assigned
arbitrary bounded values.

1. For each distinct slot polynomial and each $j$ take an
   independent trace of a Haar $\mathrm{SU}(2)$ matrix.
   Use the same variable for repeated occurrences of a polynomial
   at the same $j$. Its odd moments vanish and moment $2h$ is
   $\binom{2h}h/(h+1)$.
2. Independently of the traces take three fair independent signs
   unless
   $$
              \frac{M(0)}{M(\infty)}=\frac{xy'}{x'y}
                        \in\{\zeta,\zeta^2\}.                   \tag{2}
   $$
   In (2) take uniform signs subject to their product being
   $\eta(y/x)$. In both cases the law is invariant under cyclic
   permutation of $j$.

The same conclusion holds for moments involving the clean
products $W(\tau_j(g))$ by using the indicated 32-fold
monomials in the model. For any one shape only $O(K^2)$
directions fail grid admissibility, by ratios of coordinates
or their differences. Distinct polynomials inside a shape can
collide at only $O(1)$ directions in total. Each $\tau_j$ is
bijective on the projective line, so the discarded proportion
is $O(K^2/p)$.

In the regular case the number $q=m_0+m_1+m_2$ of allowed
directions thus has probabilities $1,3,3,1$ divided by eight,
up to the stated error. This samples **one band element** $g$
uniformly. It imposes no extra condition on the membership of
$\zeta g,\zeta^2g$ in $S$. There is no independence assertion
conditional on $r(g)$.

The exception (2) has a direct check. The three zeros of
$\tau_j$ are $c\zeta^{-j}M(0)$ and the poles are
$c\zeta^{-j}M(\infty)$. Either all six are distinct, or the two
triples coincide as sets. In the latter case
$$
 \prod_j\tau_j(g)=\frac{y'^3-(g/c)^3y^3}{x'^3-(g/c)^3x^3}
                  =(y/x)^3.
$$
No individual function or product of two has even divisor
everywhere, since in (2) the pairing of the zeros to the
poles is a three-cycle. This gives exactly the stated sign
moments once the nonconstant quadratic twists are estimated.
There are only $K^{o(1)}$ exceptional ordered cell pairs.
Indeed $(xy',x'y)$ lies in a box of side $4K^2$ in one of
the lattices $a\equiv\zeta^{\pm1}b\bmod p$. Every nonzero
lattice vector satisfies $p\mid a^2+ab+b^2$, so the spacing
is $\gg\sqrt p$. Pack the box, then factor the two positive
products using the divisor bound.

### 2.1. Consequences for cancellation

The model mean of $W$ is the product of the moments for its
slot multiplicities. Call it $\mu$. Thus each $X_j$ has the
same model mean $\mu/2$, even in (2). By (1), and also by
using the constant weight $1$ in place of $W$,
$$
     \boxed{|D_{P_*}|+|D^c_{P_*}|\ll p^{-1/24+o(1)}} .          \tag{3}
$$
For 30 distinct polynomials there are 28 singles and two
doubles. Then $\mu=0$ and the model second moment of $W$ is
$2^2=4$. Each $X_j$ has second moment two. The mixed products
$X_iX_j$ for $i\ne j$ have zero mean, even when the signs
are constrained. Consequently
$$
   \mathbb E_{g\in S}\left(\frac{X_1+X_2-2X_0}{3}\right)^2
            =\frac43+O(p^{-1/24+o(1)}).                       \tag{4}
$$
This distinguishes cancellation over the fractions from
small individual differences.

There is a refinement useful for the data below. Write the
test as the sum of two directed differences
$(s(cM(T^i\tau))-s(cM(\tau)))/3$, $i=1,2$. Multiply either
one by any bounded function $A$ of the three class masks in
the order starting at $\tau$. Write $A_j=A(m_j,m_{j+1},m_{j+2})$
with subscripts modulo three. On reindexing, its contribution is
$$
    \frac{|S|}{3|C|}\mathbb E_{g\in S}
                   (A_{-i}X_{-i}-A_0X_0).
$$
The model means agree by cyclic symmetry. Every such $A$ is a
polynomial in the three bits and, away from zeros and poles,
$m_j=(1+\eta(e/d)\eta(\tau_j))/2$. This proves (3) separately
for each $q$, and for each choice of partner inside or outside
$C$. The estimate here combines the occupancies one and two.
Imposing $r(g)=1$ or $2$ would introduce a second height test.

## 3. A sixth moment in the plane

Here is the analytic input for the band. The starting idea is
the multidimensional Burgess shift, as in
[Pierce and Xu on short character sums at forms](https://arxiv.org/pdf/1907.03108#page=2).
We need it for a function of slope coming from tensor products
of trace sheaves. I give the moment and shift arguments for
that setting.

Suppose $\mathcal L$ is geometrically irreducible, lisse and pure
of weight zero on a dense open of $\mathbb P^1$, with bounded
complexity and bounded complement. Suppose it is geometrically
ramified at **at least two distinct points**, and has real trace
over every finite extension. These hypotheses will be checked in
Section 5. Over any such extension $\mathbb F_Q$ let
$$
 L(v)=\operatorname{tr}(\mathrm{Frob}_{[v]}\mid\mathcal L),
 \qquad [v]=[v_1:v_2],
$$
zero at the origin and off the open. Use the corresponding
geometric Frobenius over $\mathbb F_Q$. In particular $L(av)=L(v)$
for every $a\ne0$. All complexity constants below may depend on
the fixed moment being studied.

For $s=2,4,6$ and a tuple $\mathbf h$ of $s$ plane vectors put
$$
 T_s(\mathbf h)=\sum_{v\in\mathbb F_Q^2}\prod_{i=1}^s L(v+h_i).
$$
For even $s,t$ we have
$$
       \sum_{\mathbf h}|T_s(\mathbf h)|^t
         =\sum_{\mathbf v}|T_t(\mathbf v)|^s .                 \tag{5}
$$
In fact expand the real powers, interchange the two Cartesian
products of sums and transpose the array $L(v_j+h_i)$. It is
important that the two sides use the same function and that
these identities hold over all extensions.

### 3.1. Two elementary strata

For $h_1\ne h_2$,
$$
                       |T_2(h_1,h_2)|\ll Q .                   \tag{6}
$$
Off the line through the two centers $-h_i$, the slopes from
these centers parametrize pairs of distinct directions, neither
equal to that line's direction. Two nonparallel lines through
their prescribed centers meet at a unique point. Restoring
the missing $O(Q)$ pairs and allowing the line itself costs
$O(Q)$. The complete product is the square of a projective
line sum of size $O(\sqrt Q)$ by geometric irreducibility,
nontriviality and the trace formula with the Riemann hypothesis.
The diagonal has size $O(Q^2)$ per tuple.

For $s=4,6$ there is a bounded union $E_s$ of linear subspaces
of dimension at most $s$ in the $2s$ shift coordinates such that
$$
          |T_s(\mathbf h)|\ll Q^{3/2}\qquad
                   (\mathbf h\notin E_s).                      \tag{7}
$$
Choose two different geometric ramification directions of
$\mathcal L$. For each direction group the centers by the
parallel lines of that direction through them. If both groupings
have no singleton, each has at most $s/2$ blocks. Two independent
linear projections give coordinates on the plane, so at most
$s$ coordinates can be chosen freely for any fixed two
partitions. Take the union of those loci for $E_s$.

Otherwise there is a translated ramification line belonging
to a single factor. Work on the common lisse open in the plane.
Each individual pullback is geometrically irreducible there.
Before removing the other bad lines the slope map away from
its center is a $\mathbb G_m$ bundle, and further restriction
to a dense open preserves the monodromy image. Along the
generic point of the singleton line the distinguished pullback
has nontrivial inertia, by the local slope coordinate, and
all other factors are unramified. Indeed their lines of the
same direction are distinct, and lines of different directions
cannot contain this generic point.

In particular the tensor has no geometric coinvariant. A
nonzero invariant functional would embed the irreducible
distinguished representation into the dual of the remaining
tensor, on which that inertia is trivial. Thus the top
compactly supported cohomology in degree four vanishes.
The trace formula and weights give (7). Extension by zero
makes the sum on this open precisely $T_s$. We use the
trivial $O(Q^2)$ on $E_s$.

### 3.2. Two uses of moment stratification

For clarity, the geometric inputs here are the
[trace and stratification theorems of Fouvry, Kowalski, Michel and Sawin](https://arxiv.org/pdf/2511.09459v4#page=13),
in particular [Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14).
View $T_s$ as the trace of the compact direct image to
$\mathbb A^{2s}$ of the translated tensor product on
$\mathbb A^2\times\mathbb A^{2s}$. The projection first
sums over $v$. Pullback, extension by zero, tensor product
and this direct image have bounded complexity by
[Quantitative sheaf theory, Theorem 6.8](https://arxiv.org/pdf/2101.00635#page=30).
The maps have bounded degrees, the input is pure of weight zero
and the resulting complex is mixed of integral weights.
The same bounds control the Betti numbers in (6) and (7).

For a $2m$-th moment bounded by $O(Q^A)$ over all extensions,
Theorem 2.4 puts the locus outside of which the sum is $O(Q)$
in dimension at most $\lfloor A\rfloor-3m$, with bounded total
degree. Use the weight-three stratum.

* By (5) and (6),
  $\sum |T_4|^2=\sum |T_2|^4\ll Q^4Q^4+Q^2Q^8\ll Q^{10}$.
  Hence $T_4$ is $O(Q)$ off a locus of dimension at most seven.
* Combine that bound with (7) for $s=4$. Then
  $$
     \sum |T_6|^4=\sum |T_4|^6
          \ll Q^8Q^6+Q^7Q^9+Q^4Q^{12}\ll Q^{16}.
  $$
  This time $m=2$, so $T_6$ is $O(Q)$ off a locus of
  dimension at most ten.

Now $Q=p$. A bounded-degree locus of dimension at most $a$
meets a Cartesian grid of side $H$ in $O(H^a)$ points.
For an irreducible positive-dimensional component slice by
a nonconstant coordinate and induct on the dimension, using
the degree bound for each slice. This also covers geometric
components defined over extensions.

Let $H=\lfloor p^{1/4}\rfloor$, $\mathcal H=[1,H]^2\cap\mathbb Z^2$.
For any complex $|c_h|\le1$ expand the sixth power, then
bound the coefficients in the expansion by one. Using the
two strata and $E_6$ gives
$$
 \boxed{\sum_{v\in\mathbb F_p^2}
     \left|\sum_{h\in\mathcal H}c_h L(v+h)\right|^6
       \ll pH^{12}+p^{3/2}H^{10}+p^2H^6\ll pH^{12}.}           \tag{8}
$$
In particular the shifts can be in a short two-dimensional
box. Using only the complete sixth moment with arbitrary
shifts would lose the needed estimate on this box.

## 4. A bound for the reduced fractions

Let $\mathcal X=[1,X]^2\cap\mathbb Z^2$ with $X\le J$. I claim
$$
             \left|\sum_{v\in\mathcal X}L(v)\right|
                    \ll p^{5/24+o(1)}X^{3/2}.                 \tag{9}
$$
For $X<H$ use the trivial bound. Otherwise put
$A=\lfloor X/H\rfloor$. For each $1\le a\le A$ translate by
$ah$ and average over $h\in\mathcal H$. By homogeneity the
original sum is exactly
$$
 \frac1{AH^2}\sum_{a=1}^A
     \sum_{x\in[-X,X]^2\cap\mathbb Z^2}
     \sum_{\substack{h\in\mathcal H\\ x+ah\in\mathcal X}}
                       L(a^{-1}x+h).
$$
The new restriction on $h$ is a rectangle, possibly empty.
Let $U(v)$ be the maximum absolute sum of $L(v+h)$ over
subrectangles of $\mathcal H$. Then
$\sum_v U(v)^6\ll p^{1+o(1)}H^{12}$.
Indeed expand each interval indicator on $\mathbb Z/H$.
At frequency $j$ its normalized coefficient is bounded by
$O(1/(1+\min(j,H-j)))$ for $0\le j<H$, uniformly in both
endpoints, by the geometric series. Take products of these
envelopes, apply the triangle inequality in $\ell^6$ and
use (8) for each additive phase. The envelope sum is
$O(\log^2(2H))$ even when the maximizing box varies with $v$.

For $\nu(v)=\#\{(a,x):a^{-1}x=v\}$ in the displayed ranges,
$$
               \sum_v\nu(v)\ll AX^2,\qquad
               \sum_v\nu(v)^2\ll AX^2.
$$
For the second, the congruence $a'x=ax'$ lifts to integer
equality since $2AX<p$. Write $(a,a')=d_0(u,v_0)$ with
coprime entries and $R=\max(u,v_0)$. Then $(x,x')=(u w,v_0 w)$
for one integer vector $w$ with $|w|_\infty\le X/R$. Sum
$O(R)(A/R)(1+X/R)^2$ over $R\le A\le X$.

Hölder with exponents $3/2,6,6$ bounds the translated average by
$$
 \frac{(\sum\nu)^{2/3}(\sum\nu^2)^{1/6}(\sum U^6)^{1/6}}{AH^2}
   \ll p^{1/6+o(1)} X^{5/3} A^{-1/6}
   \ll p^{5/24+o(1)} X^{3/2}.
$$
This proves (9). Möbius inversion for the coprimality
condition replaces $X$ by $\lfloor X/d_0\rfloor$ with
coefficient $\mu(d_0)$, since $L(d_0 w)=L(w)$.
The resulting $d_0^{-3/2}$ is summable. Treat the other
sign by reflecting one coordinate, and subtract the square
of side $K$ from the square of side $J$. Division by $|S|$
now gives
$$
    \boxed{\left|\mathbb E_{g\in S}L(g,1)\right|
        \ll p^{5/24+o(1)} J^{3/2}/p\ll p^{-1/24+o(1)}.}       \tag{10}
$$

## 5. Applying the band estimate to Kloosterman products

Work on the common open of the $g$-line with all poles, zeros
of inputs and branch points of the quadratic characters removed.
Its complement has bounded size. Identical polynomials within
one position $j$ are grouped before taking tensor powers.

For fixed $j$ the distinct $P(\tau_j(g))$ have product
geometric group $\mathrm{SL}_2$ in the sense of one factor
per polynomial. This follows from the
[quadratic input argument](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
by the fractional linear change of variable $\tau_j$.
For different $j$ the poles
$c\zeta^{-j}M(\infty)$ are distinct and nonzero. The
rank-two Kloosterman sheaf has breaks $1/2$ at infinity
and one nontrivial unipotent block at zero, as in the
[local data used there](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs).
The double pole of $P(\tau_j)$ doubles the breaks by tame
pullback. This is wild ramification even projectively. The
geometric determinant is trivial and the scalar subgroup
of $\mathrm{SL}_2$ has order two, so wild inertia in odd
characteristic cannot act just by scalars here. At this
pole each other position is lisse or tame. Thus no rank-one
twist identifies factors in different positions. By the
[product criterion of Fouvry, Kowalski and Michel](https://arxiv.org/pdf/1405.2293#page=10)
we have the full product group across all positions.

Use the weight-zero normalization of the rank-two sheaf,
adjusting the constant sign to give $f$. Its determinant is
trivial also arithmetically. For instance the normalized
determinant is geometrically constant, and a pair of eigenvalues
of modulus one with real nonzero sum has product one. There
is such a point on the original multiplicative line since
$\sum_{q\ne0} f(q)=1/\sqrt p$. The real trace convention
persists over extensions by conjugating the defining sum
and replacing $h$ by $-h$. The normalization uses a constant
Frobenius scalar of weight $-1$ before the fixed sign adjustment.

Expand any fixed monomial in the traces by decomposing the
tensor powers into symmetric powers. In the representation
ring the rule is
$V\otimes\operatorname{Sym}^h V=\operatorname{Sym}^{h+1}V
\oplus\operatorname{Sym}^{h-1}V$ for $h\ge1$ with $V$ the
standard two-dimensional representation. The multiplicity of
the trivial representation counts paths from zero back to zero
by steps $\pm1$ staying nonnegative, giving the moments in
Section 2. Trivial summands give the actual constant one.
Include any desired product of signs as a rank-one twist,
reducing their exponents modulo two on the open.

Every term with at least one **positive** symmetric power is
geometrically irreducible by the product group, also after
the rank-one twist. It has at least two ramification points.
Indeed a selected polynomial $A\tau(\tau-B_0)$ has distinct
simple roots $0,B_0$. Their inverse images under $\tau_j$
have nontrivial unipotent inertia on the selected factor and
on every positive symmetric power of it. Tensoring with the
remaining factors cannot make this inertia trivial. A tensor
product of invertible linear maps can be scalar only if each
map is scalar. The trace is real over extensions because the
symmetric power characters are real polynomials in the
normalized rank-two trace. The maps of degree at most two,
bounded number of factors, and fixed symmetric powers give
bounded complexity, using the same operations as in Section 3
and that a direct summand inherits the complexity bound.

For terms with all symmetric powers zero, the only possible
variation is a quadratic character of a product of the
$\tau_j$. Apart from the constants identified in Section 2,
each such product has at least two odd valuations, hence at
least two geometric ramification points for its Kummer sheaf.
Thus (10) applies to every nonconstant term. Restoring the
bounded complement costs $O(1/p)$ on the band. This proves
the joint moment statement and (3)–(4).

## 6. Summing over selected pairs

There is a separate way to pass from the fixed-pair problem to
a sum over many pairs. For each block $B=(b,z,b',z')$ with
$D\ne0$, let $f_B$ be any test on $C$ of absolute value at
most one, common to that block. It can depend on the fixed
denominator pair and sign. For any collection $\mathcal A$
of $M_*$ distinct expanded pairs,
$$
 \boxed{ K^{-16}\sum_{P_*\in\mathcal A}
      |\mathbb E_C W_{P_*}(\tau)f_B(\tau)|
      \ll K^{-9}\sqrt{M_*}+K^{-17}M_*.}                       \tag{11}
$$
This takes absolute values **after** the signed direction
average. A bounded change in the test bound costs a constant.
In particular use $F(cM)$, either $F\mathbf1_{r=j}$, or any of
the class splits in Section 2.1, and subtract its own mean
for covariance. One can choose the collection separately at
each $d,e,\sigma$. For $M_*\le K^{17-\epsilon}$ the right
side is $o(1)$. Applying only (3) termwise would give
$K^{-16-1/6+o(1)}M_*$ for the combined signed test.

### 6.1. Counting even multiplicities

Fix $B$ and a pair $P_*$ in it. For another pair $Q_*$ in the
same block,
$$
            |\mathbb E_C W_{P_*} W_{Q_*}|\ll p^{-1/2}
                             \ll K^{-2}                        \tag{12}
$$
unless every slot polynomial in the four shapes has even
total multiplicity. Indeed an odd tensor power of one
independent rank-two factor has no trivial constituent. Use
the [complete quadratic trace estimate](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
with this observation and tensor length 64. The quadratic
twist used for the class cannot restore an invariant of the
connected product. The grid and cleanliness exceptions have
cost $O(K^2/p)$ as before.

**Claim.** For fixed $B,P_*$ only $O(K^2)$ choices of $Q_*$
can have all multiplicities even.

Remove the double slot of each shape for this parity test.
There remain 56 singleton occurrences. Pair identical
polynomials in any perfect matching, of which there are a
bounded number to consider. Within each shape the 14
polynomials are distinct. Matching a slot of scalar $a$ at
$(v,w)$ to one of scalar $a'$ at $(v',w')$ requires
$$
                       av=a'v',\qquad aw=a'w'.
$$
All scalars here are fixed nonzero elements. The unknowns
are the eight private coordinates of $Q_*$, four rows and
four columns. The relations join rows to rows and columns
to columns by nonzero proportionalities, or fix a coordinate
using the known $P_*$ or either anchor. In each connected
component a single coordinate determines all others. A
component connected to a fixed value has at most one solution.
Each remaining free component costs at most $K$ choices.

Every private row occurs in four singleton slots, and the same
is true of a private column. In a free component the four
incidences at each vertex must all go to the other shape of
$Q_*$. Thus it is bipartite with equal numbers of vertices
in the two shapes, counting edges with multiplicities. In
particular each free component uses at least two vertices.

Suppose there were three or more free components. Interchange
rows and columns if needed so that two are row components.
All four private rows are now free in two pairs. The free
columns comprise either two or four vertices.

* If just two columns are free, write $Y,Y'$ for them and
  $X,X'$ for the private rows of their respective rectangles.
  A singleton at $(X,Y)$ must match one at $(X',Y')$ since
  the partner column is forced and the partner row must be
  private. Thus $X,X'$ are paired and $X'/X=Y'/Y$. Both
  slots at the private corner map to that corner. The slots
  at $(X,y)$ must then match at $(X',y')$ and those at
  $(x,Y)$ at $(x',Y')$. Hence
  $y'/y=X'/X=Y'/Y=x'/x$.
* If all columns are free, each slot at a private row and
  anchor column has to match one of the same kind in the
  other shape. Matching a private coordinate to an anchor
  would fix it. The four column coefficients at these slots
  form the multiset $y\{l,l,t,u\}$, equal to
  $y'\{l',l',t',u'\}$. The three scalar values in each
  shape are distinct by cleanliness at the anchor. The
  unique repeated coefficient gives $yl=y'l'$. Applying
  the same argument to the four slots at the anchor row
  gives $xl=x'l'$.

Either way $D=0$ in the field, impossible since the nonzero
integer determinant is $O(K^2)<p$ for large $K$. This leaves
at most two free components, proving the claim. In the
parallel case two identical shapes in $Q_*$ can instead
have all four private coordinates free.

### 6.2. The Gram estimate

In a block with $L_B$ selected pairs, choose unit coefficients
to align the signed averages. Cauchy in $\tau$, expansion of
the resulting square, (12), and the claim give
$$
 \sum_{P_*\ {\rm selected\ in}\ B}
         |\mathbb E_C W_{P_*}f_B|
    \ll (K^2 L_B+K^{-2} L_B^2)^{1/2}
    \le K\sqrt{L_B}+K^{-1}L_B .
$$
There are $O(K^{12})$ blocks since each vector has $O(K^4)$
choices and each common cell $K^2$. Sum by Cauchy in $B$
and normalize by $K^{-16}$ to obtain (11).

### 6.3. A family of nearly matching inputs

After clearing the fixed scalar denominators, attach the
integer coefficient pair $(av,aw)$ to each slot. Fix any set
of $U$ differences in $\mathbb Z^2$. Select pairs in which
some slot in the first shape and some slot in the second
have coefficient difference in that set. There are at most
$UK^{16+o(1)}$ selected pairs. Indeed the first shape with
vector costs $O(K^{10})$. Fix both slot names and the
difference. The second coefficient pair is prescribed, with
nonzero entries of size $O(K^3)$ if feasible. Its common
scalar divides either entry, giving $K^{o(1)}$ choices and
then a prescribed cell. There are $O(K^2)$ lifts of the
scalar to the second vector and $O(K^4)$ completions of
that cell to the second shape.

Consequently any $U\le K^{1-\epsilon}$ prescribed differences
give negligible total cost in (11). This includes a square
of differences of radius $K^{1/2-\epsilon}$ around zero.
These are differences of coefficient pairs before evaluation
in $\tau$. The statement does not classify close numerical
values at one direction.

## 7. Numerical and formal checks

The [calculation](checks/direction_cycles.py) recomputes the
ordered common-cell pairs at every allowed direction, using
the same short scales and the same factor 256 in squared
quantities as the [previous table](checks/partial_triples_by_det.csv).
For $a=y-\tau x$ and $b_0=y'-\tau x'$, the partner $T^i\tau$
has homogeneous coordinates
$$
       [\,y'a-\zeta^i y b_0 : x'a-\zeta^i x b_0\,].
$$
The quadratic character of the product of these coordinates
tests the class, including the zero result at $0,\infty$.
Reversing the ordered pair inverts the ratio and interchanges
the two partners. Since the band is closed under inversion,
the aggregated $W_1,W_2$ columns of the
[archive](checks/direction_cycles_classes.csv) agree. They
are the sums of $X_1,X_2$ in (1), including normalization
and the archive factor. The calculation also accumulates
the two directed differences directly, split by the partner
class, and checks their agreement for each class size. Recomputing
the determinant table verifies all 251 earlier rows in the
three runs. The nonparallel totals agree by occupancy.

At $K=8$, $p=4099$ the nonparallel contribution in units
of $10^{-9}$ is as follows. These are signed sums before
subtracting the product of means.

| Band occupancy | Partner in class | Partner outside | Total |
| --- | ---: | ---: | ---: |
| 1 | −1.245290 | −2.749608 | −3.994898 |
| 2 | 2.266646 | 2.778422 | 5.045068 |
| Both | 1.021356 | 0.028814 | 1.050170 |

An alternative split of that same total by the number of
directions in the class gives

| Allowed directions | Partner in class | Partner outside | Total |
| --- | ---: | ---: | ---: |
| 1 | 0 | 3.275672 | 3.275672 |
| 2 | 1.897201 | −3.246859 | −1.349657 |
| 3 | −0.875846 | 0 | −0.875846 |

The small net contribution from crossing the boundary here
comes from substantial opposing terms. At $K=5,6$ the outside
totals are $-492.657104$ and $-32.376700$ in the same units,
respectively. The samples give no evidence for a uniform rate.
The earlier $K=8$ product of means is $0.032572$, leaving
$1.017598$ for the covariance.

The [tests](checks/test_direction_cycles.py) check direct
projective inversion, the signed fraction list, an asymmetric
rotation, the exceptional sign constraint at $p=631$ with
$(z,z')=((5,6),(7,9))$, centered and uncentered transposition,
moment exchange, translated boxes, free components on a small
grid and recovery of the archived sums. They regenerate the
$K=5$ table. To reproduce the full table and run the checks
from this directory use

```text
python -B checks/direction_cycles.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[MixedDirectionCycles.lean](BitstringSieve/MixedDirectionCycles.lean)
proves finite identities for the weighted cycle and the edge
split, the partner coordinates and pole separation, the
variance implication, moment exchange, translation and scaling,
the Gram inequality, the bound by row and column masses and
exponent arithmetic. The trace estimates,
stratification, shift bounds, matching count and resulting
asymptotics are outside Lean.

## 8. The full family and the diagonal of a second moment

At $M_*\asymp K^{20}$, (11) gives only $O(K+K^3)$ after
normalization. The $K^3$ term comes from taking absolute
values of the off-diagonal entries in (12). The signed
band estimate (3) alone also falls short.

There is a useful gain for the **whole family** if we now
return to the original short denominator average and take
it **before squaring**. Let $\omega=(\gamma,C,\tau)$ have
the original law, of mass $\pi_\omega$, merging equal
samples. Then
$$
                       \max_\omega\pi_\omega\ll K^{-6}.        \tag{13}
$$
In fact the number of admissible $(d,e)$ is $\asymp K^4$.
This follows by Möbius inversion for their gcd, counting
numbers coprime to 1080 in each resulting interval. The
main term is a positive constant times $K^4$ by the
convergent Euler product and the error is $O(K^2\log K)$.
Each prescribed $\gamma$ has at most three possible $e$
per sign, by the cubic congruence and $2K^2<p$. There are
$O(K^2)$ possible $d$, and a prescribed $\tau$ costs
$1/|C|\ll K^{-4}$. This proves (13).

Use the anchored normalization
$a_i(\omega)=K^{-4}\sum_{X\ {\rm anchored\ at}\ i}w_c(b,X)$
for $i=(b,z)$, with the original zero conventions. For each
nonparallel block $B=(i,i')$ put
$$
 \begin{aligned}
 Y_B(\omega)&=a_i(\omega)a_{i'}(\omega)
    \left(F(cM(\tau))-\mathbb E_{v\in C}F(cM(v))\right),\\
 \mathcal S&=K^{-4}\sum_B\big(\mathbb E_\omega Y_B(\omega)\big)^2.
 \end{aligned}
$$
Cauchy over $O(K^{12})$ blocks and the
[earlier reduction](PARTIAL_TRIPLES.md#7-the-remaining-direction-correlation)
with $R=0$ give
$$
            |\Delta(F)|\ll K^{-1/27+o(1)}+\sqrt{\mathcal S}.    \tag{14}
$$
Indeed the covariance term there is $K^{-8}\sum_B\mathbb E Y_B$.
Controlling $\mathcal S$ is sufficient and potentially stronger
than controlling $\Delta(F)$.

**The exact diagonal in $\mathcal S$ costs $O(K^{-7/6})$.**
More generally, choose any relation $\mathcal E_B$ between
two samples for each block, with at most $L$ partners for each
sample in either order. For independent samples $\omega,\omega'$,
$$
 K^{-4}\sum_B\mathbb E_{\omega,\omega'}
        \mathbf1_{\mathcal E_B} |Y_B(\omega)Y_B(\omega')|
                   \ll L K^{-7/6}.                            \tag{15}
$$
To prove it, each row and column of the relation has partner
probability at most $O(LK^{-6})$. Bound the product by the
average of the squares. Then use
$$
 \begin{aligned}
  \sum_B\mathbb E Y_B^2
   &\ll \mathbb E\big(\sum_i |a_i|^2\big)^2
    \ll K^6\mathbb E\sum_i |a_i|^4\\
   &\ll K^6\mathbb E\sum_i |a_i|^3 \ll K^{6+17/6}
 \end{aligned}
$$
by boundedness and the [anchored third moment](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging).
Multiplying by $K^{-4}LK^{-6}$ gives (15).
The proof uses only boundedness of the centered test here.

For example, one can remove **all three** relations
$\tau'=T^j\tau$ at the same scale $\gamma'=\gamma$.
One can even allow $\gamma'/\gamma$ in any prescribed list of
$K^{7/6-\epsilon}$ units depending on $B$. Each map $T^j$ is
bijective projectively, and a valid direction determines its
square class. Thus the partner count in either order is
at most three times the list size. This includes short
relative denominator ratios $e'/e$ of rational height
at most $K^{7/12-\epsilon}$, since $\gamma'/\gamma=\pm(e/e')^3$.
The relation must control **both** scale and direction. The
argument does not remove $\tau'=\tau$ for arbitrary scales.

The next target is the signed sum
$$
 K^{-4}\sum_B\mathbb E_{\omega,\omega'}
     \mathbf1_{(\omega,\omega')\notin\mathcal E_B}
                Y_B(\omega)Y_B(\omega')=o(1)                  \tag{16}
$$
for one such choice of relations. Equations (14)–(15) would
then give $\Delta(F)=o(1)$. The two samples in (16) carry
the same physical anchors and the same two primitive vectors.
It remains to control how the two centered height tests
correlate with those four anchored sums.

### 8.1. A direct check of the second moment

The [second calculation](checks/direction_moment.py) keeps
the full vector index until after squaring each block mean.
For fixed $\tau$ let $A$ be the matrix of the $a_i$, with
rows indexed by distinct scales, and $P$ the diagonal matrix
of their **joint** masses with this $\tau$. The contributions
to the block means use $A^\top P A$ entrywise multiplied by
the centered test matrix. The diagonal in (15) instead uses
$(A^{\circ 2})^\top P^2 A^{\circ 2}$ multiplied by the entrywise
square of that test, where $\circ 2$ denotes entrywise squaring.
Accumulating squares of the first matrices before summing over
$\tau$ gives the contribution of equal directions. The tests
also check these formulas by explicitly enumerating sample
pairs in a small example.

The [results](checks/direction_moment.csv) below use units
of $10^{-12}$, without any factor of 256 in $\mathcal S$.
The separate covariance column in the CSV restores that
factor for comparison with the earlier determinant table.

| $K$ | $\mathcal S$ | Same sample | Same direction, other scale | Different directions |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 1505.918200 | 1475.503533 | −0.117837 | 30.532504 |
| 6 | 374.623307 | 372.570723 | −0.036098 | 2.088682 |

The two rightmost columns are signed. The large share of
the exact diagonal at these two sizes is a finite observation.
Both primes have composite $(p-1)/6$. To regenerate this
smaller table run `python -B checks/direction_moment.py`.

The [next estimate](DIRECTION_LAGS.md) removes the restriction
on scale ratios for $K^{7/12-\epsilon}$ partner directions per
direction in both orders. It also improves the parallel error in
(14) and separates the same-triple part of the second moment
from the remaining signed correlation.
