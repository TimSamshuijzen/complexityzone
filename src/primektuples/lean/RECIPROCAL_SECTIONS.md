# Reciprocal hyperplane sections for two rectangles

The [question at the end of the distinct-rectangle study](DISTINCT_RECTANGLES.md#8-checks-and-the-next-question)
has a positive answer by the argument below. For **every squarefree**
$q$ in that setting,
$$
  \boxed{\displaystyle V(q,K)\ll_\epsilon q^\epsilon
                       (q^{-1}+K^{-4}).}                     \tag{1}
$$
For a prime the factor $q^\epsilon$ can be omitted. This gives
$\mathbb E_{\rm sel}|T_{\rm dist}|\ll K^{-1}$ for the arithmetic
sample at a prime $q\asymp K^4$.

Two facts make this possible. An ordinary double point of a
four-dimensional section contributes an extra cohomology class
upon resolution. Its largest point-count term cancels when we
return to the original section. This leaves an exceptional set
of codimension at least two. Also, even after fixing all four
nonzero side differences, the exceptional set still imposes
a condition on the four starting positions. This last assertion
is useful when combining several primes.

Sections 2 to 6 give the argument for (1), including the
geometric inputs. Section 7 applies the earlier analytic
reductions. These are mathematical proofs proposed for review.
The [Lean module](BitstringSieve/MixedReciprocalSections.lean)
checks parts of the algebra and the exponents.

## 1. Notation and consequences

Use [the earlier definitions and sample](DISTINCT_RECTANGLES.md#2-the-second-moment-to-be-estimated).
Thus $I$ consists of $\asymp K$ consecutive positive integers of
size $O(K)$, $K\ge1$, and
$$
 f_q(s)=q^{-1/2}\sum_{a\bmod q}^* e_q(a+s\bar a),
 \qquad e_q(b)=\exp(2\pi i b/q).
$$
For one rectangle average $\prod_{i,j=1}^2 f_q(ux_i+vy_j)$
over four independent draws from $I$ to obtain $T_q(u,v)$.
Insert the indicator of $x_1\ne x_2$, $y_1\ne y_2$ in the
integers with the same denominator $|I|^4$ to get $T_{\rm dist}$.
Set $T_{\rm rep}=T_q-T_{\rm dist}$ and
$$
         V(q,K)=q^{-2}\sum_{u,v\bmod q}^* T_{\rm dist}(u,v)^2.
$$
Stars impose unit conditions. The sums are real.

At a prime $q\asymp K^4$ the specified sample has $\asymp K^6$
triples and bounded multiplicity in $(u,v)$. Hence its mean
square is $O(K^2 V)=O(K^{-2})$. Cauchy, the Weil bound for
$T_{\rm rep}$ and positivity of $T_q$ give
$$
 \boxed{\displaystyle
 \mathbb E_{\rm sel}|T_{\rm dist}|\ll K^{-1},\qquad
 \mathbb E_{\rm sel} T_q^{1/4}\ll K^{-1/4}.}                   \tag{2}
$$
We now reach the exponent of the repeated coordinates.
The bound alone does not determine the leading constant.

In the notation and under the hypotheses of
[the previous range statements](DISTINCT_RECTANGLES.md#1-consequences),
the new open upper limits are

| Estimate | Old upper limit | New upper limit |
| --- | ---: | ---: |
| Original signed rows, or fixed positive partner $c$, in $\delta$ | $373/3921$ | $8/81$ |
| Separate absolute errors for each $m,c$, uniform in the allowed scales, in $\delta$ | $613/8913$ | $2/29$ |
| [Prescribed three-prime representation](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors), $c=1$, in $\beta$ | $1034/1887$ | $11/20$ |

In particular the sum of absolute row errors with the original
Möbius weight inside the absolute value saves a power for
$D=mr\le X^{1+\delta}$, $0<\delta<8/81$. The signed tail on
longer steps remains open. This leaves the final prime-tuple
hypothesis unresolved.

## 2. A local statement and a point count

Use two blocks of indices $\{1,2\}$ and $\{3,4\}$ with four
rows and four columns in total. List the eight corners
$L_i=(a_i,b_i)^{\mathsf T}$ given by $(x_j,y_k)$ within the
two blocks. Write $L$ for their $2\times8$ matrix and put
$$
 C_p=\sum_{u,v\in\mathbb F_p^\times}
                  \prod_{i=1}^8 f_p(u a_i+v b_i).
$$
Call the parameters **good** if the eight row and column
coordinates are nonzero and both pairs in each block are
distinct. In each of the four pairs use the first coordinate
as origin and second minus first as difference.

**Local assertion.** On the good open set there is a constructible
exceptional set of bounded complexity, with

* dimension at most six in the eight parameters,
* dimension at most three in the four origins for **every**
  fixed tuple of nonzero differences,

such that $|C_p|\ll p$ off this set. Dimensions here and below
are geometric. We may assume $p>128$ and absorb the other primes
in the constant using $|C_p|\le 2^8p^2$.

### 2.1 Orthogonality

Restoring both axes costs $O(p)$ by Weil. In the complete
sum $C_p^{\rm all}$ invert the eight summation variables,
writing them in the form $1/w_i$. Orthogonality gives
$$
 C_p^{\rm all}=p^{-2}
  \sum_{\substack{w_i\ne0\\Lw=0}} e_p\left(\sum_i 1/w_i\right)
          =p^{-2}\big(p\,\#Z-\#U\big).                        \tag{3}
$$
Here and below counts are over $\mathbb F_p$. Inside the
projective torus in $\mathbb P^7$ use coordinates $z_i=1/w_i$,
and define
$$
 U=\left\{\sum_i L_i/z_i=0\right\},\qquad
 H=\left\{\sum_i z_i=0\right\},\qquad Z=U\cap H.
$$
Indeed, the sum on a scaling orbit is $p-1$ on $Z$ and $-1$
otherwise. In $w$ coordinates $U$ is open in a projective
five-space. Each block alone spans the plane, so no coordinate
vanishes identically on the kernel. In particular $U$ is
smooth of dimension five. We will need
$$
                       p\,\#Z-\#U=O(p^3).                    \tag{4}
$$

## 3. Why ordinary double points are allowed

Let $j:U\to\mathbb P^7$, $i:H\to\mathbb P^7$ and $j_H:Z\to H$
be the inclusions. Use geometric étale cohomology with
$\mathbb Q_\ell$ coefficients, $\ell\ne p$, with geometric
Frobenius acting. Write $\Lambda$ for the constant sheaf.
We prove (4) under two conditions.

1. The base-change map $i^*Rj_*\Lambda\to Rj_{H*}\Lambda$ is
   an isomorphism.
2. The section has dimension four and is smooth except for
   boundedly many ordinary quadratic singularities.

We verify the first condition in Section 4 and the second in
Section 5. The first is automatic in the torus since $U$ is
closed there. Its purpose is to control the boundary.

### 3.1 Restriction in low degrees

Write $A=\mathbb P^7\setminus H\simeq\mathbb A^7$ and
$j':U\setminus Z\to A$. Localization for $Rj_*\Lambda$,
properness of projective space and condition 1 give an exact
sequence
$$
 \cdots\longrightarrow H_c^k(A,Rj'_*\Lambda)
 \longrightarrow H^k(U)\longrightarrow H^k(Z)
 \longrightarrow H_c^{k+1}(A,Rj'_*\Lambda)\longrightarrow\cdots .
$$
By Verdier duality the dual of the first group is
$H^{10-k}(A,j'_!\Lambda)(5)$, since $U\setminus Z$ is smooth
of dimension five. Extension by zero for a locally closed
immersion is exact. The resulting sheaf is supported on a
closed subset of dimension at most five in affine space.
[Artin's affine vanishing theorem](https://math.stanford.edu/~vakil/files/asnnov13s.pdf#page=13)
applied over the algebraic closure thus gives zero for $k<5$.
One can first apply it with finite coefficients and pass to
the limit by finiteness. Hence
$$
            H^k(U)\simeq H^k(Z) \quad (k<4)                  \tag{5}
$$
compatibly with Frobenius. This uses ordinary cohomology of
the possibly singular section.

### 3.2 Resolving the nodes

Blow up the reduced singular locus $P$ of $Z$, obtaining
$\widetilde Z$ with exceptional divisor $E$. Locally the
equation starts with a nondegenerate quadratic form in five
variables. Dividing by the square of the exceptional parameter
in each blowup chart gives a smooth strict transform along
the smooth projectivized tangent cone. Thus $\widetilde Z$ is
smooth of dimension four, with a smooth quadric threefold
above each geometric node. The normal bundle of each such
divisor is $\mathcal O(-1)$.

A smooth quadric threefold over the algebraic closure has one
Tate class in each of degrees $0,2,4,6$ and no odd cohomology.
For example in the split equation $XY+UV+W^2=0$, the open
$X\ne0$ is affine three-space. The complement is the cone
on a smooth conic, giving cells of dimensions zero, one and
two. Powers of the hyperplane class generate since its top
intersection is two. In particular these classes are defined
over the residue field of the node.

Proper base change gives the exact sequence
$$
 \cdots\to H^k(Z)\to H^k(\widetilde Z)\oplus H^k(P)
       \to H^k(E)\to H^{k+1}(Z)\to\cdots .
$$
Indeed the cone of $\Lambda_Z\to R\pi_*\Lambda_{\widetilde Z}$
for the blowup $\pi$ is supported on $P$ and there is the
cone for $E\to P$. The degree-zero map from $P$ to $E$ is
an isomorphism on cohomology. The degree-two restriction from
$\widetilde Z$ to $E$ is onto, since the divisor classes
restrict to the negatives of the individual hyperplane classes.
There is therefore no new class in degree three. Combining
with (5), in the Grothendieck group of Frobenius modules
$$
 [H^k(\widetilde Z)]=[H^k(U)]+
       \mathbf1_{k=2}[H^0(P)(-1)]\qquad (0\le k<4).           \tag{6}
$$

### 3.3 The cancellation

Apply the trace formula to the two smooth varieties. By
Poincaré duality, the terms of $p\,\#\widetilde Z$ of
compactly supported degree $8-k$ cancel those of $\#U$ of
degree $10-k$ for $0\le k<4$, up to the extra term in (6).
Indeed in both cases the trace on the dual of ordinary
$H^k$ has multiplier $(-1)^k p^5$. The extra term contributes
$+p^4\#P$ since the dual of the permutation representation
has the same trace. All remaining terms are $O(p^3)$ by
[Deligne's weight bound for compact supports](https://www.math.columbia.edu/~kyc2130/Weil_II__perverse_sheaves.pdf#page=2),
using degrees at most four on $\widetilde Z$ and at most
six on $U$.

The Betti numbers are uniformly bounded. In a torus chart,
add inverse variables to obtain affine presentations of $U,Z$
of bounded degrees in bounded dimension. Apply for instance
[Wan and Zhang, Theorem 1.1.2](https://arxiv.org/pdf/2501.12623#page=2).
For $\widetilde Z$ use the compact-support exact sequences
for the common open complement and the bounded exceptional
fibres.

Each rational node has $1+p+p^2+p^3$ rational points above
it. A nonrational node contributes none. Consequently
$$
 \begin{aligned}
 p\,\#Z-\#U
   &=p^4\#P-p(p+p^2+p^3)\#P+O(p^3)\\
   &=-(p^3+p^2)\#P+O(p^3)=O(p^3).
 \end{aligned}
$$
This proves (4). In particular a hypersurface of parameters
giving ordinary nodes need not cost any power of $p$ here.

## 4. Checking the boundary

First exclude parameters with two or more distinct unordered
pairs of proportional corner vectors. Within the good open
set a coincidence of directions can only come from corners
with different row and column indices. Its equation is
$x_j y_{k'}-x_{j'}y_k=0$. These binomials are irreducible
and distinct up to associates for different unordered pairs.
Two of them impose codimension at least two. Also, with
nonzero differences fixed, each gives a nonzero polynomial
in the origins. Within one block it is affine linear with
a nonzero coefficient, and across blocks the two products
have distinct quadratic monomials. Thus even a single
coincidence cuts the dimension with the differences fixed.

At a geometric point of $H$ outside the torus let $T$ be
the nonempty set of zero coordinates, $S$ its complement.
We need only consider points of the closure of $U$.
We have $|S|\ge2$. Set one support coordinate to one and
work in the chart where all coordinates in $S$ are units.

### 4.1 Rank two on the zero coordinates

Suppose the $L_i$ for $i\in T$ span the plane. Express
$\sum_{i\in S}L_i/z_i$ in a basis of two such columns and
absorb its coefficients $B_i$ by changing each of the two
corresponding coordinates to
$$
             z'_i=z_i/(1+B_i z_i).
$$
This is regular and invertible near the point, preserves
the zero sets and adds $B_i$ to the reciprocal. Locally
$U$ is now the pullback under projection to the $T$ variables
of the locally closed set
$\{z'_i\ne0,\ \sum_{i\in T}L_i/z'_i=0\}$, with the other
coordinates in $T$ unchanged. Projection is smooth. Its
restriction to $H$ is smooth near the point as well, since
at $z'_T=0$ the equation for $H$ has derivative one in a
free support coordinate.

Apply [smooth base change](https://stacks.math.columbia.edu/tag/0EYU)
to the locally closed immersion in the $T$ variables for
both projections. The two pullbacks agree on $H$, as
required by condition 1. In particular we need no smoothness
claim about the closure of the reciprocal variety.

### 4.2 Rank one on the zero coordinates

A singleton $T$ is impossible, by multiplying the equation
of $U$ by its one vanishing coordinate and specializing.
Thus $T$ is exactly the unique proportional pair. Projecting
modulo its line gives the support equation
$$
    \sum_{i\in S} c_i/z_i=0,\qquad
    c_i=\det(L_{t_0},L_i)\ne0,\quad t_0\in T .
$$
This is smooth in the support chart. Inside this closed
hypersurface absorb the other component using one coordinate
of $T$, as above. The same proof works if the support
hyperplane $\sum_{i\in S}z_i=0$ is transverse to the
support equation. The closed immersion of the support
equation itself commutes with restriction by proper base
change.

Failure of transversality forces all $c_i/z_i^2$ to be
equal. This holds also for the omitted chart coordinate
by homogeneity and the two equations. Hence for some
choices of signs
$$
                        \sum_{i\in S}\pm\sqrt{c_i}=0.         \tag{7}
$$
We exclude (7) on the proportionality divisor. The product
over signs is a polynomial and does not vanish identically
there. Indeed choose a row in a block untouched by the pair
if the pair is internal. For a cross-block pair choose
the other row of the first block. Its row variable is free
on the divisor. It occurs in exactly two radicals whose
squares are affine linear with distinct simple zeros in
this variable, since the two column values differ and both
coordinates of $L_{t_0}$ are nonzero. Near one zero only
that radical has odd order in a square root of the local
parameter, while the others have even power series. No
signed sum can vanish identically. Thus (7) cuts the
dimension a second time. For fixed differences the
proportionality equation alone already suffices.

## 5. Singularities in the torus

Continue to allow at most one proportional pair. In the
linear $w$ coordinates a critical zero of $\sum_i 1/w_i$
on the kernel satisfies
$$
             w_i^{-2}=u a_i+v b_i \quad\text{for all }i
$$
for a unique nonzero pair of multipliers before scaling.
This follows by taking the differential on the affine cone,
whose radial derivative vanishes at a zero. Conversely the
display and $Lw=0$ imply the zero equation by pairing with $w$.

### 5.1 A one-variable test

If $u\ne0$, scale $w$ over the algebraic closure to put
$u=1$, and write $t=v/u$ for the original ratio. On the finite
étale cover where the eight square roots are chosen and nonzero,
put
$$
 r_i=1/w_i,\qquad r_i^2=a_i+t b_i,\qquad F=\sum_i r_i.
$$
Differentiate in $t$ with all row and column coordinates fixed.
The two equations $Lw=0$ are equivalent to
$$
         F=F_t=0,\qquad
         F_t=\tfrac12\sum_i b_i/r_i,\qquad
         F_{tt}=-\tfrac14\sum_i b_i^2/r_i^3.                  \tag{8}
$$
For $u=0$ interchange rows and columns and use $t=0$.

For fixed parameters the product of $F$ over all $2^8$
signs is a polynomial in $t$ of degree at most 128. It is
nonzero. At least one of the eight linear radicands has a
simple root shared with none of the others, so the same
local parity argument as for (7) applies. Thus there are
boundedly many critical points, including those in the
other chart. In particular the section is a genuine
hypersurface. It is nonempty, for example by taking
$w$ proportional to $(1,-1,-1,1)$ within each block.

The Hessian on the affine kernel is the restriction of
$2D$, $D=\operatorname{diag}(r_i^3)$. Its radical consists
of the vectors $D^{-1}L^{\mathsf T}\xi$ for
$$
                     LD^{-1}L^{\mathsf T}\xi=0.
$$
The matrix kills $(1,t)^{\mathsf T}$, corresponding to the
radial vector $w$. Its bottom right entry is $-4F_{tt}$.
The projective Hessian is nondegenerate precisely when
this entry is nonzero, since we quotient by the radial
line. Thus we have only to exclude
$$
                         F=F_t=F_{tt}=0.                      \tag{9}
$$

### 5.2 Nonzero finite slope

Let $S_j$ and $R_j$ denote the sums of $r_i$ and $1/r_i$,
respectively, in block $j=1,2$.

Suppose first $R_j\ne0$ for some block. At fixed $t$, adding
a common increment to its rows changes $F$ to first order
with derivative $R_j/2$. Adding $t h$ to both rows and
subtracting $h$ from both columns of the block leaves the
roots fixed and changes $F_t$ with derivative $-R_j/2$.
These variations preserve the differences. Thus $dF,dF_t$
are independent already on the origins.

Stratify (9) by the order $m\ge3$ of the zero of the chosen
branch in $t$. It is at most 128 by the product polynomial.
Since $p>128$, the equations
$$
                       F=F_t=\partial_t^{m-1}F=0
$$
have independent differentials at the point. In fact only
the last has nonzero $t$ component. This gives dimension
at most $9-3=6$ in the parameters with $t$ included, and
at most $5-3=2$ with differences fixed. Projection away from
$t$ and the roots cannot increase these bounds.

It remains to consider $R_1=R_2=0$. Fix $t\ne0$ and all
four nonzero differences. In each block the radicands are
$$
                      A,\quad A+B,\quad A+C,\quad A+B+C,
$$
where $A$ is the row origin plus $t$ times the column
origin, $B$ is $t$ times the column difference, and $C$
is the row difference. Both $B,C$ are nonzero. Even if a
diagonal pair agrees, a singleton remains since the two
diagonal equalities cannot hold together. Near its zero one
summand of $R_j$ has a pole and the others are regular.
Thus each $R_j=0$ cuts at least one dimension independently
in its own block. The two blocks together leave at most
two origin dimensions, hence at most three with $t$ varying.

For unrestricted differences we need one more cut. Whenever
$R_j=0$ we have $S_j\ne0$. Indeed if both vanished the monic
quartic with those four roots would have zero cubic and
linear coefficients. The roots would pair as opposites,
forcing two pairs of equal squares, impossible for the four
radicands above. At fixed $t$ scale the rows and columns
of the first block by $\lambda^2$ and its roots by $\lambda$.
This preserves both reciprocal zeros and changes $F$ to
$\lambda S_1+S_2$. Thus $F=0$ removes another dimension.
Formally apply the connected scaling group on the locus
of reciprocal zeros before excluding any proportional
pairs. It preserves each irreducible component and $F$ cannot
vanish identically on one. We obtain dimension at most
$8-2-1+1=6$ after allowing $t$ to vary.

### 5.3 The two axes

At $t=0$ the two roots in each row are equal up to sign.
If some row has like signs, $F=0$ is a nontrivial equation
on the four row square roots. Now $F_t=0$ is a nontrivial
linear condition on the columns, since the two reciprocal
roots down a column cannot cancel when the row values differ.

If both signs in every row are opposite, write $u_i$ for
the reciprocal root in the first column of row $i$ within
its block. Write $\Delta_j$ for the first column minus
the second and $Y_j$ for their sum. Then
$$
 \begin{aligned}
  2F_t &= (u_1+u_2)\Delta_1+(u_3+u_4)\Delta_2,\\
 -4F_{tt}&=(u_1^3+u_2^3)\Delta_1 Y_1
             +(u_3^3+u_4^3)\Delta_2 Y_2 .
 \end{aligned}
$$
The first equation is nontrivial in the differences. If a
cube sum is nonzero the second cuts independently in the
free sums since both differences are nonzero. Otherwise
$x_1^3=x_2^3$ already supplies an extra condition. This
proves the dimension-six bound.

With all differences fixed we only need one cut. In the
like-sign case $F$ is nonconstant in a row origin, since
the two row radicands of that block have different simple
zeros. With opposite signs $F_t$ is nonconstant for the
same reason using reciprocal roots and $\Delta_1\ne0$.
This gives the dimension-three bound. Transposition covers
the other axis.

All the sets excluded in Sections 4 and 5 are defined by
fixed lists of bounded-degree equations, inequations and
projections, uniformly in the characteristic under
consideration. For example one can add variables for inverses
of nonvanishing denominators. Bézout and linear projection
bound the degrees of the closures, also when the differences
are specialized **before** projecting. Alternatively these
are fixed constructible families over $\mathbb Z[1/2]$.
This finishes the local assertion by (3) and (4).

## 6. The complete moment

Write $\mathcal B$ for distinctness within all four pairs in
the integers. Expanding the second moment and using the CRT
as in [the earlier equation (6)](DISTINCT_RECTANGLES.md#21-two-rectangles)
gives
$$
 V(q,K)=\mathbb E_{\mathbf x,\mathbf y}
 \mathbf1_{\mathcal B}\prod_{p\mid q} C_p/p^2 .               \tag{10}
$$
In addition to the local assertion use
[the earlier odd-multiplicity argument](DISTINCT_RECTANGLES.md#3-complete-estimates-at-one-prime).
Unless all eight vectors occur with even multiplicity,
$|C_p|\ll p^{3/2}$. Indeed a zero vector contributes $-p^{-1/2}$.
Otherwise slice by parallel lines in a direction nonorthogonal
to every vector. Off the line through zero, distinct vectors
give distinct nonconstant affine maps, so
[Fouvry, Kowalski and Michel, Corollary 1.6 and Section 3.2](https://arxiv.org/pdf/1405.2293#page=6)
give the square-root bound on each such line after including
the axes. The exceptional line and axes cost $O(p)$.
Everywhere $|C_p|\ll p^2$.

### 6.1 Two forced positions

Reveal the four differences first, then the four origins.
Within each group take the first block before the second.
Call a position forced if, given the preceding positions,
it has boundedly many possible residues. We allow boundedly
many cases, recording which positions are forced.

On the good exceptional set **two different positions are
forced and at least one of them is an origin**. Here are
details on the uniformity of this inference from dimension.
For a constructible set in $s$ ordered coordinates of
dimension at most $s-c$, at least $c$ positions are forced.
Project away the last coordinate. On the finite-fibre part
the last position is forced and the projected set has
dimension at most $s-c$. On the infinite-fibre part the base
has dimension at most $s-c-1$ since the fibres have dimension
one. Recurse on the base in each case.

For our particular assertion, stratify the differences by
the dimension of the origin fibre. Where this dimension is
at most two, force two origins. Where it is three the base
has dimension at most three by the total dimension bound.
Force one difference and one origin there. No fibre has
dimension four. All counts and numbers of cases are uniform.
For clarity, the one-coordinate projection recursion can
be run on a fixed Boolean combination of polynomial tests.
A conjunction has generically free last coordinate when
all equality polynomials specialize to zero and the required
inequalities do not vanish identically. Otherwise a nonzero
equality gives boundedly many choices or the fibre is empty.
The tests for nonempty finite fibres are constructible by
elimination. Applying this repeatedly also stratifies by
fibre dimension, by counting free coordinates in each
nonempty case. All lists have bounded size and degree since
the original formulas are fixed. Bounds over the algebraic
closure also bound the possible prime-field residues.

### 6.2 Prime moduli and a leading term

Let $\ell_I=|I|$ and first suppose the prime $p$ exceeds all
coordinates and absolute differences in the box. On
$\mathcal B$ all parameters are good. The exceptional
proportion is $O(K^{-2})$ by Section 6.1. Even multiplicities
require the two rectangles to match, up to independent row
and column permutations. This has probability, including
the indicator,
$$
                     4\ell_I^{-4}(1-1/\ell_I)^2.
$$
For a match each of four distinct affine maps on a noncentral
line occurs exactly twice. The main term on the line is $p$
with error $O(\sqrt p)$ by
[Fouvry, Kowalski and Michel, Corollary 1.7(1)](https://arxiv.org/pdf/1405.2293#page=6)
for [normalized rank-two Kloosterman sums](https://arxiv.org/pdf/1405.2293#page=17).
Thus $C_p/p^2=1+O(p^{-1/2})$ for each match. Using (10) gives
$$
 \boxed{\displaystyle V(p,K)=
   \frac4{\ell_I^4}(1-1/\ell_I)^2+
         O\left(\frac1p+\frac{1}{\sqrt p\,K^2}\right).}       \tag{11}
$$
In particular $V(p,K)\sim4/|I|^4$ when $K\to\infty$ and
$p/K^4\to\infty$. At $p\asymp K^4$ the errors have the
order of the displayed main term. We claim an upper bound
there.

There is also a sharp order statement for the **full** average
in the arithmetic sample with $I=[K,2K)$. By the Gram matrix
identity, $T_p$ dominates its entire repeated-row contribution
and, by transposition, its repeated-column contribution.
Thus $2T_p\ge T_{\rm rep}$ pointwise. By
[the repeated-coordinate estimate (19)](COLUMN_RATIOS.md#81-repeated-rows-and-columns)
we have $\mathbb E_{\rm sel}T_p\gg K^{-1}$.
Equation (11) and $T_{\rm rep}\ll K^{-1}$ give
$\mathbb E_{\rm sel}T_p^2\ll K^{-2}$. Using Hölder in
$\mathbb E T_p\le(\mathbb E T_p^{1/4})^{4/7}(\mathbb E T_p^2)^{3/7}$,
we conclude that
$$
         \mathbb E_{\rm sel}T_p\asymp K^{-1},\qquad
         \mathbb E_{\rm sel}T_p^{1/4}\asymp K^{-1/4}.          \tag{12}
$$
The lower bounds here use the earlier trace-function input
to (19). The proof of (1) is independent of that input.

### 6.3 Combining primes without losing the exponent

The case $K$ bounded follows directly from Weil. For each
$p\mid q$ record one of the following classes. Take the
even-multiplicity cases first. A block with a repeated row
or column has all multiplicities even on its own. Otherwise
it has four distinct corners. This gives exactly the first
two possibilities when the combined multiplicities are even.

| Class | Requirement | Forced positions | Bound for $\lvert C_p\rvert/p^2$ |
| --- | --- | --- | --- |
| $M$ | The rectangles match without collapse | Both differences and both origins of block two | $O(1)$ |
| $D$ | Both blocks collapse | One zero difference per block | $O(1)$ |
| $E$ | Some difference vanishes | One zero difference | $O(p^{-1/2})$ |
| $B$ | Some coordinate vanishes | One origin, given its difference | $O(p^{-1/2})$ |
| $G$ | Good exceptional parameters | Two positions including an origin | $O(p^{-1/2})$ |
| $N$ | Remaining parameters | None needed | $O(p^{-1})$ |

Choose the first applicable class. At a match record the
permutations, so the two differences are determined up to
the recorded signs. At a collapse or a zero choose the
witnesses. All choices, including the cases of Section 6.1,
cost $O_\epsilon(q^\epsilon)$ in total.

Let $m,d,e,b,g,n$ be the base-$K$ logarithms of the products
of primes in the respective classes. For each position $i$
let $w_i$ be the log of the product of primes forcing it,
and put $z=\sum_{i=1}^8\min(1,w_i)$. A fixed record has
proportion $\ll_\epsilon q^\epsilon K^{-z}$ by CRT. Indeed
the differences and origins range in boxes of length $O(K)$,
the change of integer variables is invertible, and a single
residue modulo $W$ costs $O(1/W+1/K)$ in proportion.
Multiplicities of residue choices are bounded per prime.
Call a position capped if $w_i\ge1$.

Primes of $D,E$ on any one difference have product $O(K)$
since that integer difference is nonzero. Hence $d\le2$
by using the two differences in the first block. The
$B$ primes on one origin divide the product of the two
positive original coordinates, so their log is at most two.
Here and in the following inequalities an additive
$O(1/\log K)$ from interval constants is understood, costing
only a multiplicative constant.

* **No origin capped.** All origin constraints from
  $B$, at least one per $G$ and two per $M$ count in full.
  In the differences we can retain all $D,E$ conditions
  even at capped positions by the divisibility bound. Thus
  $z\ge2d+e+g+b+2m$.
* **Exactly one capped position, an origin.** At least one
  position per $G$ and three per $M$ remain uncapped.
  We get $z\ge1+2d+e+g+3m+\max(0,b-2)$.
* **Exactly two capped positions including an origin.**
  At most one difference is capped. One block retains
  all its collapse conditions. We have $z\ge2+d+2m$.
* **Three capped positions.** At least one matching
  position remains, so $z\ge3+m$.
* **At least four capped positions.** We have $z\ge4$.

In every case
$$
       n+(g+b+e)/2+z\ \ge\ \min(4,n+g+b+e+m+d).               \tag{13}
$$
In the first two cases compare with the second argument of
the minimum, using $1+\max(0,b-2)\ge b/2$. In the third
and fourth compare with the average of the two arguments,
using $d\le2$ in the fourth. In the last use the first
argument. Multiplying the local bounds and summing the
records proves (1), including $q=1$ by convention. For just
one prime all record and residue-choice costs are bounded
by absolute constants, so no $p^\epsilon$ is needed.

## 7. Transfer to signed rows

Use [the weighted inverse sum and completion](DISTINCT_RECTANGLES.md#6-applying-the-estimate-to-the-inverse-sum)
with the same coefficients, unit tests and conventions.
The input from the complete second moment there has the
form $q^{-\gamma}+K^{-4\gamma}$ up to divisor losses.
We can now take
$$
     \gamma=1,\quad \theta=0,\quad J=BA^2/H,\quad
     \mathcal D=(1+B/A^2)(1/J+1/B)(1+B/K^4).
$$
Indeed, the bound in a group with fixed $y,q$ after
multiplicity counting and division by $U_*=(d,d')(y/q)$
is, up to $X^\epsilon$,
$$
  (q/y)(1+q/A^2)(1/Z_0+1/q)(1+q/K^4)\ll\mathcal D
$$
for $q\mid y$, $y\sim B$, and frequency length $Z_0\ge J$.
Here $q$ consists only of simple primes in $y$ away from
$dd'j$. The other prime powers are still covered by
[the earlier weight bound (14)](DISTINCT_RECTANGLES.md#62-averaging-the-remaining-weights).
Hölder and smooth completion therefore give
$$
 \frac{\sum_{y\sim B}\sum_{m\sim H}|F_{m,y}|^2}{HBA^2}
 \ll_\epsilon X^\epsilon\left(
     \frac KA+\frac{K^3}{R}
    +\frac{K^2\sqrt{AR}}H\left(K^{-1/4}+\mathcal D^{1/8}\right)
                        \right).                              \tag{14}
$$
This step keeps the real correction and requires the same
independence from $m$ on the factor of size $A$.

### 7.1 Checking the cutoffs

Use [the previous grouping and factor tests](DISTINCT_RECTANGLES.md#7-the-new-exponent-ranges).
Write $\lambda,\rho,a,k$ for the logs to base $X$ of $H,R,A,K$,
respectively. Put $t=\lambda+\rho-1$ and assume initially
$\lambda,\rho\ge1/2$, $0\le k\le t<1/10$. Set
$$
 E=\lambda-\rho+2t,\quad F=t+\lambda/2,\quad G_0=\rho-F,\quad
 C(k)=2\lambda-\rho-4k.
$$
For $a\ge\rho/5$ the first two exponents in (14) are
negative. The last two costs, multiplied by eight on the
log scale, are
$$
 \begin{aligned}
 P(a,k)&=14k+4(a+\rho)-8\lambda,\\
 L(a,k)&=16k+4(a+\rho)-8\lambda+[\rho-3a]_+\\
      &\quad-\min(a+\rho-\lambda,\rho-a)+[\rho-a-4k]_+ .
 \end{aligned}
$$
Both are convex in $a$ and increasing in $k$. The earlier
selected estimate saves for $a<C(k)$. The free factor test,
the two fourth-moment tests and the coefficient separations
are unchanged.

**Original rows or fixed partner.** If $3\lambda+6t<4\rho$
use the free cutoff $\nu=\rho/3$ and the earlier centered
moment on the shorter side. Otherwise
$\lambda\ge\lambda_0=(4-2t)/7$. Take $\nu=G_0-\eta$ with
$\eta>0$ small, using $\rho/5<G_0\le\rho/3$. The earlier
centered moment works for $a>E$ on the shorter side.
It suffices by continuity to check $G_0\le a\le E$ before
the enlargement by $\eta$. At $k=t$ the upper bound for
$P$ is $22t-4\lambda$. For $L$ the two endpoint values are
$$
 \begin{aligned}
 L(E,t)&=22t-4\lambda+[2-3\lambda-4t]_+,\\
 L(G_0,t)&=16t+4\rho-7\lambda+[F-4t]_+.
 \end{aligned}
$$
Both decrease with $\lambda$ at fixed $t$. At $\lambda_0$
the endpoints coincide and the maximum is
$$
              \max\big((162t-16)/7,\ 20t-2\big).
$$
This is negative precisely for $t<8/81$ in the range of
interest. It also bounds $P$ there.

**Comparable scales.** Set $\lambda=\rho=\beta$,
$t=2\beta-1$. As before the earlier tests cover the range
$C(t)>E$. Otherwise $\beta\ge6/11$ and the two positive
parts in the last display for the endpoint values vanish.
The tests reduce to $40\beta-22<0$ and $29\beta-16<0$,
with $P(E,t)=40\beta-22$. This gives $\beta<11/20$.
Throughout the open range $t<1/10$ as needed.

**Separate errors.** Take $t<2/29$. In the first case
$3\lambda+6t<4\rho$ use the same free cutoff. The longer
independent side is covered by the uncentered test for
$a>4t$ and by the centered test for $a\le4t$, since
$14t<1+t$ and $12t<1+t$. In the other case take
$\rho-\nu=F+\eta$ as before, with $2\rho/3\le F<3\rho/4$.
Use the earlier selected test below $C(k)$. If $C(t)>F$
take $\eta<C(t)-F$. Otherwise $C(t)\ge\rho/3$ and both
costs are increasing up to $a=F$ on the remaining interval.
Here $\rho-F\le4t$ as in
[the previous separate-error calculation](DISTINCT_RECTANGLES.md#72-separate-errors-for-each-pair).
Thus
$$
 L(F,t)\le(185t-13)/7,\qquad P(F,t)\le(174t-12)/7.
$$
It is now the **repeated** part $P$ that limits the range
to $t<2/29$.

The [same strict-margin and partial summation argument](DISTINCT_RECTANGLES.md#73-margins-and-transfer)
applies on closed subranges below the new endpoints. This
includes the small relaxation of the lower bounds on
$\lambda,\rho$, the fixed smoothing parameters, the small
partner and edge estimates, and removal of higher prime
powers. This gives the claims of Section 1 subject to the
earlier analytic inputs.

## 8. Checks and a remaining question

The [point counter](checks/reciprocal_sections.py) fixes one
$w_i=1$, solves two linear equations and enumerates five
free coordinates. It compares $p\,\#Z-\#U$ with $p^2$
times the complete Kloosterman correlation including the
axes. Among the [archived examples](checks/reciprocal_sections.csv)
are three with eight distinct directions at $p=11$.

| Rows | Columns | $\#U$ | $\#Z$ | Rational nodes | Other rational singularities | $p\,\#Z-\#U$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 2,7,5,8 | 1,7,2,3 | 82644 | 7737 | 0 | 0 | 2463 |
| 8,10,1,3 | 2,10,6,8 | 82644 | 7568 | 1 | 0 | 604 |
| 8,6,3,4 | 1,3,5,4 | 82644 | 7604 | 2 | 1 | 1000 |

The [tests](checks/test_reciprocal_sections.py) independently
enumerate multiplier pairs and signed roots, computing the
rank of the full bordered Hessian by finite-field elimination.
They also check a brute-force count, symmetries and the
cutoffs. These small-prime checks concern exact identities
and rational points. They do not test geometric smoothness
over the algebraic closure or uniform estimates in $p$.

[MixedReciprocalSections.lean](BitstringSieve/MixedReciprocalSections.lean)
checks the orbit and node arithmetic, the critical chart,
the kernel test for a symmetric two-by-two matrix, the
four-root obstruction, (13) from its cases and the cutoff
inequalities. The cohomology, geometry, box counts and
analytic arguments are outside Lean. From this directory run

```text
python -B checks/reciprocal_sections.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next question is whether the actual selection of
$(u,v)=s(d',-d)$ gives
$$
             \mathbb E_{\rm sel} T_{\rm dist}=o(K^{-1}).
$$
Together with (19) of the column-ratio study this would give
$\mathbb E_{\rm sel}T_p\sim2/K$. An estimate using only
the size and bounded multiplicity of the sample loses a
factor $K$ on the root mean square at $p\asymp K^4$.
A possible way forward is to separate the ratios $-d'/d$
and study the signed average over the short scalar parameter
$j$ on each line. Even a positive answer would leave the
repeated term in (14) and the long signed tail to address.

The [gap-average study](GAP_AVERAGES.md) obtains the asymptotic
over every growing set of distinct gap residues and improves
the repeated part at fixed gap. It isolates a necessary
[Fourier alignment at gap two](GAP_AVERAGES.md#6-which-frequencies-could-sustain-a-bias-at-gap-two).
