# Rational heights at the common cells

The [correlation on the two cubic lines](CUBIC_LINES.md#9-the-next-correlation)
has a distinguished cell in each copy. Both rectangles
pass through it. For fixed rational matrices I get a
saving for **all ratios of height up to $K$ at these
cells**, and a little beyond. The estimate allows any
multiplicative translate of the height set, even one
chosen after seeing the parameters.

Two things matter for this range. First sum over the
rectangles through a given cell, keeping the primitive
vector fixed. The sixth moment of a single rectangle
average can use the short denominator that is still
varying. Then count all the rational multipliers together
by projecting a weighted set of points in the plane.
The variance controls the cost of unusually popular inputs.

This is an analytic argument for review. It leaves a
signed correlation over the larger heights. The finite
checks are described in Section 7.

## 1. Statement

Take the [completed denominator and clean weights](CUBIC_LINES.md#1-the-completed-denominator)
at gap two. Thus $N=K^2$, $p\asymp K^4$ is prime,
$G=\mathbb F_p^\times$, $I=[K,2K)\cap\mathbb Z$.
The expectation $\mathbb E$ takes uniform ordered
$d,e\in(N,2N]$ with $(d,e)=(de,1080p)=1$, a uniform sign
$\sigma$, and then $\tau$ uniform in $(e/d)\{a^2:a\in G\}$.
Write
$$
 \gamma=\frac{2\sigma g}{1080 e^3},\quad
 L_\tau(x,y)=\tau(y-\tau x),\quad
 H_R(j)=\prod_{z\in R} f(\gamma j L_\tau(z)),
$$
with fixed positive integer $g$ and real normalized
rank-two Kloosterman trace $f$. When $L_\tau$ has a zero
or a repeated value on $I^2$ put all amplitudes equal
to zero, keeping the full denominator.

Take any subset of primitive $b=(m,n)$ with $1\le m\le C N$,
$|n|\le C N$. Use $s=T_1$, $t=T_2$ and $r=S_2$, fixed rational linear
forms that are pairwise independent.
The sample uses $2m,5n,m+7n$. Keep only active vectors
with $str(s-t)(s-r)\ne0$. At an index $i=(b,z)$ define
$$
 \begin{aligned}
 \xi_{i,j}&=\gamma j(b)L_\tau(z),\qquad j\in\{s,t,r\},\\
 A_i&=K^{-4}\sum_{R\cap Q=\{z\}}
       \mathbf1_{\rm clean}H_R(s)H_R(t)H_Q(s)H_Q(r),\\
 Z_c&=K^{-4}\sum_i A_i .
 \end{aligned}
$$
Here $R,Q$ are ordered nondegenerate axis-parallel
rectangles of grid cells. Clean means that all 15 slots
are distinct in value, counting the shared $s$ input
once for this test and twice in the product. The common
value $\mathcal D$ of the two centered cubic line sums
satisfies
$$
       \mathcal D=\mathbb E Z_c^2+O(K^{-3/5})                  \tag{1}
$$
by the [partner mean estimate](CUBIC_LINES.md#6-the-cost-of-the-partner-mean).

For $a\in G$ put
$$
 \mathfrak h(a)=\min_{u/v\equiv a\bmod p}\max(|u|,v)
 \quad (u\in\mathbb Z\setminus\{0\},\ v\ge1,\ p\nmid v).
$$
We can take the fractions reduced. Write
$F_H=\{a:\mathfrak h(a)\le H\}$, so $F_H^{-1}=F_H$.
In the range below $2H^2<p$ and the reduced fractions
are distinct modulo $p$, giving $|F_H|\asymp H^2$.

**Height estimate.** For any one of the nine pairs $j,k$
and $K\le H\le K^{19/18}$,
$$
 \boxed{
 K^{-8}\mathbb E\max_{c\in G}
   \sum_{i,i'} |A_i A_{i'}|\,
      \mathbf1_{c\,\xi_{i',k}/\xi_{i,j}\in F_H}
 \ll K^{o(1)}\left(K^{-19/9}H^2+K^{-35/18}H^{5/3}\right).
 }                                                             \tag{2}
$$
The sum is zero for inadmissible grids. Absolute values
come **after** the sum of shapes at fixed $(b,z)$.
The maximum is inside the expectation. In particular
the cost at $H=K$ is $K^{-1/9+o(1)}$. At
$H=K^{19/18-\epsilon}$ it is $o(1)$ for every fixed
$\epsilon>0$, using monotonicity below $K$. A union
bound works for all nine tests at once because their
outcomes depend only on $i,i'$ and the sampled parameters.

For example, for the common $s$ slots let
$$
 v_\xi=K^{-4}\sum_{i:\xi_{i,s}=\xi} A_i,\qquad
 C(a)=\mathbb E_\tau\sum_{\xi\in G}v_\xi v_{a\xi}.
$$
The right side of (2) bounds even
$\mathbb E_{d,e,\sigma}\max_c\sum_{ca\in F_H}|C(a)|$.
Since $\sum_a C(a)=\mathbb E_\tau Z_c^2$, we obtain
$$
 \boxed{\mathcal D=
      \sum_{\mathfrak h(a)>K}\mathbb E_{d,e,\sigma} C(a)
                          +O(K^{-1/9+o(1)}).}                  \tag{3}
$$
This formulation uses just one comparison. Section 6
keeps restrictions on all 225 comparisons simultaneously.

## 2. A sixth moment through one cell

Use independent complete field parameters $(\lambda,u,v)$.
Put
$$
 B_z(\lambda,u,v)=K^{-2}\sum_{R\ni z}
       \prod_{(a,b')\in R} f(u(a+\lambda b')) f(v(a+\lambda b')).
$$
Set this to zero when $\lambda uv(u-v)=0$. No grid
admissibility test is needed in this auxiliary moment.
For $z$ uniform in $I^2$ and the three parameters uniform
in $\mathbb F_p^3$ I claim
$$
             \mathbb E_{z,\lambda,u,v}|B_z|^6\ll K^{-31/6}.    \tag{4}
$$

### 2.1. Six private rows

Write $X=(x,X_1,\ldots,X_6)$, $Y=(y,Y_1,\ldots,Y_6)$
and $R_i=\{x,X_i\}\times\{y,Y_i\}$. Validity requires
$X_i\ne x$ and $Y_i\ne y$. Repeats between private
coordinates are allowed. Write $T(X,Y)$ for the sum
over $\lambda uv(u-v)\ne0$ of the product of the six
rectangle summands, with repeated entries evaluated
with multiplicity even on invalid auxiliary tuples.
The left side of (4) is
$$
              K^{-14}p^{-3}\sum_{X,Y\ {\rm valid\ in}\ I^7} T(X,Y).
$$

For every finite extension of size $q$ take the lifted
additive character and normalize $f$ there by $q^{-1/2}$.
For fixed valid $Y$ over this field,
$$
                \sum_{X\in\mathbb F_q^7}|T(X,Y)|^2\ll q^{10}.  \tag{5}
$$
Indeed expand with parameter triples $(\lambda,u,v)$
and $(\lambda',u',v')$. The seven row sums factor.
In each private row $X_i$ the first triple gives the
four arguments
$$
       a(X_i+\lambda b'),\quad a\in\{u,v\},\ b'\in\{y,Y_i\},
$$
and there are four more from the second. A singleton
affine argument saves $q^{-1/2}$ in the normalized row
sum by the independence of the Kloosterman translates
and the trace bound, as in
[Fouvry, Kowalski and Michel, Section 3.2](https://arxiv.org/pdf/1405.2293#page=17)
and the [previous exchange](EVEN_RATIOS.md#41-six-free-variables-suffice).

If the slope sets differ there is a singleton. If the
sets agree, avoiding a singleton requires equality of
the unordered pairs of shifts
$\{\lambda y,\lambda Y_i\}=\{\lambda' y,\lambda' Y_i\}$.
Subtracting the two entries forces $\lambda'=\pm\lambda$.
This leaves only $O(q^3)$ exceptional pairs of triples
even if just one private row fails. For the other pairs
there are six savings. Use boundedness for the common
row in all cases. This gives
$q^7 O(q^3+q^6 q^{-3})$, as claimed.

Summing (5) with the valid-column mask gives $O(q^{17})$.
For fixed valid $X$ the transposed version of (5)
follows from $(\lambda,u,v)\mapsto(1/\lambda,\lambda u,\lambda v)$.
Use the unmasked sum in each fixed valid section.

### 2.2. Exceptional values

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one. As in the
[earlier stratification](CONSTANT_DIRECTION.md#43-returning-to-the-interval),
the 48 Kloosterman phases with Tate twist 24 and the
open conditions give a compact direct image of uniformly
bounded complexity and integral weights. This applies
also after fixing a tuple over the base field. The bounds
over all extensions give a locus $X(4)$ of dimension at
most $17-4=13$ globally and $10-4=6$ in each separate
section, all of bounded degree. Thus for a sufficiently
large uniform constant $c_0$ the valid pairs with
$|T|>c_0p^{3/2}$ have the following properties.

* With either tuple fixed, only $O(K^6)$ choices of
  the other tuple on the grid are exceptional. This uses
  the [short grid count](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).
* They lie on a nonzero bihomogeneous polynomial of
  bounded degree in the two groups of seven coordinates.
  Indeed take a nonzero bounded-degree equation for the
  global locus. Validity and $T$ are unchanged by separate
  nonzero scalings of $X,Y$, by reindexing the triples.
  Each bihomogeneous part of the equation therefore
  vanishes on the exceptional points once $p-1$ exceeds
  the degree. See the [scaling argument](EVEN_RATIOS.md#4-an-exceptional-set-with-uniform-sections).

Section 3 will give $O(K^{77/6})$ exceptional pairs on
the grid. To deduce (4), first discard the tuples with
**no** singleton among the six private corners $(X_i,Y_i)$.
There are at most three distinct private pairs, hence
$O(K^8)$ tuples including the common cell. The trivial
$O(p^3)$ bound costs $O(K^{-6})$.

Otherwise a singleton private corner occurs nowhere else
in the rectangles. Apart from $O(1)$ values of $\lambda$,
the distinct physical cells have distinct nonzero labels
$a+\lambda b'$ by the linear equations for collisions.
The complete sums in $u$ and $v$ separately are then
$O(\sqrt p)$ by the same singleton bound. Deleting the
diagonal $u=v$ costs $O(p)$ per $\lambda$. The exceptional
directions cost $O(p^2)$ in total, so $|T|\ll p^2$.
The ordinary pairs cost $O(p^{-3/2})$ after normalization.
The exceptional ones cost
$O(K^{77/6-14}p^{-1})=O(K^{-31/6})$. This proves (4)
subject to the count.

## 3. Counting the exceptional grid pairs

Here are the changes to the
[six-coordinate count](EVEN_RATIOS.md#51-a-nonlinear-homogeneous-polynomial-in-six-coordinates).
All degrees are bounded and factorization is over
$\overline{\mathbb F}_p$. A variety of dimension $d$ and
bounded degree has $O(U^d)$ points in an integer box of
side $O(U)$ reducing injectively. One can successively
slice irreducible components by a nonconstant coordinate.

### 3.1. Seven coordinates

An irreducible nonlinear homogeneous hypersurface $V$ in
seven variables has $O(K^{35/6})$ points of $I^7$ modulo
$p$. To see this, first count primitive integer points of
maximum norm at most $U\le 2K$. For such a point $x$ the
integer lattice perpendicular to $x$ has rank six and
covolume $\|x\|_2$. By
[Minkowski's second theorem](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf#page=37)
its first five successive minima have product $O(U^{5/6})$.
Five corresponding independent relations cut out a rational
projective line through $[x]$. Its height $D$, the covolume
of the full rank-two lattice in their kernel, satisfies
$D\ll U^{5/6}$. Indeed the dual of the exterior product
of the five relations is an integer multiple of the
primitive exterior product of a basis of this lattice.

Use a reduced lattice basis $v,w$ of dyadic lengths
$A\le B$ with $AB\asymp D$. One obtains this by reducing
the second vector along a shortest first vector. At
$D\asymp T$ there are $O(T^7)$ lines. In fact there are
$O(A^7 B^7)$ pairs in constant enlargements of these boxes
and each line supplies $\gg B/A$ by replacing $w$ by
$w+jv$. Sum $O(T^7 A^2/T)$ over dyadic $A\ll\sqrt T$.
Saturation gives independent reductions of the basis
vectors. If the reduced line is not contained in $V$,
it contributes $O(1)$ primitive points since two distinct
rational directions in this box stay distinct modulo $p$
by $2U^2<p$ and the binary restriction has bounded degree.

For contained lines the count improves to $O(T^{11/2})$.

* At a smooth reduction of $v$ there are $O(A^6)$ choices
  for $v$ and $O(B^5)$ for $w$. The latter lies in $V$
  and in the tangent hyperplane, whose intersection has
  dimension at most five by irreducibility and nonlinearity.
* At a singular reduction there are $O(A^5)$ choices for
  $v$ and $O(B^6)$ for $w$. All $\gg B/A$ replacements
  stay on the line with this first vector, giving
  $O(A^6 B^5)$ lines again.

Summing $O(T^5 A)$ gives the asserted count. Each such
line contributes $O((1+U/A)(1+U/B))=O(U^2/T)$ points
by the reduced basis. The noncontained and contained
bounds summed over dyadic $T\ll U^{5/6}$ therefore give
$$
           O(U^{35/6}+U^{2+(5/6)(11/2-1)})
                 =O(U^{35/6}).
$$
Divide out the coordinate gcd and sum this estimate with
$U=2K/d$ for $1\le d\le 2K$. Homogeneity makes the
division possible, proving the claimed grid bound.

### 3.2. The two groups

Factor the polynomial of Section 2.2. Each factor is
bihomogeneous by comparing highest and lowest degrees
in each group. Pure factors contribute $O(K^{12})$,
using $O(K^6)$ choices on their own side and the uniform
section bound on the other.

For a mixed irreducible factor $P(X,Y)$ use the
[varying hyperplane argument](EVEN_RATIOS.md#52-mixed-factors-and-varying-hyperplanes)
with $R=\lfloor K^{1/6}\rfloor$. For each coordinate
vector $e_i$ choose a bounded integer vector $w_i$
independent of $e_i$ such that $P(w_i+t e_i,Y)$ is a
nonzero polynomial in $Y$ for every scalar $t$. Indeed
the coefficients in the $Y$ monomials have gcd one as
polynomials in $X$. A univariate Bézout identity in $X_i$
over the other coordinates, with denominators cleared,
gives a nonzero polynomial in those other coordinates of
bounded degree in the coefficient ideal. Choose those
coordinates on a bounded positive grid where it is
nonzero and set coordinate $i$ to zero.

Discard the $O(R^2 K^6)$ choices of $Y$ for which
$P(w_i+t e_i,Y)=0$ for some $i$ and $t=a/b$ with
$|a|\le R$, $1\le b\le R$, including zero. Each costs
only $O(K^6)$ exceptional $X$. For each remaining $Y$
the specialization in $X$ is nonzero and the nonlinear
factors cost $O(K^{35/6})$ by Section 3.1.

For a linear factor $\ell$ take $i$ with $\ell(e_i)\ne0$.
Complete $e_i,w_i$ to a basis by five coordinate vectors.
The determinant is bounded and nonzero. Clear the common
denominator of the new coordinates, which are now $O(K)$,
and fix the other five in $O(K^5)$ ways. In the remaining
plane any two differences from a solution have determinant
zero modulo $p$, hence zero as integers by $O(K^2)<p$
for large $K$. Thus the solutions are collinear. Two
distinct solutions at maximum distance at most $R$ would
give a difference $(a,b)$ with $b\ne0$ and
$\ell(w_i+(a/b)e_i)=0$, one of the discarded slopes after
a possible sign change. The spacing gives $O(K/R)$ points
per slice. Altogether the exceptional grid count is
$$
       \ll K^{12}+R^2 K^{12}+K^7(K^{35/6}+K^6/R)
         \ll K^{77/6},
$$
as required in (4).

## 4. Using the short denominator

Return to the indices $i=(b,z)$. I claim
$$
 \boxed{\mathbb E\sum_i |A_i|^3\ll K^{17/6},\qquad
        \mathbb E\sum_i |A_i|^2\ll K^{35/9}.}                 \tag{6}
$$
Consider first the product of the two unrestricted
rectangle averages of Section 2 with
$$
 \lambda=-1/\tau,\qquad
 (u,v)=-\gamma\tau^2(s,t)\quad\text{or}\quad
       -\gamma\tau^2(s,r).
$$
Multiply the product by the admissibility and activity
indicators. The arguments in $B_z$ are now exactly the
two inputs on the sampled grid.

In $K^{-6}\mathbb E\sum_i$, the measure of a triple for
either average, after summing out $z$, is $O(K^2/p^3)$.
Indeed $\tau$ is determined, and $v/u$ fixes a field
direction for $b$ by independence. This gives
[boundedly many primitive vectors](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
At fixed sign each gives at most three possible $e$ from
$e^3$, with $O(K^2)$ choices of $d$. The vector weight
is $K^{-4}$, the number of ordered denominator pairs is
$\asymp K^4$ and each conditional coset has size $\asymp p$.
This gives the stated mass without any lower bound on
the size of the chosen vector subset. Therefore (4) costs
$O(K^2 K^{-31/6})=O(K^{-19/6})$ for each sampled sixth
moment. This step uses the average over $e$. The pointwise
inequality $2|ab|^3\le a^6+b^6$ gives the same bound on
the third moment of the product.

Two errors remain in passing to $A_i$.

1. For each fixed $z$ there are $O(K^3)$ rectangle pairs
   through it sharing another cell. Their normalized sum
   is $O(K^{-1})$. For an ordinary vector in the sense of
   [the quadratic trace estimate](CUBIC_LINES.md#3-fixing-one-or-more-cell-positions),
   two different ordered pairs have a singleton polynomial
   from the $t$ or $r$ rectangle, even when the two
   rectangles within a pair agree. The mean square of the
   error over $\tau$ is
   $O(K^{-8}(K^3+K^6 K^{-2}))=O(K^{-4})$.
   For $O(K^2)$ exceptional vectors use the pointwise
   square $O(K^{-2})$. With $K^{-6}\sum_i$ the mean
   square is still $O(K^{-4})$, sufficient also for the
   third absolute moment.
2. Deleting the unclean pairs has total absolute error
   $O(K^2)$ summed over $i$ by the
   [internal collision count](CUBIC_LINES.md#51-collisions-within-one-copy),
   with the normalization in $A_i$. This is $O(K^{-4})$
   in normalized first moment and the error is bounded
   pointwise, so the third moment has the same bound.

This gives $K^{6-19/6}$ in the first estimate of (6).
Hölder with $O(K^6)$ indices gives the second.

## 5. Counting the rational multipliers together

For a fixed choice of $c$ let the relation between $i,i'$
be the indicator in (2). The bound
$2|A_i A_{i'}|\le A_i^2+A_{i'}^2$ reduces the sum to
weighting $A_i^2$ by the row and column counts. We give
the row bound. The column bound exchanges forms and
inverts $c$ since $F_H$ is closed under inversion.

Clear the fixed denominator of $k(b')$ on the other side.
Every resulting nonzero integer $l$ has $|l|\le C_1 K^2$
and $O(K^2)$ vector lifts. Cancel $\gamma\tau$ and use
all representations of the fractions, including unreduced
ones. The row count is bounded by a constant times
$D_\tau(w_i)$, where
$$
 \begin{aligned}
 D_\tau(w)&=K^2\#\{(x,y,l,a,b_0):
              (al/b_0)(y-\tau x)=w\},\\
 &(x,y)\in I^2,\quad 0<|l|\le C_1K^2,\quad
      0<|a|\le H,\quad 1\le b_0\le H .
 \end{aligned}
$$
Here $w_i$ is $j(b)(y_i-\tau x_i)$ times a common unit
depending on $c$ and the clearing denominator. For an
admissible grid it is nonzero. Its multiplicity is
$O(K^{3+o(1)})$ by the
[specified input bound](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input).
Crucially $D_\tau$ itself is independent of the translate.
Its mean over all $w\in\mathbb F_p$ is a constant
$m\ll K^2 H^2$ independent of $\tau$.

### 5.1. The variance

Put mass $K^2$ for each representation at the plane
point $(al/b_0)(x,y)$, adding coincident masses to give
$\mu(P)$. Two distinct points have equal projections
$P_2-\tau P_1$ for at most one $\tau$. Expanding the
square over all $\tau$ therefore gives
$$
 \frac1p\sum_{\tau\in\mathbb F_p}\sum_w(D_\tau(w)-m)^2
                    \le \sum_P\mu(P)^2.                       \tag{7}
$$
In fact the diagonal costs $\sum_P\mu(P)^2$ and the
off-diagonal costs at most $(\sum_P\mu(P))^2/p$, which
is removed by centering. Restricting the nonnegative
variance to any prescribed coset costs a bounded factor.

Group the cells into primitive positive rays of height
$d\le 2K$. Different rays stay distinct by the determinant
bound. Each ray has cells $k z_0$ with $k\ll K/d$.
The integer $u=kal$ is nonzero modulo $p$, of size
$O(U)$ with $U=K^3 H/d$, and has $K^{o(1)}$ factorizations
by the [divisor bound](DENOMINATOR_TWISTS.md#2-two-uniform-means).
To get equal points on this ray we must have
$u b_0'\equiv u' b_0\bmod p$. The two integer products
lie in an interval of length $O(UH)$ and each has
$K^{o(1)}$ decompositions. Thus the count is
$\ll K^{o(1)}(UH+(UH)^2/p)$. Summing over $O(d)$
rays at height $d$ and restoring the squared mass gives
$$
         \sum_P\mu(P)^2
    \ll K^{o(1)}(K^8H^2+K^6H^4)
    \ll K^{6+o(1)}H^4,\qquad H\ge K.                          \tag{8}
$$

### 5.2. A maximum on admissible grids

For admissible $\tau$ and $w\ne0$ we have
$$
                   D_\tau(w)\ll K^{7/2+o(1)} H.               \tag{9}
$$
Fix a cell and count $u=al$, $v=b_0$, allowing every
integer pair in the box
$$
 |u|\le U_0=C_1 K^2 H,\quad 1\le v\le H,\qquad
                  u(y-\tau x)\equiv wv\bmod p .
$$
Each costs $K^{o(1)}$ factorizations. The congruence
defines a rank-two lattice of determinant $p$.
If there are two independent solutions, the count is
$O(U_0H/p)$. Indeed scale the two axes by $1/U_0,1/H$.
Both successive minima are bounded, so the count in the
unit box is at most a constant times the reciprocal of
their product by a reduced basis. Use Minkowski's second
theorem in the scaled lattice. This part costs $O(H^2)$
summed over the cells before restoring the mass and
divisor factor.

Otherwise, when there are solutions, they are multiples
of one primitive pair $(u_0,v_0)$ with $v_0>0$.
Dividing by their gcd preserves the congruence since
$v<p$. If the number of solutions is of dyadic size $T$,
then $|u_0|\ll U_0/T$, $v_0\ll H/T$. The number of
possible cells in this range is at most
$$
                \min(K^2,K^{1+o(1)}H^2/T^2).
$$
Indeed, scale $y-\tau x$ to $D x+E y$ with integer
coefficients of size $O(\sqrt p)=O(K^2)$ by the
[pigeonhole argument](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input).
For each $v_0$ the product $u_0(D x+E y)$ lies in a fixed
nonzero residue and has size $O(K^5 H/T)$. There are
$O(KH/T)$ integer lifts since $T\ll H$. Each admits
$K^{o(1)}$ divisor pairs and the second factor specifies
the cell by admissibility. This proves the cell count.

Multiply the minimum by $T$ and sum dyadically, splitting
at $T=H/\sqrt K$. The result is $O(K^{3/2+o(1)}H)$.
It also covers $H^2$ since $H\le K^{19/18}$. Restoring
$K^2$ proves (9), which also bounds the mean $m$ in
this range.

### 5.3. Pairing with the rectangle weights

For every translate, each nonzero $w_i$ has multiplicity
at most $K^{3+o(1)}$. Combining (7)–(9) gives
$$
 \mathbb E\left[\mathbf1_{\rm admissible}
       \max_c\sum_i |D_\tau(w_i)-m|^3\right]
    \ll K^{3+7/2+6+o(1)}H^5=K^{25/2+o(1)}H^5.                \tag{10}
$$
Indeed bound one power by the maximum on nonzero values
and sum the remaining square over **all** $w$. The latter
sum no longer depends on the translate, so averaging
over $\tau$ is legitimate even with the maximum.

The mean part of the row cost, by (6), is
$O(K^{-8} K^{35/9} K^2 H^2)$. For the deviation use
Hölder with exponents $3/2,3$ on the index sum and the
expectation. Its cost is
$$
       \ll K^{-8+o(1)}(K^{17/6})^{2/3}(K^{25/2}H^5)^{1/3}
         = K^{-35/18+o(1)} H^{5/3}.
$$
The column calculation is identical. This proves (2).

### 5.4. Arbitrary prescribed sets

There is a variant without a height condition. Replace
$F_H$ in (2) by any set $\Omega\subset G$ of size $M$
fixed before sampling $\tau$. The translate may still
vary freely. The resulting bound is
$$
           \ll K^{o(1)}(K^{-19/9}M+K^{-13/9}M^{5/6}).         \tag{11}
$$
Thus any $M\le K^{26/15-\epsilon}$ works at the nine
common comparisons alone, with no arithmetic assumption
on the selected ratios.

Use the same argument with the multipliers in $\Omega^{-1}$
for rows and $\Omega$ for columns. The mean is $O(K^2M)$.
The maximum at a nonzero value is $O(K^{3+o(1)}M)$.
Indeed for each multiplier, clearing the projection as
in Section 5.2 gives $l(D x+E y)$ of size $O(K^5)$
in one nonzero residue, giving $O(K)$ lifts, $K^{o(1)}$
factorizations per lift and then mass $K^2$.

For the variance consider one ray at height $d$.
The integer $u=kl$ has size $O(U)$, $U=K^3/d$, and
multiplicity $K^{o(1)}$. For a multiset $S$ of units
write $r_S(a)$ for the number of ordered pairs of ratio
$a$. Product collisions combining these integers and the
multiplier set are bounded by
$$
     \left(\sum_a r_{\{u\}}(a)^2\sum_a r_{\Omega}(a)^2\right)^{1/2}
           \ll K^{o(1)}(U+U^2/\sqrt p)M^{3/2}.
$$
This is Cauchy after equating the two ratios, with the
first multiset running over all the integers on the ray.
Its energy is at most $K^{o(1)}(U^2+U^4/p)$ by counting
two congruent integer products as in Section 5.1. The
other energy is at most $M^3$ since three entries fix
the fourth. Inversion preserves that energy.

Summing over rays and restoring the squared mass bounds
(7) by $K^{8+o(1)}M^{3/2}$. The cubic deviation in (10)
is now at most $K^{3+3+8+o(1)} M^{5/2}$. The same Hölder
step gives (11). The fixed-set hypothesis enters in (7),
where a single weighted point set must serve for all
projections in the coset.

## 6. Simultaneous tests at all slots

There is a tradeoff if we also want every comparison
involving a private cell. Fix $0<\epsilon<1/18$.
Use $F_{K^{19/18-\epsilon}}$ at all nine common-cell
comparisons. At the other 216 use arbitrary prescribed
sets of size at most $K^{4/9-\epsilon}$ containing one.
For example one may take all ratios of height at most
$K^{2/9-\epsilon}$ there. Let $\mathcal R_*$ be the
clean square with every one of these hits excluded.
Then
$$
          \mathcal D=\mathbb E\mathcal R_*
                         +O(K^{-\epsilon+o(1)}).               \tag{12}
$$
This excludes cross coincidences everywhere and leaves
30 distinct field values. The previous
[uniform choice](CUBIC_LINES.md#7-a-growing-set-of-forbidden-ratios-at-all-slots)
allows $K^{4/5-\epsilon}$ prescribed ratios at every
comparison. It gives more room at the 216 comparisons
and less at the nine common ones.

To check overlaps, expand inclusion-exclusion over
comparisons. Intersections involving only the nine
common tests cost at most (2) each, since their indicators
are constant on each pair of indices. For every other
intersection use the
[slot graph and tuple energies](CUBIC_LINES.md#71-energy-by-number-of-coordinates).
Fix the opposite tuple. A slot incident to any of the
216 tests has at most $Q=K^{4/9-\epsilon}$ possible values.
Call it restricted for this count. At least one such slot occurs on
each side of this intersection. Every other participating
slot is at the common cell and has at most
$P=O(K^{19/9-2\epsilon})$ possible values. Take $P\ge Q$.

On one side let $h$ count the selected row and column
coordinates and let $d$ denote the exponent for which the
mean squared norm of the tuple vector is $O(K^{-d+o(1)})$.
The table gives upper bounds on the number of tuples
in each class. A direction is fixed up to bounded choice
when some cycle of the slot graph has a nonzero alternating
sum for at least one form. This includes parallel edges
with different forms.

| Class | $d$ | Tuple count up to a constant |
| --- | ---: | ---: |
| Single edge | $1$ | $Q$ |
| Fixed direction, $h=2$ | $4$ | $P Q$ |
| Fixed direction, $h\ge3$, no unrestricted slots | $\min(6,h+2)$ | $Q^h$ |
| Fixed direction, $h\ge3$, one unrestricted slot | $\min(6,h+2)$ | $P Q^{h-1}$ |
| Fixed direction, $h\ge3$, at least two unrestricted slots | $\min(6,h+2)$ | $P^2 Q^{h-2}$ |
| Remaining graphs with two forms or adjacent edges | $\min(4,h)$ | $P Q^{h-2}$ |
| Remaining disjoint edges of one form, $h=4,6$ | $\min(3,h-1)$ | $P Q^{h/2-1}$ |

Here the energy column is exactly the
[earlier classification](CUBIC_LINES.md#73-extra-saving-for-fixed-rational-matrices).
For clarity, the tuple counts use the following details.

* At $h=2$ all edges are parallel. With multiple labels,
  take one restricted label and any other. These determine
  all the values by linearity of the three forms at the
  same cell. This uses only $P Q$ possibilities even if
  two other labels each have the larger budget.
* For fixed directions with $h\ge3$ use the
  [interpolation argument](CUBIC_LINES.md#72-the-graph-of-the-selected-slots).
  With no unrestricted slot it gives $O(Q^h)$.
  With one, absorb its form into the vertex variables
  and subtract a common origin. Fixing its value fixes
  one difference, leaving $h-2$ vertex variables and one
  form ratio. The remaining outputs have degree at most
  two in these $h-1$ parameters. With at least two,
  fix two values at the common cell. They determine the
  form ratios and the scaled difference there, hence any
  third label there too. Only $h-2$ vertex variables
  remain. In each case pull back the products of Lagrange
  indicators for the remaining restricted slots. They
  are independent on preimages of distinct realizable
  tuples, and have total degree $O(Q)$, giving the
  indicated power of $Q$ by polynomial dimension.
* In the last two classes there are no parallel edges,
  hence at most one unrestricted slot. All cycle sums
  vanish, so forest values determine all other labels.
  The forest has at most $h-1$ edges, or $h/2$ in the
  disjoint case.

Substitution shows each count is $O(K^{d-\epsilon})$
for its allowed $h\le6$. For instance the fourth power
of $Q$ with $P^2$ at $h=6$ has exponent at most
$(38+16)/9-8\epsilon=6-8\epsilon$. The disjoint case
there has $P Q^2$ of exponent $3-4\epsilon$.
Cauchy over the incident tuple pairs gives the square
root of the two count bounds times the two norms.
Average by Cauchy again. This costs $K^{-\epsilon+o(1)}$
per intersection, proving (12) in view of (1). The
number of intersections is independent of $K$.

## 7. Numerical and formal checks

The [calculation](checks/common_heights.py) uses the
[same sample and normalization](CUBIC_LINES.md#8-numerical-and-formal-checks)
including the factor 256 in squared quantities. It
combines all clean shapes at each $(b,z)$, then bins
the ordered pairs by the first ratio height or by the
minimum of the nine heights. Ties are counted once.
The [archive](checks/common_heights.csv) includes both
signed and absolute weights. The latter take absolute
values at the stage in (2), before averaging the sign
and denominators. The two-coefficient labels used to
identify $(b,z)$ in the sample are exact here. The
products $2mx,2my,5nx,5ny$ are below $p$, and $m,n$
are positive and coprime, so their ratio recovers the
vector and then the cell.

The table reports units of $10^{-6}$ apart from $K$.
The first test retains $\mathfrak h(\xi_{i',s}/\xi_{i,s})>K$.
The last two columns require **all nine** heights to
exceed $K$. No other cross tests are applied here.

| $K$ | Clean square | First test, signed | Nine tests, signed | Nine tests, absolute |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 82.477952 | −18.226686 | −2.017216 | 259.076627 |
| 5 | 52.396779 | −3.979258 | −3.160540 | 497.587801 |
| 6 | 24.474623 | −0.130901 | 0.121341 | 562.282225 |

At $K=6$ the first comparison alone still permits 1250
of 1296 field ratios. The small signed totals can reflect
substantial cancellation in this sample. These sizes
do not establish asymptotic decay. In particular (2)
estimates the **removed** part, while the last columns
measure the **retained** part.

The [tests](checks/test_common_heights.py) compare the
height sets with literal fractions and the compressed
products and bands with direct enumeration. They check
the projection variance, lattice split, private row
exchange and intercept exceptions, translated sets,
the exponents in Section 6, the earlier $K=4$ clean and
equal-input totals and the Möbius identity in Section 8.
Numba is optional for generating the archive.

[MixedCommonHeights.lean](BitstringSieve/MixedCommonHeights.lean)
checks the intercept alternative, factorization of six
private sums, the product inequality, projection and
centering bounds, the degree and cubic deviation steps,
the ratio energy inequality and exponent arithmetic.
The trace and stratification arguments, geometric and
divisor counts, passage to asymptotics and the resulting
height estimates remain outside Lean. From this directory
run

```text
python -B checks/common_heights.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. The next correlation

Equation (3) leaves a sum over a set of size comparable
to $p$. Take $J=\lfloor\sqrt p/2\rfloor$ and
$S=F_J\setminus F_K$. This single band has positive
density bounded away from zero since $2J^2<p$ and
there are $\asymp J^2$ reduced fractions up to $J$.
It has an exact expression in terms of **squares with
Möbius weights**. With the common $s$ slots define
$$
 \begin{aligned}
 \overline C(a)&=\mathbb E_{d,e,\sigma} C(a),\\
 W(X)&=\tfrac12\mathbb E\sum_{\xi\in G}
        \left(\sum_{1\le u\le X}(v_{u\xi}+v_{-u\xi})\right)^2,
        \qquad W(0)=0 .
 \end{aligned}
$$
For $0\le X\le J$, expand the square and scale $\xi$ by
one signed index. The two simultaneous choices of sign
are accounted for by $1/2$. Every reduced signed fraction
of height $h\le X$ then occurs exactly $\lfloor X/h\rfloor$
times. Thus
$$
 W(X)=\sum_{a\in F_X}\lfloor X/\mathfrak h(a)\rfloor\,\overline C(a).
$$
Möbius inversion gives
$$
 \boxed{\sum_{a\in S}\overline C(a)=
 \sum_{d\le J}\mu(d)\left[
    W(\lfloor J/d\rfloor)-W(\lfloor K/d\rfloor)\right].}       \tag{13}
$$
In particular the entire diagonal $\overline C(1)$ has
coefficient zero. Taking absolute values before this
cancellation would count that term with a large multiplicity.
Equivalently, subtract from each $W(X)$ its displayed
contribution from $a\in F_K$ to form $W_{>K}(X)$. Then
(13) is just
$\sum_{d\le J/(K+1)}\mu(d)W_{>K}(\lfloor J/d\rfloor)$.
This cuts the length from order $K^2$ to order $K$.

Here is the split of the first test in Section 7, in
the same $10^{-6}$ units. It is obtained by adding the
signed rows of the archive on each side of $J$.

| $K$ | $J$ | Ratios in $S$ | $K<\mathfrak h\le J$ | $\mathfrak h>J$ |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 8 | 64 | −13.506928 | −4.719757 |
| 5 | 12 | 144 | 0.554682 | −4.533941 |
| 6 | 18 | 360 | −0.170468 | 0.039567 |

For $\delta=|S|/(p-1)$ one also has
$$
 \sum_{a\in S}\overline C(a)
  =\delta\,\mathbb E Z_c^2+
   \mathbb E\sum_{\xi,\eta\in G}
       v_\xi v_\eta\big(\mathbf1_{\eta/\xi\in S}-\delta\big).
$$
The second term has no constant multiplicative frequency.
A useful target is an independent small bound on (13)
and on this centered term for the same band. Their
difference would control the clean square because
$\delta$ is bounded below. Controlling either term
alone would still allow an unknown contribution from
the other. The estimates in Sections 1–6 cover sets
of vanishing density. The two cubic lines, the full
mixed-character estimate and the prime-tuple conjecture
remain open.

The [Möbius calculation](MOBIUS_SQUARES.md) treats the
diagonal and thin strips in (13) at the original
parameter. It also gives a maximal mean-square bound
over quadratic phases inserted in the dilate sums.
