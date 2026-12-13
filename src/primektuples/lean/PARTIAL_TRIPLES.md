# Signed correlation on partial triples

The [cosets of size three](PRIME_COSETS.md#8-next-fixed-correlation)
leave a signed second difference of the Kloosterman correlation.
I split it according to the **two physical common cells**, before
averaging the trace products. This gives two savings at the original
gap and at phase zero.

* The entire contribution from parallel common cells is
  $O(K^{-1/27+o(1)})$ in absolute mass after the anchored rectangle
  sums. The cell ratio in this case is independent of the direction
  being averaged. Controlling long rational rays is essential here.
* For nonparallel cells one can subtract the direction mean of the
  partial-triple test with error $O(K^{-1/9+o(1)})$. The same bound
  applies to any one multiplicative frequency of the direction.
  One may remove any $K^{1/9-\epsilon}$ frequencies, chosen
  separately for each ordered pair of cells.

The two estimates hold separately for triples with one and with two
band elements. The second uses cancellation on the actual square
class of directions. The first uses a sixth moment with the common
cell restricted by its coordinate gcd. Sections 4–6 give the new
count needed for that restriction.

These are analytic arguments for review, using the earlier trace
inputs. The covariance of the two remaining functions of the
direction is open. Numerical and formal checks are in Section 8.

## 1. The signed sum before averaging

Keep the [common-cell setup](COMMON_HEIGHTS.md#1-statement) at
gap two with fixed rational forms. In particular $p\asymp K^4$ is
prime, $G=\mathbb F_p^\times$, $\Gamma=G/\{\pm1\}$, $n=(p-1)/2$,
$J=\lfloor\sqrt p/2\rfloor$ and $I=[K,2K)\cap\mathbb Z$.
Assume $3\mid n$ and choose a nontrivial cube root $\zeta$ in $G$.
Write $s(g)=\mathbf1_{K<\mathfrak h(g)\le J}$ for the rational
height band, extended evenly from $\Gamma$ to $G$. Set
$$
 r(g)=s(g)+s(\zeta g)+s(\zeta^2 g),\qquad
 F(g)=r(g)/3-s(g),\qquad F_j(g)=F(g)\mathbf1_{r(g)=j}.
$$
Both $F_1,F_2$ have sum zero on **every** triple. We have
$F=F_1+F_2$, with $|F|\le2/3$. Put all three tests equal to zero
at $0,\infty$. The kernel triple through one is empty by the
[cube norm argument](PRIME_COSETS.md#61-a-cube-root-of-unity).
When $k=n/3>3$ is prime the target is exactly the difference
$\Delta_k$ of (17) in that note. For composite $k$ use the same
orbit sum without an exact-order interpretation.

The original parameters are the short coprime denominators $d,e$
with $(de,1080p)=1$, sign $\sigma$, and $\tau$ uniform in
$C=(e/d)G^2$, where $G^2$ denotes squares. The vectors $b$ are in
any prescribed subset of the primitive box of height $O(K^2)$.
Write $l_b$ for the first scalar form after clearing a fixed
denominator. For active vectors $0<|l_b|\ll K^2$, with $O(K^2)$
lifts per value. For $z=(x,y)\in I^2$ let $a_{bz}(\tau)$ be the
clean sum over ordered rectangle pairs sharing exactly $z$, with
normalization $K^{-4}$ as in the common-cell setup. Set amplitudes
to zero on inadmissible grids and inactive vectors. We suppress
$d,e,\sigma$ in this notation.

The first input at $(b,z)$ is $l_b(y-\tau x)$ times a unit common
to all indices. For $z'=(x',y')$ put
$$
 D(z,z')=xy'-x'y,\quad
 M_{zz'}(\tau)=\frac{y'-\tau x'}{y-\tau x},\quad
 c_{bb'}=l_{b'}/l_b .
$$
For any of the three tests $f=F,F_1,F_2$, the functional is
$$
 \begin{aligned}
 \Delta(f)&=\sum_{g\in\Gamma} A(g) f(g)\\
  &= K^{-8}\mathbb E_{d,e,\sigma}
          \sum_{z,z',b,b'}\mathbb E_{\tau\in C}
      a_{bz}(\tau)a_{b'z'}(\tau)\, f(c_{bb'}M_{zz'}(\tau)).
 \end{aligned}                                                  \tag{1}
$$
This follows by expanding the folded autocorrelation $A$.
The sum uses active vectors. For $D=0$ take the constant
proportionality ratio even at a simultaneous zero. There the
amplitudes already vanish. For $D\ne0$, continue the fractional
linear function through the inadmissible directions when evaluating
the **test**. The amplitudes retain their zero convention. This
distinction matters when taking separate averages.

The known [anchored moment estimates](COMMON_HEIGHTS.md#4-using-the-short-denominator)
give
$$
 \mathbb E\sum_{b,z}|a_{bz}|^3\ll K^{17/6},\qquad
 \mathbb E\sum_{b,z}|a_{bz}|^2\ll K^{35/9}.                    \tag{2}
$$

## 2. Cancellation on the actual direction coset

Assume $D\ne0$. Then $M=M_{zz'}$ permutes the projective line,
since the nonzero integer determinant has size $O(K^2)<p$.
Write $\tau=\tau_0 u$ with $\tau_0=e/d$ and $u\in G^2$.
For any character $\psi$ of $G^2$ define
$$
 H_\psi(c)=\mathbb E_{u\in G^2}
       \overline{\psi(u)} f(c M(\tau_0u))\qquad(c\in G).
$$
A useful uniform bound, in **counting measure**, is
$$
                    \boxed{\sum_{c\in G}|H_\psi(c)|^2\ll 1.}    \tag{3}
$$

Indeed expand $f$ in the multiplicative characters $\chi$ of $G$
with coefficients normalized by $1/(p-1)$. Their squared moduli
sum to at most one. The principal coefficient vanishes, also
for each $F_j$ alone. For $\chi\ne1$, the multiplier is
$$
       \mathbb E_{u\in G^2}\overline{\psi(u)}\chi(M(\tau_0u)),
$$
with $\chi(0)=\chi(\infty)=0$. Extend $\psi$ to $G$ and use the
two characters cutting out the square class. Each resulting
complete sum is, up to a unit factor,
$$
        \sum_{\tau\in G}\nu(\tau)
           \chi(y'-\tau x')\overline{\chi(y-\tau x)}
$$
for a character $\nu$. The two nonzero roots are distinct.
Using a generator of the character group, the exponents there
are nonzero modulo $p-1$, even if $\nu$ is trivial. The
[Weil bound with the number of distinct roots](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
therefore gives $O(\sqrt p)$ uniformly. The normalized multiplier
is $O(p^{-1/2})$. Parseval in $c$ proves (3). This step also works
for any bounded mean-zero test on $G$.

### 2.1. Pairing with the actual scalar forms

For any two nonnegative weights $U_l,V_l$ on nonzero signed
integers of size $O(K^2)$, define
$$
 R(c)=\sum_{l'/l=c\bmod p}U_l V_{l'}.
$$
Then
$$
           \sum_c R(c)^2\ll K^{o(1)}\|U\|_2^2\|V\|_2^2 .        \tag{4}
$$
Expanding the square and interchanging the two primed indices
identifies this energy with that of the weighted **products**
$ll'$. Each nonzero residue has $O(1)$ integer product lifts
since $p\asymp K^4$. Each lift has $K^{o(1)}$ signed divisor
pairs by the [divisor bound](DENOMINATOR_TWISTS.md#2-two-uniform-means).
Cauchy on each product fibre proves (4).

Take $U_l=\sum_{b:l_b=l}|a_{bz}(\tau)|$ and similarly $V$ for
$z'$, at one fixed sample. Write
$L_z=(\sum_b|a_{bz}(\tau)|^2)^{1/2}$. The lift bound gives
$\|U\|_2\ll K L_z$. Cauchy with (3) and (4) gives
$$
 \sum_{b,b'}|a_{bz}a_{b'z'}|\,|H_\psi(c_{bb'})|
           \ll K^{2+o(1)} L_z L_{z'} .                         \tag{5}
$$
Sum over ordered cell pairs, using
$(\sum_z L_z)^2\le K^2\sum_z L_z^2$. Restore $K^{-8}$ and average.
By (2) the cost is $K^{-8+4+35/9+o(1)}=K^{-1/9+o(1)}$.

Thus in the nonparallel part of (1) one can replace the test by
$$
       f(cM(\tau_0u))-\sum_{\psi\in\mathcal P_{zz'}}
                                  H_\psi(c)\psi(u)              \tag{6}
$$
at total cost $O(mK^{-1/9+o(1)})$ whenever each chosen set has
size at most $m$. The sets may depend on $d,e,\sigma$ and the
ordered cells, and may be chosen after inspecting the correlations.
They are common to the vector pairs for those cells. In particular
one can remove the mean, even though averaging over the square
class need not give zero.

### 2.2. Small nonzero determinants

For $1\le R\le K^2$ the contribution with $0<|D|\le R$ costs
$O(R K^{-1/9})$ even in absolute mass. Write $z=j(a,b_0)$ with
$\gcd(a,b_0)=1$. Nonzero determinants are multiples of $j$, so
there are at most $2R/j$ possible values. For each value, solutions
for $z'$ are spaced by the primitive step $(a,b_0)$, giving
$O(j)$ choices. The row degree including the second vector is
$O(K^4 R)$ and the same holds for columns. Apply
$2|a_i a_{i'}|\le |a_i|^2+|a_{i'}|^2$ and (2).

The divisor $j$ cancels in that argument because the determinant
is nonzero. At zero there is always one possible value. Its
multiplicity is precisely the difficulty addressed next.

## 3. Long rays at determinant zero

For a dyadic $1\le U\le 2K$ let $Z_U$ be the set of cells
with $U\le\gcd(x,y)<2U$. We will prove the bound
$$
  \boxed{\mathbb E\sum_{z\in Z_U,b}|a_{bz}|^2
                     \ll K^{4-1/27+o(1)}/U+K^2.}              \tag{7}
$$
There are $O(K^2/U)$ such cells. The point of (7) is the
saving beyond $K^2$ per cell on this scale.

Each cell in $Z_U$ has $O(U)$ parallel partners in the whole
grid. By symmetry the absolute contribution of all parallel
pairs in (1), even with the test replaced by one, is bounded by
$$
       \ll K^{-8} K^4\sum_U U\,
                  \mathbb E\sum_{z\in Z_U,b}|a_{bz}|^2
          \ll K^{-1/27+o(1)}.                                 \tag{8}
$$
Here $K^4$ counts possible second vectors. This argument takes
absolute values after adding the rectangles through one cell.
It cannot be applied to the individual products of 16 traces
before that summation.

### 3.1. Reduction to a restricted sixth moment

Use the [single rectangle average](COMMON_HEIGHTS.md#2-a-sixth-moment-through-one-cell)
$B_z(\lambda,u,v)$ with independent uniform field parameters.
It averages the two products of four Kloosterman traces through
$z$ with scalars $u,v$ and normalization $K^{-2}$. It vanishes
unless $\lambda uv(u-v)\ne0$. The needed estimate is
$$
 \frac{U}{K^2}\sum_{z\in Z_U}\mathbb E_{\lambda,u,v}|B_z|^6
                   \ll K^{-5-1/18+o(1)}.                       \tag{9}
$$
Use the original [transfer through the short denominator](COMMON_HEIGHTS.md#4-using-the-short-denominator)
at each fixed $z$. In the $K^{-4}$ vector average the parameter
measure is dominated by $O(K^2)$ times uniform mass for both
rectangle factors. For their product $a^*_{bz}$ before removing
extra overlaps and input collisions, $2|uv|^3\le |u|^6+|v|^6$
gives
$$
 \frac{U}{K^6}\mathbb E\sum_{z\in Z_U,b}|a^*_{bz}|^3
              \ll K^{-3-1/18+o(1)}.
$$
The measure on the left has bounded mass. Hölder gives the
second moment on this scale with exponent $-2-1/27$.
The two errors in the same transfer proof have total squared
cost $O(K^2)$ over **all** indices in expectation. Indeed the
extra-overlap error has normalized second moment $O(K^{-4})$,
and the bounded internal-collision error has that normalized
first moment. Restrict their squares by positivity. This
proves (7) given (9).

## 4. A nonzero hyperplane level in the rectangle moment

We need an improvement over the usual exceptional-set count
when the anchor lies on a fixed ray. For clarity write the
complete sum in the expansion of (9) as
$$
 \begin{aligned}
 T_z(X,Y)&=\sum_{\lambda uv(u-v)\ne0}
       \prod_{i=1}^6 H_i(\lambda,u)H_i(\lambda,v),\\
 H_i(\lambda,u)&=\prod_{(a,b_0)\in\{x,X_i\}\times\{y,Y_i\}}
              \mathrm{Kl}_2(u(a+\lambda b_0)).
 \end{aligned}
$$
In this formula take the two choices in each coordinate **with
multiplicity** if entries coincide. Valid private coordinates
require $X_i\ne x$ and $Y_i\ne y$, with repeats across $i$
allowed. For fixed $z$ the sixth moment equals
$K^{-12}p^{-3}\sum_{X,Y\ {\rm valid}}T_z(X,Y)$ on the short grid.

Call a tuple exceptional if $|T_z|>C_0p^{3/2}$ for a sufficiently
large uniform constant. We use the following facts.

1. For fixed nonzero $x,y$ and fixed valid $Y$, there are
   $O(K^5)$ exceptional $X$ on the grid, and conversely.
2. With the same parameters, on any hyperplane
   $\sum_i d_i X_i=c$ defined over the base field with
   $\mathbf d\ne0$ and $c\ne0$, there are only $O(K^4)$
   exceptional $X$.
3. All valid exceptional points satisfy one fixed nonzero
   equation $P(X/x,Y/y)=0$ of bounded degree. The polynomial
   can depend on the prime, but is common to the anchors.

### 4.1. Complete moments on the sections

Over any extension of size $q$ expand the sum of $|T_z|^2$
over the private rows. Use the lifted additive character and
the normalization $q^{-1/2}$ for each Kloosterman sum.
For two parameter triples $e=(\lambda,u,v)$ and $e'$ the
common row gives a bounded factor. Each private row has
a function $G_i(w)$ which is a product of the eight traces
with arguments
$$
 \alpha(w+\lambda b_0),\quad
 \alpha\in\{u,v\},\quad b_0\in\{y,Y_i\}
$$
and their primed counterparts. As in the
[six private rows argument](COMMON_HEIGHTS.md#21-six-private-rows),
apart from $O(q^3)$ pairs of edges, **every** private row
has a singleton affine argument. Indeed a different unordered
slope set gives one. Equal slope sets require $\lambda'=\pm
\lambda$ to avoid a singleton even in one row, by subtracting
the two distinct shifts.

For the other pairs each normalized additive Fourier coefficient
of every $G_i$ is $O(q^{-1/2})$, including frequency zero.
This is the singleton estimate with a linear additive twist.
The [product theorem of Fouvry, Kowalski and Michel](https://arxiv.org/pdf/1405.2293#page=5)
applies to the distinct affine transformations of the rank-two
Kloosterman sheaf with their multiplicities. One singleton is
enough for the symplectic parity condition, and the rank-one
additive twist is allowed. Equivalently, on the common open
the singleton gives a standard representation in an independent
$\mathrm{SL}_2$ factor, so no rank-one constituent can occur.
Deleting or restoring the bounded set of singular arguments
costs $O(1/q)$ in the mean.

For unrestricted $X$ the six savings give
$$
        \sum_{X\in\mathbb F_q^6}|T_z(X,Y)|^2
             \ll q^6(q^3+q^6 q^{-3})\ll q^9.                   \tag{10}
$$
Use the unmasked private rows here. Sum over valid columns to
get $O(q^{15})$ with both validity tests by positivity.
Transposition and $(\lambda,u,v)\mapsto(1/\lambda,\lambda u,\lambda v)$
give the opposite fixed section.

For the hyperplane of item 2 define the normalized fibre average
$$
 B(b)=q^{-5}\sum_{\mathbf d\cdot X=b}\prod_i G_i(X_i).
$$
For each good pair, additive orthogonality and Parseval give
$$
 \mathbb E_b |B(b)|^2
   =\sum_{\xi\in\mathbb F_q}\prod_i|\widehat G_i(d_i\xi)|^2
   \ll q^{-5},                                                \tag{11}
$$
where the transforms use normalized sums. This includes
$d_i=0$. To use (11) at the **specified** nonzero level $c$,
reindex both parameter triples simultaneously by
$$
            (\lambda,u,v)\mapsto(a\lambda,u/a,v/a),
                    \qquad a\in\mathbb F_q^\times .
$$
Good pairs stay good. The new private row at $a w$ equals
the old one at $w$. Thus its product average on the hyperplane
is the old $B(c/a)$. The common row can change but remains
bounded independently of the reindexing. Taking absolute values
after the private average, then averaging in $a$, costs
$O(q^{-5/2})$ by (11) since $c/a$ runs over all nonzero levels.
The exceptional edge pairs are still bounded trivially. Hence
$$
   \sum_{\mathbf d\cdot X=c}|T_z(X,Y)|^2
         \ll q^5(q^3+q^6 q^{-5/2})\ll q^{17/2}.                 \tag{12}
$$
This argument does not give the same estimate at $c=0$.

### 4.2. Return to the grid

Use [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one as in the
[earlier stratification](COMMON_HEIGHTS.md#22-exceptional-values).
The same compact direct image of 48 Kloosterman phases with
Tate twist 24 has integral weights and uniformly bounded
complexity. Fixing an anchor and columns, or parametrizing a
base-field hyperplane by five affine coordinates, preserves
bounded complexity. Apply the result to the unmasked row
sections in (10), (12), and to the valid open for the global
bound with anchor $(1,1)$. The weight-four loci have dimensions
at most
$$
             9-4=5,\qquad \lfloor17/2\rfloor-4=4,\qquad
             15-4=11
$$
respectively and bounded degree. Intersect with the grid by
coordinate slicing. For the hyperplane use the five free
coordinates. This proves items 1 and 2. For item 3 take a
nonzero bounded-degree equation for the last locus in 12
variables. Dividing the row coordinates by $x$ and the columns
by $y$ just reindexes the complete triples, proving the claim.

## 5. A homogeneous count with one short coordinate

Here is the grid estimate needed twice below. Let $m=6$ or
$12$, $1\le D\le H\ll K$. For an absolutely irreducible
homogeneous equation of bounded degree at least two in $m+1$
coordinates, the number of integer solutions modulo $p$ with
$$
              0<|v_0|\le D,\qquad |v_i|\le H\quad(i>0)
$$
is at most
$$
                     K^{o(1)} H^{m-1}D^{1-1/m}.                \tag{13}
$$
The polynomial may have coefficients in the algebraic closure.
This extends the [equal-side line count](COMMON_HEIGHTS.md#31-seven-coordinates).
We give details because a loss of a full short side would
remove the improvement in (9).

### 5.1. The covering lines

First take primitive integer vectors. Put $V=DH^m$ and
$S=\operatorname{diag}(D,H,\ldots,H)$. Measure points by
$\|S^{-1}v\|_2$ and integer linear forms by $\|Sh\|_2$.
The lattice of forms killing a primitive point $v$, in these
scaled coordinates, has rank $m$ and covolume
$V\|S^{-1}v\|_2\ll V$. Indeed complete a basis by a form of
value one at $v$ and compute the perpendicular height.
By [Minkowski's second theorem](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf#page=37)
one can choose $m-1$ independent such forms with product of
lengths $O(V^{(m-1)/m})$. Their common kernel is a rational
plane through the point. In the scaled point metric the full
rank-two kernel lattice has covolume $\ll V^{-1/m}$. To see
the factor $1/V$, the complementary minors of the unscaled
forms are a nonzero integer multiple of the primitive minors
of a saturated kernel basis. Scaling the forms multiplies
each minor by $V$ times the scaling factor on the complementary
point minor.

Take a reduced basis $v,w$ of this plane lattice with scaled
lengths of dyadic sizes $A\le B$ and write $t=AB\ll V^{-1/m}$.
The product is comparable to the covolume by the reduced basis
angle. We have $A\gg1/H$ and $DB\gg1$ since the plane contains
a point of nonzero first coordinate. In fact $B\ll H V^{-1/m}\le1$
by the product bound and the lower bound for $A$. For each plane
there are $\gg B/A$ basis pairs within fixed enlargements,
by adding multiples of $v$ to $w$. We may take $w_0\ne0$
throughout. If $v_0\ne0$ omit at most one multiple, and
otherwise $w_0$ is already nonzero. The reduction of a basis
has rank two by saturation.

The count of planes in one block satisfies
$$
 \#\{\text{planes}\}\ll (1+DA)(HA)^m\,DB(HB)^m\,A/B
 \ll V^2 t^{m+1}
$$
using $(1+1/(DA))A/B\ll1$.
If the reduced line in projective space is not contained in
the hypersurface, its binary restriction gives only boundedly
many directions. Different primitive directions from the box
stay distinct modulo $p$ by $O(H^2)<p$. This costs
$O(V^{1-1/m})$ per block, precisely the power in (13).

### 5.2. Lines contained in the hypersurface

The number of lattice points per plane is $O(1/t)$. Let the polynomial be $P$.
Call a reduction of $v$ a vertex here if its directional
derivative $\partial_v P$ is the zero polynomial. These
directions form a linear subspace of affine dimension at most
$m-2$. In characteristic larger than the degree the polynomial
would otherwise depend on at most two independent linear forms
and would factor over the algebraic closure.

* For a nonvertex $v$, the number of choices on $P=0$ is
  $O((1+DA)(HA)^{m-1})$. At level $v_0=0$ the restriction
  is nonzero by irreducibility. At any nonzero level this
  follows by homogeneity. The second vector lies on both
  $P=0$ and $\partial_v P=0$ by containment. The latter is
  nonzero of smaller degree, so the intersection has dimension
  at most $m-1$, and at most $m-2$ at each nonzero first
  coordinate by homogeneity. Thus $w$ has $O(DB(HB)^{m-2})$
  choices.
* For a vertex with $v_0\ne0$ the first count is
  $O(DA(HA)^{m-3})$ by the subspace dimension. If $v_0=0$
  it is $O((HA)^{m-2})$. Their sum is $O((HA)^{m-2})$
  since $D\le H$. Count $w$ just on $P=0$, with
  $O(DB(HB)^{m-1})$ choices.

All counts are by the same bounded-degree grid slicing.
After multiplying by $A/B$ and by $1/t$, the two bounds
are at most $V^2t^{m+1}$ times, respectively,
$$
          \frac{O(1)}{H^3t^{5/2}},\qquad
          \frac{O(1)}{D H^3t^3}.
$$
For the first use $B\ge\sqrt t$ after cancellation.
All the resulting powers of $t$ are positive. At the upper
cutoff $t\asymp V^{-1/m}$ the extra factors are bounded since
$V^{5/(2m)}\le H^3$ and $V^{3/m}\le D H^3$. There are only
logarithmically many dyadic sizes per variable. Finally divide
out the coordinate gcd $g\le D$ and sum the primitive estimate
with sides $D/g,H/g$. The power of $g$ in the denominator
exceeds one. This proves (13).

## 6. Exceptional tuples with a gcd restriction

Write $z=j(a,b_0)$ with $j\asymp U$ and primitive positive
$(a,b_0)$ of height $\asymp D=K/U$. At the endpoint take
$D=\max(1,K/U)$, so $UD\asymp K$. There are $O(D^2)$
rays and $O(UD^2)$ cells. All side bounds below allow constant
enlargements, using e.g. $2K$ for a long side.

We claim that the number of valid exceptional triples $(z,X,Y)$
on this grid is
$$
          \ll K^{o(1)}\,UD^2 K^{11}
                   \min(U^{-1/12},D^{-1/6}).                  \tag{14}
$$
Factor the equation from Section 4.2 over the algebraic closure.
We count only points that are also exceptional. A factor in
only one group of private coordinates costs $O(K^{10})$ per
anchor, using the grid bound on that side and item 1 of
Section 4 on the other. The same cost holds for any affine
linear factor involving both groups. Indeed for fixed $z$ it
has the form
$$
                \mathbf d\cdot X=c+\mathbf b\cdot Y
$$
with both coefficient vectors nonzero. If the equation is not
defined up to scaling over $\mathbb F_p$, its base-field solutions
are empty or satisfy at least two independent linear constraints,
by expanding the coefficients in a basis. Otherwise for $O(K^5)$
choices of $Y$ the right side is zero and we use item 1. For
all remaining valid $Y$ use item 2, at cost $O(K^4)$ per column
tuple. This is the step that would fail with only the original
section estimate.

### 6.1. Fix the ray

For a remaining irreducible factor $P_0$ of total degree $h\ge2$,
the equation on this ray becomes
$$
             j^h P_0(X/(ja), Y/(jb_0))=0 .
$$
This is an irreducible homogeneous equation in $j$ and 12 private
coordinates. Setting $j=1$ gives an invertible linear change in
$P_0$ and the homogenization has no factor $j$. Apply (13) with
$m=12$ and short side $O(U)$. The cost per ray is
$K^{11+o(1)}U^{1-1/12}$. Summing gives the first bound of (14).

### 6.2. Fix the gcd

Now fix $j$ and the second primitive coordinate $b_0$, dropping
coprimality for an upper bound. Let $Y$ range over the private
columns. For each such tuple specialize the same factor to
$$
        a^h P_0(X/(ja),Y/(jb_0)),\qquad h=\deg_X P_0 .
$$
Here $h$ denotes degree in the first group only. We seek at most
$K^{11+o(1)}D^{1-1/6}$ exceptional choices of $(a,X,Y)$.
For a nonzero specialization any nonlinear irreducible factor
is covered by (13) with $m=6$, costing
$K^{5+o(1)}D^{1-1/6}$ per $Y$. A linear factor with nonzero
$a$ coefficient either has no solution for $a\ne0$ or gives
a nonzero level in the private rows. Use item 2 of Section 4
for each $a$, at cost $O(DK^4)$ per $Y$. As above, a level
not defined over the base field costs at most $O(K^4)$ per
$a$ by linear algebra.

The remaining issue is a central linear factor $\ell(X)$
independent of $a$. We give the spacing argument, including
the identically zero specialization. For each private coordinate
$e_i$ choose an integer vector $w_i$ of bounded size, independent
of $e_i$, so that
$$
 P_0(w_i+t e_i,Y')\ne0\quad\text{as a polynomial in }Y'
                      \quad\text{for every scalar }t.
$$
This uses the [varying hyperplane construction](EVEN_RATIOS.md#52-mixed-factors-and-varying-hyperplanes).
The coefficients of $P_0$ as a polynomial in $Y'$ have gcd one
in the first group by mixed irreducibility. The univariate Bézout
identity in coordinate $i$ gives a nonzero bounded-degree
denominator in the other five coordinates. Choose their bounded
integer values off its zero set and put $(w_i)_i=0$.

Put $R=\lfloor D^{1/6}\rfloor$. Discard the $Y$ such that
$P_0(w_i+t e_i,Y/(jb_0))=0$ for some $i$ and some
$t=u/v$ with $|u|\le R$, $1\le v\le R$. There are
$O(R^2 K^5)$ such $Y$, including every identically zero
specialization. For each valid discarded $Y$ there are only
$O(DK^5)$ exceptional $(a,X)$ by item 1.

On the rest, a central linear factor also divides
$P_0(X,Y/(jb_0))$ by setting $a=1/j$ in the homogeneous
specialization. Choose $i$ with $\ell(e_i)\ne0$. In a slice
parallel to $e_i,w_i$ no two solutions can differ by
$u e_i+v w_i$ with $|u|,|v|\le R$ and $(u,v)\ne(0,0)$,
since $v\ne0$ and this would give a discarded slope. Formally,
complete the two directions to a basis by four coordinate
vectors and clear the bounded common denominator of its
coordinates. The same slope argument applies to the cleared
differences. Any two differences in the slice have integer
determinant $O(K^2)$ vanishing modulo $p$, hence zero. Thus
there are $O(K/R)$ points on one real line per slice and
$O(K^5/R)$ choices of $X$.

The discarded tuples and central factors cost at most
$$
           O(DR^2 K^{10}+D K^{11}/R)
                   \ll K^{11} D^{1-1/6}
$$
since $D\le K$. Sum over $j,b_0$ to get the second bound
of (14).

### 6.3. Finish the moment bound

If $U\ge K^{2/3}$ use the first saving in (14). Otherwise
$D\ge K^{1/3}$ and the second suffices. Either gives
$K^{-1/18}$. Relative to the full count $UD^2 K^{12}$,
the exceptional proportion on this scale is therefore at
most $K^{-1-1/18+o(1)}$.

As in the [original sixth moment](COMMON_HEIGHTS.md#22-exceptional-values),
a tuple with no singleton private corner has only three or
fewer distinct private pairs. There are $O(K^6)$ such tuples
per anchor and the trivial scalar bound suffices. With a
singleton, away from $O(1)$ directions the two complete scalar
sums each have square-root cancellation. Removing the diagonal
costs $O(p)$ per direction. The exceptional directions cost
$O(p^2)$ in total, so $|T_z|\ll p^2$. Nonexceptional tuples
have $|T_z|\ll p^{3/2}$. The normalized bound in (9) is thus
$$
          \ll K^{-6}+p^{-3/2}+K^{-1-1/18+o(1)}p^{-1},
$$
proving (9), (7) and the parallel-pair estimate (8).

## 7. The remaining direction correlation

Use $\operatorname{Cov}_C(w,h)=\mathbb E_C(wh)-
\mathbb E_C(w)\mathbb E_C(h)$ for real functions. Equations
(5), (8) and Section 2.2 give, for $1\le R\le K^2$,
$$
 \boxed{\begin{aligned}
 \Delta(f)
 &= K^{-8}\mathbb E_{d,e,\sigma}
       \sum_{\substack{z,z',b,b'\\ |D(z,z')|>R}}
       \operatorname{Cov}_{C}
       \big(a_{bz} a_{b'z'},\, f(c_{bb'}M_{zz'})\big)\\
 &\quad + O\!\left(K^{o(1)}
                (K^{-1/27}+ R K^{-1/9})\right).
 \end{aligned}}                                               \tag{15}
$$
For example $R=K^{1/9-\epsilon}$ gives $o(1)$ for any fixed
$0<\epsilon<1/9$. The mean term can also be removed with
$R=0$, keeping all nonparallel cells. For the original question
use $f=F$. This reduction needs no averaging of the prime, gap,
band or relative indexing of the two coset lists.

There is a concrete order-three action inside each remaining
pair. On the projective line define
$$
       T=M^{-1}\circ(g\mapsto\zeta g)\circ M.
$$
Then $T^3=1$ and the only fixed points are the zero and pole
of $M$. For instance
$$
      M^{-1}(g)=(y'-g y)/(x'-g x).
$$
The three values $M(\tau),M(T\tau),M(T^2\tau)$ sum to zero
whenever they are finite. Extend
$W(\tau)=\mathbf1_C(\tau)a_{bz}(\tau)a_{b'z'}(\tau)$ by
zero to the whole projective line. With $h(\tau)=s(c M(\tau))$,
also set to zero at the zero and pole, the exact identity is
$$
 \sum_\tau W(\tau) F(c M(\tau))
   =\frac13\sum_\tau h(\tau)
       \big(W(T\tau)+W(T^2\tau)-2W(\tau)\big).                 \tag{16}
$$
Reindex the two nonidentity terms to prove it. For $F_j$
multiply $h$ by the orbit-invariant indicator $r(cM)=j$.
The square class must stay inside $W$ since $T$ need not
preserve it. The same identity represents the covariance in
(15) after replacing $W$ by
$\mathbf1_C(a_{bz}a_{b'z'}-\mathbb E_C(a_{bz}a_{b'z'}))$.
The two removed directions are fixed points with zero test.

The two complementary orders can also be treated separately
in the reduction. For $n=3k$ with $k>3$ prime, put
$$
     F^{(3)}(g)=-\frac1n\sum_{\operatorname{ord}\chi=3}
                                     B_\chi\overline{\chi(g)} .
$$
This is real, mean zero and bounded by two. Its pairing with
$A$ equals the negative raw order-three contribution. The
test $F-F^{(3)}$ gives the negative raw order-$3k$ contribution
by [the complementary-order identity](PRIME_COSETS.md#61-a-cube-root-of-unity).
Both obey (15) since only boundedness and zero mean were used
in its proof. For $F^{(3)}$ the error bounds even gain a factor
$K^{-1/2+o(1)}$ by the [Burgess estimate for $B_\chi$](PHASE_ZERO.md#51-a-sparse-set-and-the-energy-variance).
This does not control either remaining covariance.

## 8. Numerical and formal checks

The [calculation](checks/partial_triples.py) recomputes the
clean rectangles retaining the vector and common cell. It
groups vectors with the same first scalar at that cell before
forming the Gram matrix over the allowed denominator scales.
It then sums each ordered pair by absolute cell determinant and
by its ratio in the sign quotient. Summing the determinant
layers reproduces every folded entry of the
[earlier archive](checks/mobius_correlations.csv). The factor
256 in squared trace quantities is unchanged.

At $K=8$, $p=4099$, $k=683$, the following entries from the
[determinant table](checks/partial_triples_by_det.csv) are in
units of $10^{-9}$. The two right columns include the minus
sign in [the complementary-order identity](PRIME_COSETS.md#61-a-cube-root-of-unity).

| Common cells | One band element | Two band elements | $\Delta$ | Minus order 3 | Minus order 2049 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Parallel | 0.707395 | 0.650391 | 1.357786 | 129.918047 | −128.560262 |
| Nonparallel | −3.994898 | 5.045068 | 1.050170 | 0.544929 | 0.505241 |
| All | −3.287503 | 5.695459 | 2.407956 | 130.462976 | −128.055021 |

Almost all the large opposing order contributions here come
from parallel cells. There is also a simple explanation at the
ratio level. Across **all** cells the identity ratio alone adds
$-2 A(1) B_{\chi_3}/n=129.817815$ in these units to the first
order column, since the two cubic characters have $B_{\chi_3}=-17$.
It adds exactly the opposite amount to the other column because
$F(1)=0$. This term includes all matches of folded inputs, even
ones between different cells. The determinant split and the
identity-ratio split are distinct.

For the nonparallel pairs split (1) into the product of means
and covariance on the actual square class, with $R=0$ in (15).

| Term | One band element | Two band elements | Both |
| --- | ---: | ---: | ---: |
| Product of means | −0.023701 | 0.056273 | 0.032572 |
| Covariance | −3.971198 | 4.988795 | 1.017598 |

The [tests](checks/test_partial_triples.py) check the odd element
formula, determinant counts, direction-coset means, fractional
linear cycles, weighted ratio energy and reconstruction of
the orbit sums. The table also includes $K=5,6$ where $n/3$
is composite. The frequency test is always that the character
be nontrivial on the order-three subgroup. For these two
additional primes $9\mid n$, so order three itself is trivial
on that subgroup and its column is zero. No decay rate is
inferred from the samples.

[MixedPartialTriples.lean](BitstringSieve/MixedPartialTriples.lean)
proves the orbit and covariance identities, weighted
ratio-to-product energy identity, a fibre bound, the finite
complex orthogonality identity, scaling and ray identities
and exponent checks. The analytic estimates, stratification,
lattice counts and asymptotic conclusions are outside Lean.
From this directory run

```text
python -B checks/partial_triples.py 5
python -B checks/partial_triples.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The full computation includes rebuilding the $K=8$ rectangle
sums and takes several minutes. The test suite regenerates
the smaller $K=5$ table and compares all three totals against
the existing archive.

## 9. Next arithmetic question

The remaining sum in (15) is over nonparallel cells. Its
kernel is a fractional linear change of the height test.
Equation (16) gives three explicit directions at which the
same pair of trace products is evaluated. The natural next
question is whether the trace products at these directions
cancel after weighting by the short fractions, with the
original short denominator retained. The bound for any sparse
set of direction frequencies leaves the collective sum over
the others open. The principal energy estimate and the
prime-tuple conjecture also remain open.

The [next calculation](DIRECTION_CYCLES.md) estimates (16)
on the short fractions for each expanded nonparallel pair.
It also bounds the total contribution of selected families by
counting possible polynomial matches in a second moment.
