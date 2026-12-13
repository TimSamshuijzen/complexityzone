# Exactly one common private row

The [one-row problem](CROSSING_CELLS.md#7-the-next-dependence-to-isolate)
concerns two shapes with just one common row, private to both,
and six different columns. I get a power saving for the row
inner product itself and a restriction on the samples that can
still contribute to the weighted sum.

* After averaging the anchor cells, the **mean square of the
  row inner product** is $O(K^{-3/5})$. The direct singleton
  count in the previous note gave $O(1)$.
* The full signed sum, including the two other rectangles,
  costs $O(K^{-1/20})$ **outside** the simultaneous large
  values in (4) below. This includes all the original
  large-anchor restrictions if desired.
* The unrestricted bound here is $O(K^{1/10})$. The
  [later shifted moment](ALIGNED_EDGES.md) gives a power
  saving without a sample restriction. Equation (21) gives a
  sufficient estimate involving the third moment of squared
  row lengths. No independence of the anchors is assumed.

The main step is to average the two anchor columns before
estimating the common row. A six-cycle moment bounds the
resulting matrix. Independent random colors enforce the exact
row and column conditions without introducing extra overlaps.

## 1. The target and the sample restriction

Use the [sampling law and shape weights](CROSSING_CELLS.md#1-the-two-comparisons-on-shapes).
Thus $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$I=[K,2K)\cap\mathbb Z$ and $G_p=\mathbb F_p^\times$.
The coprime denominators $d,e$ are uniform in $(K^2,2K^2]$
with $(de,1080p)=1$. Given these, take a uniform sign $\sigma$
and $\tau$ uniform in $(e/d)G_p^2$. Both anchors use the same
sample $\omega=(\gamma,\tau)$ with
$\gamma=2\sigma g_0/(1080e^3)$, $g_0$ fixed. Excluded grids
have zero weights and keep their original probability mass.
The grid is admissible when the $K^2$ labels
$L_\tau(x,y)=\tau(y-\tau x)$ are distinct and nonzero.

Take any prescribed subset of the primitive box of height
$O(K^2)$. The fixed rational linear forms $s,t,r$ are pairwise
independent. Keep vectors $b$ with nonzero distinct values
$s(b),t(b),r(b)$ and often suppress $b$ in these values.
For $j=t,r$ define the real matrix
$$
 M_j(x,y)=f(\gamma s L_\tau(x,y))f(\gamma j L_\tau(x,y)),
 \qquad G_j=K^{-1}M_jM_j^{\mathsf T},                            \tag{1}
$$
where $f$ is the normalized rank-two Kloosterman trace.
Each entry of $M_j$ has magnitude at most 4. Set the matrices
to zero on excluded grids.

An anchor is $i=(b,z)$ with $z=(x,y)\in I^2$.
A shape has private corners $(X_1,Y_1),(X_2,Y_2)$ with
distinct row and distinct column triples. Its weight $w_i(P)$
is the product of $M_t$ over the four cells of the first
rectangle and $M_r$ over the four cells of the second, zero
unless the 15 labelled slots are clean. The two copies of
the $s$ input at $z$ count as one slot. Define $\mathcal R$
by
$$
 \{x,X_1,X_2\}\cap\{x',X'_1,X'_2\}=\{X\},\quad X\ne x,x',
 \qquad \{y,Y_1,Y_2\}\cap\{y',Y'_1,Y'_2\}=\varnothing .
$$
For an event $E$ on samples put
$$
 \mathcal T(E)=K^{-12}\mathbb E_\omega \mathbf1_E
   \sum_{i,i'} W_{ii'}(\omega)\,
      K^{-4}\sum_{P,P'} w_i(P)w_{i'}(P')\mathbf1_{\mathcal R}.   \tag{2}
$$
The main weight uses the
[signed height test](LARGE_HEIGHT.md#1-the-sum-and-the-cutoff),
$$
 W_{ii'}=\mathbf1_{xy'\ne x'y}
 F((s'/s)(y'-\tau x')/(y-\tau x)).
$$
The argument allows any $|W_{ii'}|\le1$ independent of the
two shape choices once the sample and anchors are fixed.
This includes the
[exceptional-anchor event](ANCHOR_TAILS.md#5-returning-to-the-signed-sum)
formed with the original, unrestricted anchors.

### 1.1. Three statistics of the same sample

For each matrix in (1), suppressing $j,b$, set
$$
 B=K^{-1}\operatorname{tr}G^3,\quad
 d_X=(G^2)_{XX}=\sum_U G_{XU}^2,\quad
 D=\sum_{X\ne U}G_{XU}^4,\quad U_3=K^{-1}\sum_X d_X^3.
$$
The symbol $d_X$ here is a row statistic. It is unrelated
to the denominator $d$. For $Z=B,D,U_3$ let
$$
          \mathcal Z=1+K^{-4}\sum_b\sum_{j=t,r} Z_{bj}.          \tag{3}
$$
The added 1 covers constants and empty families. Retain the
event
$$
 \boxed{E_*=\{\mathcal B>K^{3/5},\quad
              \mathcal D>K^{1/5},\quad
              \mathcal U_3>K^{9/10}\}.}                          \tag{4}
$$
Then
$$
 \boxed{
 \mathcal T(\mathrm{all})=\mathcal T(E_*)+O(K^{-1/20}),\qquad
                   \Pr(E_*)\ll K^{-3/5}.}                       \tag{5}
$$
In fact the complementary estimate works with absolute
values separately at each sample and anchor pair, after
summing over the shapes. The probability bound gives no
corresponding bound on the weighted contribution from $E_*$.

## 2. First moments and a six-cycle estimate

The arithmetic inputs for the sample energies are
$$
 \mathbb E\mathcal B+\mathbb E\mathcal D\ll1,\qquad
 \boxed{K^{-4}\mathbb E\sum_{b,j} B_{bj}^2\ll K^{4/5},
                      \qquad\mathbb E\mathcal B^2\ll K^{4/5}.}   \tag{6}
$$
The second assertion in the box follows from the first by
Cauchy since the normalized vector mass is bounded.

### 2.1. The first moments

Call a vector ordinary if no ratio of two different forms
is a ratio of two grid coordinates. The
[fixed-position count](CUBIC_LINES.md#3-fixing-one-or-more-cell-positions)
leaves $O(K^2)$ exceptional vectors. For ordinary vectors,
distinct scalar and cell slots give distinct polynomials
$\gamma j\tau(y-\tau x)$. A singleton polynomial in a fixed
product gives direction mean $O(K^{-2})$ by the
[quadratic trace estimate](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs).

In $G_{XU}^4$ for $X\ne U$ the four columns give a singleton
unless each column occurs at least twice. There are $O(K^2)$
such tuples and the normalization is $K^{-4}$. The exceptional
vectors also cost $O(K^{-2})$ per row pair in the normalized
vector average by boundedness. This proves the assertion for
$D$ and also its column analogue.

Expand $B$ as $K^{-4}$ times the sum over three rows and
three columns of
$$
 \prod_{a=1}^3 M(x_a,y_a) M(x_{a+1},y_a),\qquad x_4=x_1 .        \tag{7}
$$
With both triples distinct every cell in this cycle occurs
once. The ordinary vectors give $O(K^{-2})$ per summand in
the direction mean and the exceptional ones have mass
$O(K^{-2})$. This costs $O(1)$ in all.

Terms with a repeated row have total magnitude at most a
constant times $K^{-1}\operatorname{tr}G^2$: a repeated row
gives $G_{XX}G_{XU}^2$ after summing the columns. Here we
bound the sum over the row coincidence after the column
sums, including the all-equal case. For repeated columns
use the transpose. The intersection of these cases has
only $O(K^4)$ terms before normalization. Moreover
$$
         (K^{-1}\operatorname{tr}G^2)^2\ll 1+D                 \tag{8}
$$
by the diagonal bound and Cauchy on the off-diagonal entries.
The transpose has the same trace of the square. Thus the
repeated-coordinate part even has bounded second moment.

### 2.2. Completing the simple six-cycle

Let $Z$ be (7) summed with distinct triples and divided by
$K^4$. Form the auxiliary version with
$$
 M(x,y)=f(u(x+\lambda y))f(v(x+\lambda y)),\qquad
                 \lambda uv(u-v)\ne0.
$$
There is no admissibility restriction here. We claim
$$
        p^{-3}\sum_{\lambda,u,v}^{*} |Z|^2\ll K^{-6/5}.         \tag{9}
$$
For a pair of cycles write $\mathbf x,\mathbf y$ for the
two lists of six coordinates. Let $T(\mathbf x,\mathbf y)$
be the complete sum over the starred triples of the product
of their two summands in (7), with no normalization. If the
physical cell sets differ, one slot occurs once. Outside
$O(1)$ directions $\lambda$, distinct cells give distinct
nonzero labels $x+\lambda y$. At each such direction the
two complete scalar sums separately cost $O(\sqrt p)$ by
[Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18).
Deleting $u=v$ costs $O(p)$ per direction. Thus
$|T|\ll p^2$ for different cell sets. Equal cell sets have
only $O(K^6)$ choices, since the first cycle determines
both triples of the other up to permutations.

We need the stronger $O(p^{3/2})$ off a small exceptional
set. The details below explain why the
[earlier six-coordinate count](EVEN_RATIOS.md#5-counting-the-homogeneous-exceptional-set)
applies to this cycle graph as well.

Fix valid columns over any finite extension of size $q$,
use the lifted additive character with the same normalization,
and sum $|T|^2$ over **all** six row coordinates. The two
parameter triples from the square give six independent row
sums. In each row the two incident column labels are distinct
within that cycle. Consequently the affine arguments in the
row variable have a singleton unless the two unordered slope
sets $\{u,v\},\{u',v'\}$ coincide and the two unordered
shift pairs coincide. Subtracting the shifts then gives
$\lambda'=\pm\lambda$. There are $O(q^3)$ exceptional pairs
of triples, even allowing a failure at any of the six rows.
All other pairs have six square-root savings. This is the
[affine-translate argument over extensions](COMMON_HEIGHTS.md#21-six-private-rows)
using the geometric independence in
[Fouvry, Kowalski and Michel, Section 3.2](https://arxiv.org/pdf/1405.2293#page=17).
We obtain
$$
 \sum_{\mathbf x\in\mathbb F_q^6}|T(\mathbf x,\mathbf y)|^2
                      \ll q^6(q^3+q^6 q^{-3})\ll q^9.           \tag{10}
$$
Transposition uses $(\lambda,u,v)\mapsto(1/\lambda,\lambda u,\lambda v)$
and gives the same estimate with valid rows fixed. The global
moment with validity imposed costs $O(q^{15})$.

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one. As in the
[previous stratification](CONSTANT_DIRECTION.md#43-returning-to-the-interval),
the 24 Kloosterman phases with Tate twist 12, the fixed open
conditions and compact direct image give bounded complexity
and integral weights, uniformly also in the fixed sections.
The weight-four locus has dimension at most $15-4=11$
globally and $9-4=5$ in each section, of bounded degree.
Off it the sum is $O(p^{3/2})$. Choose a common threshold
large enough for all three bounds. A nonzero bounded-degree
equation vanishes on the global exceptional set. Independent
nonzero scalings of the two coordinate tuples preserve
validity and $T$ by reindexing. A nonzero bihomogeneous
part therefore also vanishes on the exceptional values
for large $p$.

These are precisely the hypotheses for
[the grid bound (15)](EVEN_RATIOS.md#52-mixed-factors-and-varying-hyperplanes).
There are $O(K^{54/5})$ exceptional grid pairs. In brief,
pure factors use the two uniform section bounds. Mixed
factors use the nonlinear homogeneous six-coordinate count
$O(K^{24/5})$ and the varying-hyperplane argument at
spacing $K^{1/5}$. Hence
$$
 p^{-3}\sum_{\lambda,u,v}^{*}|Z|^2
   \ll K^{-8}\left(K^6+K^{54/5}p^{-1}+K^{12}p^{-3/2}\right)
   \ll K^{-6/5}.
$$

### 2.3. Returning to the original sample

Use the [short-denominator transfer](COMMON_HEIGHTS.md#4-using-the-short-denominator)
on the nonnegative square $|Z|^2$. Here
$\lambda=-1/\tau$ and $(u,v)=-\gamma\tau^2(s,j)$.
After the vector weight $K^{-4}$, a fixed triple has mass
$O(K^2/p^3)$. Indeed its ratio fixes a projective vector
direction with boundedly many primitive lifts, its direction
fixes $\tau$, and the scale fixes at most three denominators
$e$ per sign. The admissibility indicator can be dropped
by positivity. Thus the cost of (9) is $O(K^{4/5})$.
Adding the repeated-coordinate terms by (8) proves (6).
The second moment here uses the denominator average. It
has not been asserted for each fixed denominator pair.

## 3. Enforcing the exact overlap

There are four choices of the rectangle roles $j,k$ using
the shared row. Fix one choice. The partner roles will be
called $l,l'$. Independently color each row uniformly with
five colors and each column uniformly with six others.
Assign distinct row colors to the five positions
$x,X,U,x',U'$ where $U,U'$ are the other two private rows.
Assign distinct column colors to $y,Y,V,y',Y',V'$ where
$Y,Y'$ are the private columns through $X$. Every target
tuple receives its assigned colors with probability exactly
$5^{-5}6^{-6}$. Every other tuple has probability zero.
Thus expectation over the colors times $5^5 6^6$ gives
exactly this portion of (2). The large constant is only
used for the bound. The numerical calculation counts the
tuples directly.

At a fixed coloring, use $H=K^{-1}M_j[:,Y]M_j[:,Y]^{\mathsf T}$
for the Gram matrix using just columns of the assigned
$Y$ color, keeping **all** rows. Here and below a position
in a matrix restriction denotes its whole color class.
For $x,y$ of the correct colors put
$$
   P_i(X)=\mathbf1_{X\ {\rm assigned}} M_j(x,y)M_j(X,y)H_{xX}.
                                                                    \tag{11}
$$
This is the sum of the first rectangle over its private
column divided by $K$. With $N=M_l$ let the other rectangle
sum be
$$
   V_i=K^{-1}N(x,y)\sum_{U,V}N(x,V)N(U,V)N(U,y),                 \tag{12}
$$
where $U,V$ have their assigned colors. Set both expressions
to zero at other anchors. Use the corresponding primed
versions at the second anchor.

Ignoring internal cleanliness for a moment, the summand
inside the weight in (2) is now exactly
$$
               V_i V'_{i'}\, S_{ii'},\qquad
             S_{ii'}=\sum_X P_i(X)P'_{i'}(X).                    \tag{13}
$$
The sum on $X$ retains its signs.

### 3.1. Restoring cleanliness costs little

At fixed $z,z',X,\omega$ there are $O(K^3)$ possible
ordered shapes per side. The
[collision count with one prescription](CROSSING_CELLS.md#31-cleanliness-errors-and-the-bounds-with-at-least-two-pins)
bounds the absolute discarded sum, with the $K^{-2}$
normalization per side and the $K^{-4}$ vector weight,
by $O(K^{-3})$. For each shape, a comparison between
different forms is one projective condition on $b$ with
boundedly many primitive lifts. Equal forms at distinct
cells cannot collide on an admissible grid. The other
side has absolute cost $O(K)$ even by counting. Summing
over $X$ gives $O(K^{-1})$ in (2) for the union of the
two error sets. This also handles weights depending on
the original clean anchors. No sign assumption enters
this step.

### 3.2. The two remaining rectangle sums

Write $\int_i=K^{-6}\sum_{b,z}$ for the one-anchor measure
at a fixed sample. For every coloring,
$$
                  \int_i |V_i|^2\ll\mathcal B.                 \tag{14}
$$
Indeed, remove the bounded factor $N(x,y)$ in (12).
Before the division by $K$ the remaining array, extended
to all $x,y$, is $N E_V N^{\mathsf T} E_U N$, with diagonal
coordinate projections $E_V,E_U$. Its squared Frobenius
norm is at most $\operatorname{tr}((NN^{\mathsf T})^3)$.
For example apply the Schatten product inequality with
three exponents 6 and the two projections of operator
norm at most 1. Alternatively, if $A=N E_V N^{\mathsf T}$
and $B_0=NN^{\mathsf T}$ then $0\le A\le B_0$. The squared
norm is $\operatorname{tr}(A^2 E_U B_0 E_U)$. In an
eigenbasis of $A$, ordinary Hölder bounds this by
$$
 (\operatorname{tr}A^3)^{2/3}
 \big(\operatorname{tr}((E_U B_0 E_U)^3)\big)^{1/3},
$$
using convexity of the cube on the nonnegative eigenvalues
for the diagonal entries. Both traces of cubes are bounded by
$\operatorname{tr} B_0^3$ by eigenvalue monotonicity and
compression. The average over the cells and the squared
normalization give $K^{-4}$ as required.

## 4. Cancellation across the common row

Let $C=\int_i P_i P_i^{\mathsf T}$, viewing each $P_i$
as a column vector in the private row coordinate. Use
$C'$ for the other role. Expanding the square gives
$$
   \int_i\int_{i'} |S_{ii'}|^2
       =\operatorname{tr}(CC')\le\|C\|_F\|C'\|_F .               \tag{15}
$$
These are uncentered second moment matrices. For each
fixed coloring,
$$
 \boxed{\|C\|_F^2\ll K^{-1}\mathcal D^{1/2}\mathcal B,\qquad
       \mathbb E_\omega\int_i\int_{i'} |S_{ii'}|^2
                                          \ll K^{-3/5}.}        \tag{16}
$$

To prove this, fix $b$ and let $G$ be its full Gram
matrix in the role $j$. For any row vector $a$, use
$|M_j(x,y)|\le4$ in
$K^{-2}\sum_{x,y}|\sum_X a_X P_i(X)|^2$. The remaining
squared expression is nonnegative, so extend the two
anchor color classes to all rows and columns. Summing over
$y$ produces $G_{XX'}$ and summing over $x$ produces
$(H^2)_{XX'}$. Thus in positive semidefinite order the
matrix for this vector is bounded by 16 times the
compression to the assigned $X$ class of
$$
                Q_{XX'}=K^{-1}G_{XX'}(H^2)_{XX'}.              \tag{17}
$$
This is the step that uses the shared row. Each matrix
entry retains the correlation of that row with a second
copy across all anchor columns. Compression and the
positive semidefinite inequality also bound the Frobenius
norm by eigenvalue monotonicity.

Put $h_X=(H^2)_{XX}$. Then
$|(H^2)_{XX'}|^2\le h_X h_{X'}$. Separate the diagonal
and apply Cauchy to the other entries to get
$$
 K^2\|Q\|_F^2\ll \sum_X h_X^2+
       D^{1/2}\left(\sum_{X,X'} h_X^2 h_{X'}^2\right)^{1/2}
                =(1+\sqrt D)\sum_X h_X^2
$$
up to a fixed factor. For a positive semidefinite matrix
$h_X^2\le H_{XX}(H^3)_{XX}$ by Cauchy in an eigenbasis.
The diagonal is bounded and $0\le H\le G$. Hence
$\sum_X h_X^2\ll\operatorname{tr} G^3=K B$.
Taking the norm before summing vectors, then applying
Hölder with exponents $4,2,4$ to $(1+D)^{1/4},B^{1/2},1$
in the vector measure gives the first inequality of (16).
The second follows from (15) and (6), since
$K^{-1}(\mathbb E\mathcal D)^{1/2}
(\mathbb E\mathcal B^2)^{1/2}\ll K^{-3/5}$.

The same $O(K^{-3/5})$ estimate applies to the row inner
product as originally posed, before coloring. In (11) use
all columns except the anchor column and all rows except
the anchor row. First include the anchor column, taking
$H=G-\operatorname{diag}G$ in (17). Then $h_X\le d_X$ and
$\sum d_X^2\ll K B$ by the same diagonal inequality for $G$.
Removing the anchor column changes each row vector by an
error of norm $O(K^{-1/2})$, since each entry changes by
$O(K^{-1})$. For vectors $p,e$ one has
$(p+e)(p+e)^{\mathsf T}\preceq2pp^{\mathsf T}+2ee^{\mathsf T}$
by testing against arbitrary vectors. Thus the error adds
at most $O(K^{-1})$ in Frobenius norm up to a constant
factor. This proves the uncolored estimate.

### 4.1. A second bound that records concentration on rows

Average over the random colors, denoted by $\mathbb E_c$.
There is another bound
$$
                   \mathbb E_c\|C\|_F^2\ll K^{-1}\mathcal U_3. \tag{18}
$$
Indeed, (17) and $2h_X h_{X'}\le h_X^2+h_{X'}^2$ give
$K^2\|Q\|_F^2\le\sum_X d_X h_X^2$. We need
$\mathbb E_c h_X^2\ll 1+d_X^2$. Each entry of $H-G/6$
is a mean of $K$ independent centered bounded variables
over column colors, hence has fourth moment $O(K^{-2})$
by expanding and discarding singleton indices. Dependence
between different entries is harmless. By Cauchy,
$$
 \mathbb E_c \left(\sum_U (H-G/6)_{XU}^2\right)^2
 \le K\sum_U \mathbb E_c (H-G/6)_{XU}^4\ll1.
$$
This proves the claim on $h_X$. Since $d_X+d_X^3\ll1+d_X^3$,
averaging over vectors by the squared triangle inequality
with bounded total mass proves (18).

## 5. The remaining large samples

Cauchy in the pair of anchors in (13) uses (14) on the
two separate factors and (15) on the row sum. Apply (16),
or use (18) and Cauchy in the colors. Both bounds are at
the fixed arithmetic sample. With (3) and the mask error,
they yield
$$
 \boxed{|\mathcal T(E)|\ll K^{-1}+
    K^{-1/2}\mathbb E_\omega\mathbf1_E\,\mathcal B
       \min\big(\mathcal D^{1/4}\mathcal B^{1/2},
                       \mathcal U_3^{1/2}\big).}               \tag{19}
$$
Even the unrestricted first bound on the right is
$O(K^{-1/2}(\mathbb E\mathcal D)^{1/4}
(\mathbb E\mathcal B^2)^{3/4})=O(K^{1/10})$.
By comparison, summing the earlier separate bounds for a
prescribed row on each side gave $O(K^{17/24})$.

Here are the three improvements giving (5).

* On $\mathcal B\le T$, replace $\mathbb E\mathcal B^2$
  in that Hölder calculation by $T\mathbb E\mathcal B$.
  The cost apart from the mask is $O(K^{-1/2}T^{3/4})$.
  This saves a power for every $T\le K^{2/3-\epsilon}$.
  Take $T=K^{3/5}$.
* On $\mathcal D\le K^{1/5}$ use
  $\mathbb E\mathcal B^{3/2}\le
  (\mathbb E\mathcal B)^{1/2}(\mathbb E\mathcal B^2)^{1/2}
  \ll K^{2/5}$. This gives $K^{-1/2+1/20+2/5}=K^{-1/20}$.
* On $\mathcal U_3\le K^{9/10}$ the second bound in (19)
  gives $K^{-1/2+9/20}\mathbb E\mathcal B\ll K^{-1/20}$.

Use these bounds on disjoint portions of the complement
of (4). Markov on $\mathcal B$ gives its probability
estimate. No size assumption on $W$ beyond $|W|\le1$ was
used. In particular these bounds preserve the short
denominators and fixed gap two throughout.

## 6. A third moment with one row fixed

The third statistic in (4) suggests a more focused question.
Fix $x$ and take $G$ from the complete parameters of
Section 2.2. Define
$$
 R_x=K^{-2}\sum_{a\ne x}\sum_{y\ne y'}
       M(x,y)M(a,y)M(x,y')M(a,y').
$$
Thus $d_x-R_x$ is bounded pointwise. It consists of the
diagonal $G_{xx}^2$ and the terms with $y=y'$.
There is a useful **signed** complete moment
$$
 \boxed{\left|p^{-3}\sum_{\lambda,u,v}^{*} R_x^3\right|
                                  \ll K^{-2}.}                 \tag{20}
$$

To see this, expand into three rows $a_1,a_2,a_3$ other
than $x$, with six column positions. For each fixed row
list use the transposed version of (10) in the six column
variables. Each column position is incident to two distinct
row labels $x,a_i$. The six affine-translate savings thus
apply even when the $a_i$ repeat. The extension-field second
moment is $O(q^9)$ and the same stratification gives
$O(K^5)$ exceptional column tuples per row list. For a
physical singleton use the $O(p^2)$ complete bound on
the exceptional set as before. Without a singleton, no
private row can occur just once, since its two column labels
are distinct. All three rows must therefore agree, and at
most three different columns occur. This costs $O(K^4)$
tuples at fixed $x$. Altogether the bound is
$O(K^{-6}(K^4+K^8p^{-1}+K^9p^{-3/2}))$, proving (20).

It would suffice to prove, for some $\delta>0$,
$$
     \boxed{\mathbb E_\omega \mathcal U_3
                                   \ll K^{1/5-\delta}.}        \tag{21}
$$
Indeed Cauchy in (19) and (6) would give
$O(K^{-1}+K^{-\delta/2})$ for the whole one-row term.
An even weaker sufficient estimate is (21) with the
indicator of $E_*$ inserted, by (5).

The distinction between (20) and (21) is essential. The
transfer in Section 2.3 dominates nonnegative functions.
$R_x^3$ can be negative, so (20) cannot be multiplied by
the transfer cost $K^2$ to conclude (21). On the complete
side a sufficient bound would be
$$
  K^{-1}\sum_x p^{-3}\sum_{\lambda,u,v}^{*}
                (R_x)_+^3\ll K^{-9/5-\delta},
  \qquad 0<\delta<1/5 ,
$$
since $d_x^3\ll 1+(R_x)_+^3$. This is stronger than needed.
One can even restrict the positive part here to
$R_x>K^{1/5-\delta}$, using the bounded sampled second
moment of $d_x$ on the complement. That second moment
follows from $\sum d_x^2\ll K B$ and (6).
The arithmetic issue is the upper tail of the row energy
on the short-denominator sample.

## 7. Numerical checks

### 7.1. The original signed test

The [one-row computation](checks/private_row.py) uses the
earlier inner box of primitive $(m,n)$ with
$1\le m,n\le\lfloor K^2/8\rfloor$, $(s,t,r)=(2m,5n,m+7n)$,
$g_0=1$, and the original sign, direction and denominator
law. All active vectors are used. The column triples
require $K\ge6$. For $K=7$ I used $p=2437$, the first
prime at least $K^4$ congruent to 1 modulo 6.

The [archive](checks/private_row.csv) retains the shared
row coordinate. For each anchor the large test is
$|A_i|>K^{1/18}$ on its full clean anchored sum. There
is no product cutoff. The following entries are $10^9$
times the columns with the archive factor of 256. The
absolute column first sums with signs at each fixed
sample, shared row and number of large anchors, then sums
absolute values over those groups. It is not a sum of
absolute shape weights.

| $K$ | $p$ | Vectors | Neither large | One large | Both large | Signed total | Absolute after grouping |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 1297 | 11 | −0.342259 | −2.592252 | 6.358397 | 3.423886 | 1694.503207 |
| 7 | 2437 | 22 | −0.634178 | −2.256875 | 4.320702 | 1.429649 | 2424.466890 |

Here are the signed totals for each possible shared row $X$,
in the same units. Dashes are outside the respective grids.

| $K$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 3.19608 | −1.28619 | −0.80826 | −0.67149 | −0.53132 | 3.52507 | — | — |
| 7 | — | 2.68821 | −0.49977 | 1.76874 | −0.47848 | −1.67628 | 1.12053 | −1.49329 |

At both sizes the positive two-large part exceeds the total.
The modest signed totals relative to the absolute column
also reflect cancellation across samples. These data do
not establish decay.

The algorithm sums both assignments of rectangle roles
after checking the 15 inputs in each order. It then combines
the two bijections between the private rows and columns
because the row and column tests use only their sets.
For a fixed unordered nonparallel cell pair on separate
lines, put $n=K-2$. There are $n(n-1)(n-2)$ choices of
the common private row and the two other private rows.
The column choices number $\binom n2\binom{n-2}2$. This
gives 144 pairs of patterns for each of 435 cell pairs
at $K=6$, and 1800 for each of 861 at $K=7$. The reverse
order has the same test by inversion symmetry. The code
uses the exact disjointness conditions directly and does
not sample random colors.

### 7.2. Matrix diagnostics

The [matrix computation](checks/private_row_gram.py)
uses the same family for $5\le K\le10$. For comparability
of the matrix statistics the [table](checks/private_row_gram.csv)
takes a mean over active vectors and both roles instead of
the weight $K^{-4}$ in (3), and omits the added 1. An overbar
below denotes that mean at the given sample. All columns
then use the original sample probabilities with excluded
grids contributing zero. For the last column set
$Q=K^{-1}G\circ (G-\operatorname{diag}G)^2$ where $\circ$
multiplies entries and the square is a matrix product.
This is the uncolored matrix in the proof of (16), with
the bounded anchor factor removed.

| $K$ | $\mathbb E\overline B$ | $\mathbb E\overline{B^2}$ | $\mathbb E(\overline B)^2$ | $\mathbb E\overline D$ | $\mathbb E\overline{U_3}$ | $\mathbb E\|\overline Q\|_F^2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 7.135 | 123.238 | 64.826 | 4.088 | 157.585 | 0.50049 |
| 6 | 6.780 | 92.481 | 53.463 | 4.015 | 112.670 | 0.34684 |
| 7 | 6.614 | 76.566 | 47.747 | 3.989 | 90.830 | 0.25711 |
| 8 | 6.429 | 64.995 | 43.735 | 3.917 | 73.042 | 0.20419 |
| 9 | 6.281 | 57.191 | 41.057 | 3.851 | 60.624 | 0.17157 |
| 10 | 6.163 | 51.771 | 39.143 | 3.794 | 51.961 | 0.14831 |

The large change between the two second-moment columns
is one reason to retain the sample average when studying
(21). The last column measures the square before the two
other rectangles are inserted.

The last two CSV columns use the original normalization
(3). The largest $\mathcal B$ over all samples was 1.620,
1.422, 1.299, 1.259, 1.241 and 1.207 respectively. The
corresponding thresholds $K^{3/5}$ were 2.627, 2.930,
3.214, 3.482, 3.737 and 3.981.
Thus none of these runs reaches $E_*$. This comparison
depends on the small inner box through the factor
$2\,\#\{b\}/K^4$ multiplying $\overline B$ in (3).
The data cannot test cancellation on $E_*$.

### 7.3. Reproduction and formal scope

Run from the Lean directory. The first script defaults to
$K=6$. Passing 7 reproduces both signed runs and takes
considerably longer. Both scripts print CSV on standard output.

```text
python -B checks/private_row.py 7
python -B checks/private_row_gram.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_private_row.py) compare the pattern
lists with explicit set intersections, check the signed
contraction against independent enumeration of ordered
clean shapes, and verify the six-cycle and Gram identities
directly. They regenerate the full $K=6$ signed calculation
and the $K=5$ matrix statistics.

[MixedPrivateRow.lean](BitstringSieve/MixedPrivateRow.lean)
checks finite steps for the color intersection, the
factorization, the Gram exchange, Cauchy bounds, truncation
and exponents. The arithmetic geometry, analytic moment
estimates and asymptotic reductions in this note are
outside Lean.

## 8. Next question

For a fixed row $x$, $d_x$ measures how strongly that row
correlates with all rows of $M$ after normalization. A
large value can come from several near copies of the row
or from many individually smaller correlations. I would
separate these two sources on $E_*$ and try to estimate
the contribution of the large positive values of $R_x$
directly on the sampled denominators. That would address
the exact sign problem left by (20).

The [row-energy continuation](ROW_ENERGY_TAIL.md) bounds two
nonnegative moments on these denominators. It narrows the
remaining range of energies and shows that correlations
concentrated on a small set of other rows give a power
saving in the majorant. The unrestricted estimate for (2)
improves to $O(K^{13/160})$.
