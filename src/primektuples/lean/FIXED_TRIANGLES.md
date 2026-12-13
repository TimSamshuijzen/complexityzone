# Triangular correlations at the fixed gap two

This note studies [equation (13) of the gap character argument](GAP_CHARACTER_MOMENT.md#what-is-missing-at-gap-two)
with **no average over the gap**. I obtain a power saving over
direct completion and an asymptotic formula for one part of the
square. The full fixed-gap estimate remains open.

The main term comes from taking the same matrix and the same
rectangle twice. There are also pairs of *different* matrices
sharing a scalar form, so repeated field inputs need more care
than just extracting this diagonal. There are three results.

* A fourth moment over parallel coefficient pairs gives a
  fixed-gap upper bound of order $K^3$ at fixed matrix range,
  compared with $K^4$ from completing the missing scalar.
* All terms with a repeated Kloosterman input coming from
  **linearly independent** scalar forms contribute $o(1)$ in
  the original normalization. This is a signed sum.
* Among the other terms, those with at least four independent
  coordinate constraints give just the explicit diagonal up
  to $o(1)$. Their main term is $O(A)$, well within the desired
  bound in $A$.

The proof below is for review. The fourth moment and the short
row estimate use the stratification theorem of Fouvry, Kowalski,
Michel and Sawin. Section 8 distinguishes the finite checks from
the analytic argument.

## 1. The square and its surviving terms

Take $p\asymp K^4$ prime, $J=K^2$, $I=[K,2K)\cap\mathbb Z$
and use the [ordered denominator pairs](GAP_CHARACTER_MOMENT.md#1-statement)
$$
 \mathcal P=\{(d,e):J<d,e\le2J,\ (d,e)=(de,1080p)=1\}.
$$
Write $P=|\mathcal P|\asymp K^4$ and $\mathbb E_{de}$ for the
uniform mean on them. Fix $g\ge1$ and put
$$
 \lambda=-d/e,\quad u=-e/(1080(de)^2),\quad v=2gu,\quad
 L(x,y)=x+\lambda y,\qquad
 f(z)=p^{-1/2}\sum_{a\ne0} e_p(a+z/a).
$$
All kernel arguments are in the field. Each direction occurs
$O(1)$ times and the $K^2$ grid values of $L$ are distinct
and nonzero for large $K$, by the
[grid argument](SCALAR_RATIOS.md#31-count-the-proportional-rectangles).
The same proof works for bounded rational rescalings of the
grid. In particular for fixed positive rational $q$,
$$
 L(x',y')=q L(x,y)\quad\Longrightarrow\quad
                     (x',y')=q(x,y) \text{ over the rationals}.       \tag{1}
$$
After clearing denominators the congruence is an integer
equality of size $O_q(K^3)<p$. Coprimality of $d,e$ then
forces both coordinate differences to vanish.

Use unordered rectangles $R$ with two distinct rows $x,X$ and
two distinct columns $y,Y$ in $I$. Set $w=4/K^4$,
$W=w\binom K2^2=(1-1/K)^2$,
$$
 H_{\lambda,R}(s)=\prod_{z\in R} f(sL(z)),\qquad
 D_\lambda(s,t)= w\sum_R H_{\lambda,R}(s)H_{\lambda,R}(t).
$$
Set $D=0$ if $st(s-t)=0$. For fixed $A\ge2$ take any sublist
$\mathcal L$ of the distinct matrices
$$
 T=\begin{pmatrix}a&0\\ b&c\end{pmatrix},\qquad
 a,c\text{ prime},\quad A\le a<2A\le c<4A,\quad 0\le b<c.
$$
Write $M=|\mathcal L|$. Let $\mathcal B$ be any set of primitive
integer pairs $m>0$, $m,|n|\le C J/A$ with $C$ fixed.
Write $T_i$ for the two linear forms of $T$, and use
$$
 D_T=D_\lambda(v T_1(m,n),v T_2(m,n)),\qquad
 \mathcal R_2=\mathbb E_{de}\sum_{(m,n)\in\mathcal B}
                           \left|\sum_{T\in\mathcal L}D_T\right|^2 .
$$
Let $B_T$ be the count of pairs where $T$ has distinct nonzero
outputs. Equivalently, discard the excluded pairs separately
for each matrix before expanding. These lines cost $O(1)$
primitive pairs per matrix.

**Theorem 1.** With constants independent of the sublists,
$$
 \mathcal R_2\ll M^2 K\sqrt{|\mathcal B|}
                         \ll M^2 K^3/A.                        \tag{2}
$$
The first bound also holds for arbitrary invertible matrices
over the field. The desired bound for the displayed triangular
lists is $O(A^{4-\eta})$ in limsup as $K\to\infty$.

**Theorem 2.** Expand the square with ordered matrix and
rectangle pairs $(T,S,R,R')$. Each product has sixteen inputs
$v T_i(m,n)L(z)$ or $v S_j(m,n)L(z')$. Partition the terms
as follows.

1. Give priority to any input equality involving independent
   forms in $(m,n)$, including equalities internal to $R$ or
   $R'$. Let the signed contribution of this union be $E$.
2. All remaining equalities are between proportional forms
   across the two rectangles. By (1) such an equality identifies
   two row coordinates up to a fixed ratio and two column
   coordinates up to the same ratio. Draw both links on the
   eight coordinate slots, keeping rows and columns separate.
   Define the rank as eight minus the number of connected
   components, counting isolated slots. Denote the signed
   contributions at ranks $r$ by $V_r$. There is no rank one.

For fixed $A,g,C$, uniformly in both sublists,
$$
 \begin{aligned}
 E&=O_{A,g,C}(K^{-1/4}),\\
 \sum_{r\ge4} V_r&=wW\sum_T B_T+O_{A,g,C}(K^{-1/6}),\\
 \mathcal R_2&=\boxed{\displaystyle
        wW\sum_T B_T + V_0+V_2+V_3+O_{A,g,C}(K^{-1/6})}.        \tag{3}
 \end{aligned}
$$
In particular $wW\sum_T B_T\ll M/A^2\ll A$. The first term
is the asymptotic contribution of the **entire** identical
matrix and rectangle diagonal, including its possible internal
equalities. The signed contributions $V_0,V_2,V_3$ still require
control. Section 7 gives upper bounds on the two partial matches.

## 2. A fourth moment for parallel pairs

Here $s,t$ run over distinct units, $\lambda$ over all units.
We improve the [sixth moment on this three-dimensional set](PRODUCT_MATRICES.md#1-the-energy-and-the-relation-between-the-two-samples)
to the following estimate at exponent four,
$$
       \boxed{\displaystyle\sum_{\lambda,s,t}^{*}|D_\lambda(s,t)|^4
                                                   \ll K^6.}    \tag{4}
$$
The exponent on the right is the same. Using the lower moment
improves restriction to sparse sets. The extra step is an
exchange of a fourth and a second moment **before** stratifying.

Over any extension $F/\mathbb F_p$ of size $Q$ use the lifted
additive character and $\sqrt Q$ normalization. For an edge
$e=(\lambda,s,t)$ let $b_e(R)=H_{\lambda,R}(s)H_{\lambda,R}(t)$
on ordered field rectangles, and zero when rows or columns
repeat. Means in $R$ use denominator $Q^4$. For four edges put
$$
 B(e_1,e_2,e_3,e_4)=\mathbb E_R\prod_{i=1}^4 b_{e_i}(R).
$$
Expanding the square in two copies of $R$ gives exactly
$$
 \sum_{e_1,\ldots,e_4}|B(e_1,e_2,e_3,e_4)|^2
       =\mathbb E_{R,R'}\left|\sum_e b_e(R)b_e(R')\right|^4
       \ll Q^8.                                                \tag{5}
$$
Here is the bound on the right. For fixed valid field rectangles,
complete the two scalars independently, then remove $s=t$ at
cost $O(Q)$ per direction. For all but $O(1)$ directions the
four corner values in each rectangle are distinct and nonzero.
A cross coincidence outside another $O(1)$ directions requires
identical grid positions, by comparing linear polynomials in
$\lambda$. Unless $R,R'$ agree up to ordering, at least one
argument occurs once, so the scalar correlation is $O(\sqrt Q)$
by [independence of Kloosterman translates](https://arxiv.org/pdf/1405.2293#page=17).
This holds over finite extensions by the trace formula with
bounded conductor. The sum over edges is thus $O(Q^2)$ including
the exceptional directions. For matching rectangles use
$O(Q^3)$ and their proportion $O(Q^{-4})$. This proves (5).

The vertices of $e$ are $(s,\lambda s)$ and $(t,\lambda t)$.
There are $O(Q^6)$ quadruples with no singleton vertex by the
[two-edge cover](PRODUCT_MATRICES.md#41-four-edges).
Otherwise $B\ll Q^{-1}$ by the
[two independent row sums](PRODUCT_MATRICES.md#42-cancellation-for-a-singleton).
Removing repeated coordinates changes the complete mean by
$O(Q^{-1})$. Therefore (5) gives
$$
 \sum_{e_1,\ldots,e_4}|B|^4
             \ll Q^6+Q^{-2}\sum_{e_1,\ldots,e_4}|B|^2\ll Q^6.
$$
For four independent rectangles define
$C(R_1,\ldots,R_4)=\sum_e\prod_{j=1}^4 b_e(R_j)$.
The last estimate is exactly $\sum_{F^{16}} |C|^4\ll Q^{22}$.

Use [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4,
version 4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter 2 and exponent 22. As in the
[trace construction for product matrices](PRODUCT_MATRICES.md#43-the-fourth-moment-and-stratification),
$C$ is a compact direct image of the sum of 32 Kloosterman
phases with Tate twist 16, subject to the given open conditions.
The complexity is bounded and the weights are integral.
The stratum $X(3+j)$ has codimension at least $2j$ and bounded
degree. The generic bound $O(p^{3/2})$ and the exceptional bounds
$O(p^{(3+j)/2})$ on the successive differences, $1\le j\le3$,
all cost $O(K^6)$ in mean on $I^{16}$ by the
[short grid bound](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).
At $j=3$ use the trivial bound. Averaging $C$ on that box
gives (4) since the ordered normalization is $K^{-4}$.

For any $T$, a sampled edge determines $\lambda$, then $d,e$
up to bounded multiplicity, then $m,n$ by invertibility and
the lengths of their ranges. Thus
$$
 \mathbb E_{de}\sum_{\mathcal B}|D_T|^4\ll K^6/P\ll K^2.
$$
Cauchy in $\mathcal B$ and the denominators gives (2) for
one matrix. Apply the triangle inequality in the square norm.
In particular, with the positive measure
$\nu=P^{-1}J^{-2}\sum_{de,\mathcal B}$ of bounded mass,
$$
                 \|D_T\|_{L^4(\nu)}\ll K^{-1/2}.              \tag{6}
$$

## 3. Multiplicities of corner ratios

Let $M_\lambda(r)$ count ordered pairs $z,w\in I^2$ with
$L(z)=rL(w)$. The grid is injective, so for each $r$ this
defines a partial matching. The following two counts use
arithmetic directions only,
$$
 \mathbb E_{de}\sum_{r\ne0} M_\lambda(r)^2\ll K^4,\qquad
 \mathbb E_{de}\sum_{r\ne0} N_\lambda(r)^2\ll K^5.             \tag{7}
$$
Here $N_\lambda(r)$ counts ordered distinct rectangles in
which the ratio of two specified different positions is $r$.

For the first count compare the two ratios as rational functions
of $\lambda$. A nonidentity after cross multiplication has
at most two roots, costing $O(K^8/P)$. For an identity either
the ratio is constant or the ordered pairs of coefficient vectors
are proportional as four-tuples. Indeed a nonconstant ratio is
already in lowest terms over $\mathbb F_p[\lambda]$. All tests
of proportionality lift to the integers by the $O(K^2)$
determinant bound. The number of pairs of proportional $l$-tuples
in $I^l$ is $O_l(K^l)$ for $l>2$. A positive reduced multiplier
of height $m$ has at most $(2K/m)^l$ possible sources and
there are at most $2m$ multipliers of that height. This handles
the four-tuples. For constant ratios there are at most
$(2K/m)^2$ possible grid pairs per multiplier, and we square
this count before summing. The total is again $O(K^4)$.

For opposite corners $N_\lambda\le M_\lambda$. For positions
in the same row, compare the ratios from triples $(x,y,Y)$
with $y\ne Y$. The ratios are nonconstant, so the cost for
the triples is $O(K^6/P+K^3)$. The free row contributes
at most $K^2$ in the square. Interchanging rows and columns
gives the other case.

An equality between independent forms $l,l'$ forces
$l(m,n)/l'(m,n)$ to be a specified ratio. The map on field
directions is invertible. Every field direction has $O_C(1)$
primitive lifts in the box by the
[angle argument](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
Consequently for any such quotient $r=r(m,n)$, restricted to
nonzero numerator and denominator,
$$
 \int M_\lambda(r)^2\,d\nu\ll 1,\qquad
 \int N_\lambda(r)^2\,d\nu\ll K,\qquad
 \int N_\lambda(r)\,d\nu\ll1.                                  \tag{8}
$$
The last inequality just counts all $O(K^4)$ rectangles
before dividing by $J^2$.

## 4. Input equalities between independent forms

Fix $T,S$ and restrict to pairs where both are active.
We work with ordered rectangles of weight $K^{-4}$ in each copy.
For $T$ put
$$
 B_{xy}= f(vT_1 L(x,y))f(vT_2 L(x,y)),\qquad
 Q_T=K^{-4}\|BB^{\mathsf T}\|_F^2,\qquad
 Z_T=|D_T|+K^{-1}.
$$
Here the forms are evaluated at $(m,n)$. Since repeated rows
or columns have proportion $O(1/K)$ and entries are bounded,
$0\le Q_T\ll Z_T$. By (6), $\|Z_T\|_{L^4(\nu)}\ll K^{-1/2}$.

For a prescribed first cell $(x,y)$ let
$$
 C_T(x,y)=K^{-2}B_{xy}\sum_{X\ne x,Y\ne y}
                                    B_{Xy}B_{xY}B_{XY}.
$$
Inserting the omitted entries costs $O(K^{-1})$. The sum is a
bilinear form in one column and one row, both of norm $O(\sqrt K)$,
and $\|B\|_{\rm op}\le K Q_T^{1/4}$. It follows that
$$
                     |C_T(x,y)|\ll Z_T^{1/4}.                  \tag{9}
$$

**Internal equalities.** First take the union of the independent
equalities within $R$. For each scalar pair, the number of such
rectangles is bounded by the sum of a bounded number of counts
$N_\lambda(r)$ as in (8). Leave $R'$ free, so its signed sum
is exactly $D_S$. Since $J^2=K^4$ the cost is bounded by
$$
 \ll \int N_\lambda(r)|D_S|\,d\nu
 \le \|N_\lambda(r)\|_{4/3}\|D_S\|_4\ll K^{-1/4}
$$
per choice of positions. Indeed interpolation gives
$\|N\|_{4/3}\le\|N\|_1^{1/2}\|N\|_2^{1/2}$.
The same applies with the two rectangles exchanged.
An internal equality together with another equality involving
$R'$ costs $O(K^{-1})$ in absolute contribution. Fix $R$,
which determines the primitive pair up to bounded multiplicity.
In the second rectangle the equality fixes at least one of
the four coordinates given the other three. For an internal
equality there, choose a coordinate present on only one side,
as the positions are different. This leaves $O(K^3)$ choices.

**Cross equalities.** For one prescribed equality between a cell
of $R$ and one of $R'$, first allow any additional equalities.
The other coordinates are free. Apply (9) in each rectangle.
The cost is at most
$$
 \ll \int M_\lambda(r)(Z_T Z_S)^{1/4}\,d\nu
     \ll K^{-1/4}                                               \tag{10}
$$
by (8) and Cauchy. The normalization here is again $J^2/K^4=1$.

Two different cross equalities, at least one independent,
cost $O(K^{-1})$ in absolute contribution. Fix the two cells
of the independent equality, hence the primitive direction.
If the second equality uses another cell it determines at
least one new coordinate. There are then $O(K^7)$ choices
of the two rectangles including the bounded choice of primitive
lift. For exactly the same two cells, two different quotients
of forms must agree. They cannot be identical rational functions,
since the first is nonconstant and the two forms within each
matrix are independent. There are at most two possible field
directions. For each of these the matching property gives
$O(K^2)$ choices of cells and $O(K^4)$ choices of the remaining
coordinates. Duplicate events are counted only once.

These estimates justify replacing the sum of single cross events
by their union and removing any intersecting internal events.
They also show that intersecting the independent union with a
proportional cross event costs $O(K^{-1})$ in absolute contribution.
There are boundedly many position choices per matrix pair. Thus
$E=O_{A,g,C}(K^{-1/4})$, as asserted in (3).

## 5. A short row estimate at a prescribed gap

We need cancellation when only one free coordinate remains to
be averaged in a product of Kloosterman factors. Use
$f_1=f$ and $f_2=f^2-1$. Consider a nonempty bounded list of
affine maps of $z$ of the form
$$
          \alpha_i\,v l_i(m,n)(z+\lambda y_i),                 \tag{11}
$$
where $\alpha_i,y_i$ are nonzero field elements and $l_i$ are
nonzero linear forms. For the uses below, coefficients and
forms can depend on fixed coordinates, independently of
$(d,e,m,n)$. Assume that the maps are distinct as formal
expressions. Omit primitive pairs where any slope is zero
or the maps cease to be distinct. There are only boundedly many
such pairs, since any new coincidence forces a linear equation
in $m,n$ and $y_i=y_j$. If two slopes agree identically,
distinct intercept parameters preclude a coincidence.

For an interval $I_0$ of at most $O(K)$ integers, normalize by
$K$ even for a shorter interval. For $\epsilon_i\in\{1,2\}$,
$$
 \int\left|\frac1K\sum_{z\in I_0}
       \prod_i f_{\epsilon_i}\big(\alpha_i v l_i(m,n)
                                      (z+\lambda y_i)\big)\right|
                      d\nu\ll K^{-1/6}.                         \tag{12}
$$
The same statement holds on interchanging the row and column
coordinates. In that case rewrite the argument with multiplier
$v\lambda$ and direction $1/\lambda$.

**Proof.** Write $d_0=1+\dim\operatorname{span}\{l_i\}\in\{2,3\}$
over the field. Use the independent parameters $\lambda$ and
$v l(m,n)$ for the forms of a basis. For a parameter $z_0$
in the open set where the maps are distinct with nonzero slopes,
let $B_{z_0}(x)$ denote the product in (12).
The ordered list of affine maps recovers $z_0$ since a nonzero
$y_i$ and the ratio of intercept to slope recover $\lambda$.
Work over all extensions as in Section 2.

There are $O(Q^{2d_0})$ quadruples of parameter values with
no singleton affine map. To verify this, specify the equality
pattern of maps in the four lists, ignoring the types
$\epsilon_i$. Regard each distinct affine map as a variable.
Each list is restricted to a set of at most $Q^{d_0}$
possible tuples. Each variable occurs in at least two lists
because there are no repeats inside a list. The number of
simultaneous assignments is at most the product of the square
roots of the four list sizes. Indeed sum the product of the
four list indicators in one variable at a time. At each step
bound the sum of the incident factors by the product of their
counting-measure $\ell^2$ norms in that variable, using Cauchy
on two and the supremum bound on the others. Iterate on the
remaining variables. There are only boundedly many patterns.

For the other quadruples the complete mean over $x$ of their
product is $O(Q^{-1/2})$. On the common lisse open $f_2$
uses the nonconstant symmetric square of the rank-two sheaf.
An isolated map, of either type, kills the invariants by
[the independent geometric factors](https://arxiv.org/pdf/1405.2293#page=17).
The boundedly many omitted arguments do not affect the bound.

Use $n_0=4d_0$ independent row variables. The fourth moment
of $\sum_{z_0}\prod_{j\le n_0} B_{z_0}(x_j)$ on the full
$n_0$-dimensional box is at most
$$
       \ll Q^{n_0}(Q^{2d_0}+Q^{4d_0-n_0/2})
                  \ll Q^{n_0+2d_0}.
$$
Apply the same stratification as in Section 2, now with
exponent $n_0+2d_0$ and moment parameter 2. For $f_2$ expand
the square and constant using the same bounded-complexity
operations. The codimension at weight $d_0+j$ is at least
$2j$. On the interval box of side $O(K)$ this gives
$$
        \sum_{z_0}\left|\frac1K\sum_{x\in I_0}
                         B_{z_0}(x)\right|^{4d_0}
                    \ll K^{2d_0}.                              \tag{13}
$$
This uses the normalization $K^{-4d_0}$ and the grid count
$O(K^{4d_0-2j})$ even if the actual interval is shorter.

There are $O(1)$ arithmetic lifts per parameter when $d_0=3$.
For $d_0=2$ there are $O(J)$ since just one linear form is
fixed after choosing the denominators. Divide (13) with
these multiplicities by $PJ^2\asymp K^8$. Both cases give
$O(K^{-2})$ for the moment in the sample. Taking the root
gives (12), with $O(K^{-1/4})$ in dimension two. This proof
also permits a progression of fixed positive step in place
of the interval, by rescaling the row variable when the
progression consists of multiples of the step.

## 6. Four constraints and the main term

For proportional events, a match can be imposed between first
forms, or between second forms if $b/c=b'/c'$. There is no
proportionality between first and second forms. We work with
fixed integer matrices and sufficiently large $p$ so that these
tests are rational. Each consistent connected component of the
coordinate graph has one free positive integer parameter. All
its entries are fixed positive rational multiples of one
coordinate by (1). Inconsistent cycles give no solutions.
Clear denominators so that all entries are positive integer
multiples of a common integer variable, with the multipliers
having gcd one. The condition that each is in $I$ gives an
interval of length $O_A(K)$ in that variable.

At rank $r$ the total cost by counting alone is $O_{A,g,C}(K^{4-r})$,
from $O(K^{8-r})$ assignments, the weight $K^{-8}$ and at most
$O(K^4)$ primitive pairs. Thus ranks at least five cost
$O_{A,g,C}(K^{-1})$. At rank four we can use the full independent
component intervals. Exclude patterns forcing repeated rows or
columns. An additional constraint either holds identically, is
impossible or costs one free coordinate. This applies also to
unwanted proportional equalities, so use the closure of a pattern
under the equalities it forces and count that pattern just once.
The error from the other exclusions is $O_{A,g,C}(K^{-1})$.
Independent equalities may be restored here by the intersection
bound in Section 4.

If some coordinate is isolated, average over it with the other
three variables fixed. Its two positions in one rectangle give
four distinct affine maps for the two scalar forms, apart from
the excluded primitive directions. Formula (12) applies. Other
factors are bounded and independent of that coordinate. The
resulting rank-four contribution is $O_{A,g,C}(K^{-1/6})$.

With no isolated coordinate, four components on eight slots must
all have size two. After permuting rows and columns the second
rectangle has rows $\rho_i x_i$ and columns $\sigma_j y_j$
for fixed positive rational multipliers. Consider one row
variable. Within each rectangle its four affine maps are distinct.
For generic choices of the two column coordinates, matching a
map across rectangles requires corresponding columns. An
accidental relation between different column variables costs
$O_A(1/K)$ in the normalized count. A match also requires
proportional forms. Matching **all** the maps in this row forces
$$
              T_1=\rho_i S_1,\qquad T_2=\rho_i S_2,\qquad
              \sigma_1=\sigma_2=\rho_i.
$$
This follows by comparing slope and intercept. The triangular
matrices in the list are pairwise nonproportional since their
$a/c$ are reduced and then the $b$ entry fixes the remaining
coefficient. Thus matching all rows requires $T=S$ and
$R=R'$ up to ordering.

Otherwise choose a row with an unpaired map. Each identical
pair in that row contributes $f^2=1+f_2$.
On expansion each term retains an unpaired factor and consists
of distinct affine maps of type (11). The estimate (12) again
gives $O_{A,g,C}(K^{-1/6})$. The row variable may have been
rescaled by an integer as above, which simply changes
$\alpha_i,y_i$ in (11).

Finally for $T=S,R=R'$ expand the eight squares $f^2=1+f_2$.
For each nonconstant term choose a row supporting one of its
factors. Its distinct maps satisfy (12). The constant term
contributes exactly
$$
                 w^2\binom K2^2\sum_T B_T=wW\sum_T B_T.
$$
Here we have returned to unordered rectangles. The exceptional
input equalities removed by the priority rule change this
diagonal by $O_{A,g,C}(K^{-1})$ at most, by Section 4.
This proves the second line of (3).

## 7. The two partial matches

For clarity, the following bounds show how much is left even
on the two lower positive ranks,
$$
          |V_2|\ll_{A,g,C} K^{5/4},\qquad
          |V_3|\ll_{A,g,C} K^{1/2}.                            \tag{14}
$$
Neither reaches a constant. We give the estimates for sums
with specified links imposed. To get exact patterns, subtract
the sums with additional links, working down from higher ranks.
An implied link need only be included once and a consistent
new constraint increases the rank. As before the independent
intersections have negligible absolute cost.

Rank two fixes one cell in the second rectangle given one in
the first. For the notation of (9) we have
$$
 K^{-2}\sum_{x,y}|C_T(x,y)|^2
       \ll K^{-6}\|BB^{\mathsf T}B\|_F^2+K^{-2}
       \ll Z_T^{3/2}.
$$
Indeed the sum of the sixth powers of the singular values is
at most the $3/2$ power of the sum of their fourth powers.
The matching of cells is injective, so by Cauchy the total
rank-two cost per specified link pattern is bounded by
$$
          \ll K^2\int (Z_T Z_S)^{3/4}\,d\nu\ll K^{5/4}.
$$
Here $K^2=J^2/K^2$ comes from one linked cell.

At rank three the two rectangles share a scaled row and two
scaled columns or vice versa. Indeed one side has rank one,
so all links on that side are the very same pair, prescribing
the same scaling. On the other side the matching is therefore
one-to-one. With a fixed row $x$ and columns $y,Y$, the average
over the remaining row is
$$
        B_{xy}B_{xY}\,(B^{\mathsf T}B)_{yY}/K+O(K^{-1}).
$$
Its mean square in $x,y,Y$ is $O(Z_T)$. Cauchy on the
partially matched grid now costs at most
$O(K\int (Z_T Z_S)^{1/2}\,d\nu)=O(K^{1/2})$ by (6).
This proves (14).

One concrete obstruction is already present for two different
matrices with **the same first row**. A rank-two term then
contains the signed inner product of the two arrays $C_T,C_S$
at exactly the same grid cells. Inequality (14) uses only
their sizes. The term $V_0$ has no repeated field inputs at
all and may interact with both partial matches. It would
suffice to estimate their **combined** signed contribution.

## 8. Numerical and formal checks

The [calculation](checks/fixed_triangles.py) uses the first prime
above $K^4$, $g=1$, $h=2$, $A=2$ and the eight matrices
$a\in\{2,3\}, b\in\{0,1\}, c\in\{5,7\}$. It takes the positive
primitive pairs up to $\lfloor J/8\rfloor$ on each side.
It keeps the exact zero convention. The full sum is computed
by forming the Gram matrix on the scalar indices of each
denominator line. Here is a selection of the
[archived results](checks/fixed_triangles.csv).

| $K$ | Pairs | $\mathcal R_2$ | Same matrix | Same matrix and rectangle | $wW\sum_T B_T$ |
| --- | --- | --- | --- | --- | --- |
| 5 | 7 | 0.253788 | 0.224218 | 0.232455 | 0.229376 |
| 7 | 23 | 0.240458 | 0.220119 | 0.216089 | 0.220316 |
| 9 | 63 | 0.246078 | 0.236110 | 0.236252 | 0.238928 |
| 11 | 143 | 0.259919 | 0.256481 | 0.256100 | 0.256497 |

The last two columns concern the exact diagonal before assigning
priority to independent equalities. The other contributions
are signed, so the columns need not be decreasing. These small
sizes test the normalization. They give no uniform bound in $A$
or decay rate in $K$.

For this specific list the predicted diagonal itself tends
to $3/\pi^2$. Indeed with $L=\lfloor J/8\rfloor$ the primitive
count is $\sum_{l\le L}\mu(l)\lfloor L/l\rfloor^2
=6L^2/\pi^2+O(L\log(2L))$ by Möbius inversion and the Euler
product. Each of the eight matrices loses at most a bounded
number of primitive directions. Thus the exact diagonal also
tends to $4\cdot8\cdot6/(64\pi^2)$ by Section 6. The limit
of the full sum would require the other signed contributions.

The [tests](checks/test_fixed_triangles.py) check direct expansion
at $K=3$, the finite fourth-moment exchange, the classification
of collisions, excluded pairs and the numerical archive.
[MixedFixedTriangles.lean](BitstringSieve/MixedFixedTriangles.lean)
checks the finite moment exchange, restriction inequality,
ratio algebra, the forced direction, coordinate matching,
bilinear identities, diagonal count and exponent arithmetic.
The stratification, trace estimates and asymptotic deductions
are outside Lean. From this directory run

```text
python -B checks/fixed_triangles.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next estimate I would pursue is the rank-two inner product
for equal first rows. In this case varying the second form
preserves the first scalar at every primitive pair. This
identifies a specific source of dependence that survives the
independent-form argument of Section 4. Even an estimate for
that class would leave the full restriction, the other
fixed-gap steps in the [gap character argument](GAP_CHARACTER_MOMENT.md)
and the prime-tuple problem open.
