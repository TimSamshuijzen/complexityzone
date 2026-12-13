# Upper tail of the row energy on the arithmetic sample

The [one-private-row calculation](PRIVATE_ROW.md#6-a-third-moment-with-one-row-fixed)
left a sign problem. A small complete **signed** third moment
does not control its positive part on the short denominators.
Two nonnegative fourth-degree expressions in centered rectangles
give the following partial resolution.

* The sampled fourth moment of the row energy is $O(K^{3/4})$.
  The sampled cubic moment is $O(K^{3/8})$. The sufficient target
  in [equation (21)](PRIVATE_ROW.md#6-a-third-moment-with-one-row-fixed)
  is $O(K^{1/5-\delta})$ for some $\delta>0$.
* Any adaptively chosen $m$ other rows have total squared
  correlation with cubic moment $O(m/\sqrt K)$. This includes
  choosing the largest correlations separately in each row.
* For the **signed sum** the remaining range can be restricted to
  $K^{1/3-\epsilon}<d_x\le K^{11/20+\epsilon}$ on the rare
  samples of the previous note. Even there the energy must be
  spread over many other rows in the sense of (12) below.
  Equation (15) forces many such roots to occur together
  in the same matrices.

The [later shifted moment](ALIGNED_EDGES.md) gives a power
saving for the signed sum by another route. Section 5 gives
an exhaustive finite calculation under the original denominator
and direction law.

## 1. Two positive moments

Use the [sample, vector box and matrices](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction)
of the previous note. In particular $p\asymp K^4$ is prime,
$p\equiv1\bmod6$ and $I=[K,2K)\cap\mathbb Z$. The coprime
$d,e\in(K^2,2K^2]$ with $(de,1080p)=1$ are uniform. With a
uniform sign $\sigma$ and $\tau$ uniform in $(e/d)(\mathbb F_p^\times)^2$,
set $\gamma=2\sigma g_0/(1080e^3)$. For an active primitive
vector $b$ and role $j=t,r$ put
$$
 M(x,y)= f(\gamma s(b)\tau(y-\tau x))f(\gamma j(b)\tau(y-\tau x)),
 \qquad G=K^{-1}MM^{\mathsf T}.
$$
Here $f$ is the normalized rank-two Kloosterman trace. Grids
with a zero or repeated label $\tau(y-\tau x)$ have zero
matrices and keep their original probability. Write
$$
 [Z]_\omega=K^{-5}\sum_{b,j}\sum_{x\in I} Z_{bjx}(\omega),
 \qquad \langle Z\rangle=\mathbb E_\omega[Z]_\omega .
$$
These positive measures have bounded mass. In particular
$\mathcal U_3=1+[d_x^3]_\omega$ with $d_x=(G^2)_{xx}$.
For $a\ne x$ define
$$
 z_a=G_{xa}^2,\qquad h_a=K^{-2}\sum_y M(x,y)^2M(a,y)^2,
 \qquad r_a=z_a-h_a .
$$
All sums over $a$ below omit $x$. Set
$$
 v_x=\sum_a z_a,\quad F_x=\sum_a z_a^2,\quad
 R_x=\sum_a r_a,\quad J_x=\sum_a r_a^2,\qquad
 d_x=G_{xx}^2+v_x .
$$
The subtraction in $r_a$ removes equal columns. We have
$0\le h_a\ll K^{-1}$ and $0\le d_x-R_x\ll1$ since $|M|\le4$.
Two [previous moment bounds](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate)
give
$$
 \langle d_x^2\rangle\ll1,\qquad \langle F_x\rangle\ll K^{-1}.    \tag{1}
$$
Indeed $d_x^2\le G_{xx}(G^3)_{xx}$ by Cauchy in an eigenbasis,
and $\sum_x F_x=D$.

The new estimates are
$$
 \boxed{\langle R_x^4\rangle\ll K^{3/4},\qquad
        \langle J_x R_x^2\rangle\ll1.}                           \tag{2}
$$
In the second expression the same private row occurs in two
specified positions. This particular restriction preserves
nonnegativity for each matrix. It gives a stronger bound
than simply estimating everything by the fourth moment.

Since $F_x\le2J_x+O(K^{-1})$ and $R_x^2\ll 1+d_x^2$, (1) and
(2) imply
$$
 \boxed{\langle d_x^4\rangle\ll K^{3/4},\qquad
         \langle F_xd_x^2\rangle\ll1,\qquad
         \langle F_xd_x\rangle\ll K^{-1/2}.}                     \tag{3}
$$
For the middle bound use $F_xd_x^2\ll F_x+F_xR_x^2$ before
substituting the bound on $F_x$. The last bound is Cauchy
with weight $F_x$.

## 2. Completing four rectangles

Use $M(x,y)=f(u(x+\lambda y))f(v(x+\lambda y))$ over all
$\lambda uv(u-v)\ne0$, without a grid restriction. Denote the
sum over these triples divided by $p^3$, averaged also over
$x\in I$, by $\langle\cdot\rangle_c$. We prove
$$
 \langle R_x^4\rangle_c\ll K^{-5/4},\qquad
 \langle J_xR_x^2\rangle_c\ll K^{-2}.                             \tag{4}
$$
The [short-denominator transfer](PRIVATE_ROW.md#23-returning-to-the-original-sample)
then proves (2). In detail,
$(\lambda,u,v)=(-1/\tau,-\gamma\tau^2s(b),-\gamma\tau^2j(b))$.
The ratio determines the projective vector with boundedly
many primitive lifts in the box. For each lift and sign,
the scale permits at most three $e$, of mass $O(K^{-2})$ each,
and prescribing $\tau$ costs $O(p^{-1})$. Including $K^{-4}$
gives $O(K^2p^{-3})$ per triple. Both expressions in (4)
are pointwise nonnegative before expansion, so one may discard
the grid test and pay this factor $O(K^2)$.

### 2.1. Complete sums and sections

Write $X=(x,a_1,\ldots,a_4)$ and $Y=(y_1,y'_1,\ldots,y_4,y'_4)$.
Require $a_i\ne x$ and $y_i\ne y'_i$ for every $i$. Let $T(X,Y)$
sum over the starred triples the product of the sixteen $M$ entries
of the four rectangles $\{x,a_i\}\times\{y_i,y'_i\}$, with
multiplicity. The first expression in (4) is
$K^{-9}p^{-3}\sum T(X,Y)$. The second has the same formula
restricted to $a_1=a_2$.

If a physical cell occurs just once, then $|T|\ll p^2$.
Outside boundedly many $\lambda$ the distinct cells give
distinct nonzero labels. The sums over $u$ and $v$ separately
cost $O(\sqrt p)$ by
[Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18).
Deleting $u=v$ costs $O(p)$ per direction. The excluded directions
cost $O(p^2)$ in all. Without a singleton each private row must
occur at least twice and every column must occur at least twice
at the root $x$. There are at most two different private rows and
four different columns, hence $O(K^7)$ tuples including $x$.

Call a tuple exceptional if $|T|>C p^{3/2}$ for a sufficiently
large fixed $C$. Here are the section bounds, with dimension
referring to an algebraic set of uniformly bounded degree
containing the exceptional points.

| Fixed data | Free coordinates | Exponent of the extension second moment | Dimension bound |
| --- | ---: | ---: | ---: |
| Valid $X$ | All eight columns | $11$ | $7$ |
| Valid $X$, one pair of column positions identified | Seven columns | $10$ | $6$ |
| Eight distinct nonzero columns | All five rows | $17/2$ | $4$ |
| Neither group fixed, valid rows | Thirteen coordinates | $16$ | $12$ |

For clarity, over an extension of size $q$ expand $|T|^2$
using two parameter triples. With $X$ fixed, transpose by
$(\lambda,u,v)\mapsto(1/\lambda,\lambda u,\lambda v)$.
Each free column position now has two distinct incident
row labels. In that variable the four affine maps from a
single triple are distinct. Failure to have a singleton
in the two copies requires equality of the unordered pairs
of slopes and of the unordered pairs of shifts. Taking
differences of the shifts forces the second direction to be
the first up to sign in transposed coordinates. Thus at most
$O(q^3)$ pairs of triples fail at any one of the eight
positions. All other pairs save a square root at each position
by the [affine trace argument over extensions](COMMON_HEIGHTS.md#21-six-private-rows)
using [Fouvry, Kowalski and Michel, Section 3.2](https://arxiv.org/pdf/1405.2293#page=17).
This costs $O(q^8(q^3+q^6q^{-4}))$. With one identification,
bound that column sum trivially and use the six remaining
positions, giving $O(q^7(q^3+q^6q^{-3}))$.

With eight distinct nonzero columns fixed the four private
rows each have two distinct incident labels. At the root the
eight shifts are distinct, and equality of the shift sets
still leaves boundedly many directions by matching one
nonzero label. The five independent row sums therefore
cost $O(q^5(q^3+q^6q^{-5/2}))$. Here all row positions are
summed freely in the nonnegative second moment, even though
the final tuples obey inequalities. The global estimate
follows by summing the first bound over valid rows.

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one. As in the
[complete cycle argument](PRIVATE_ROW.md#22-completing-the-simple-six-cycle),
use compact direct image of the 32 Kloosterman phases with
Tate twist 16, including the fixed open conditions. Degrees
and the number of variables are bounded also in every section,
so the [complexity and integral weight argument](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
is uniform. The weight-four dimension bound is the floor
of the moment exponent minus four. This gives the table
with one common threshold $C$.

### 2.2. Counting the exceptions

For the repeated private row in (4), there are at most $K^4$
row lists and $O(K^7)$ exceptional columns per list by the first
section. We use throughout the elementary grid bound
$O(K^d)$ for bounded-degree sets of dimension at most $d$.
For example, on an irreducible positive-dimensional component
slice at the $K$ values of a nonconstant coordinate and apply
induction, using the degree bound for each slice.

For the unrestricted fourth power, tuples with at most six
different columns cost $O(K^{11})$ altogether. With exactly
seven different columns the second section gives $O(K^{11})$
exceptions after summing over rows and the possible identifications.
For eight distinct columns, the global bound supplies a nonzero
polynomial of bounded degree vanishing on the exceptional tuples.
Their set is invariant under independent nonzero scalings of $X$
and $Y$, by reindexing the parameters. For large $p$ each
bihomogeneous part thus vanishes there. Factor one nonzero part
over $\overline{\mathbb F}_p$. Every factor is bihomogeneous
by the highest and lowest degrees in each group.

A pure row factor gives $O(K^4)$ possible rows and $O(K^7)$
exceptional columns for each. A pure column factor gives
$O(K^7)$ columns and $O(K^4)$ exceptional rows for each.
For a mixed factor the next section gives $O(K^{47/4})$ pairs.
Consequently
$$
\begin{aligned}
 \langle R_x^4\rangle_c
  &\ll K^{-9}\big(K^7+K^{47/4}p^{-1}+K^{13}p^{-3/2}\big)
        \ll K^{-5/4},\\
 \langle J_xR_x^2\rangle_c
  &\ll K^{-9}\big(K^7+K^{11}p^{-1}+K^{12}p^{-3/2}\big)
        \ll K^{-2}.
\end{aligned}                                                    \tag{5}
$$
The trivial complete bound is used only for the tuples without
a singleton. The proof of (2) is complete subject to the grid
count below.

## 3. A mixed equation in five rows and eight columns

Let $P(X,Y)$ be an absolutely irreducible bihomogeneous
polynomial of bounded degree with positive degree in each
group, over $k=\overline{\mathbb F}_p$. Uniformly in $P$,
$$
 \boxed{\#\{(X,Y)\in I^5\times I^8:P(X,Y)=0\}\ll K^{47/4}.}       \tag{6}
$$
The useful observation is that if a whole projective row line
satisfies the equation at $Y$, this usually imposes **two**
conditions on $Y$. The lines for which it can impose just one
condition satisfy a separate polynomial relation on their bases.

### 3.1. Short lines in the row variables

Count first primitive integer $X$ of sup norm at most
$U\le 2K$, keeping $Y\in I^8$. Use the
[projective covering argument](EVEN_RATIOS.md#51-a-nonlinear-homogeneous-polynomial-in-six-coordinates)
in five coordinates. The lattice of integral relations on $X$
has rank four and covolume $\|X\|_2$ by primitivity. By
[Minkowski's second theorem](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf#page=37)
its first three successive minima have product $O(U^{3/4})$.
The common kernel of the three relations is a rational plane
whose saturated integer lattice has determinant
$D\ll U^{3/4}$. Indeed the dual exterior product of the
relations is a nonzero integral multiple of the primitive
exterior product of a basis of that lattice. This gives
a projective line through $[X]$. Assign one such line to
each $X$ independently of $Y$.

In a dyadic range $D\asymp H$ take a shortest lattice vector
$v$ and a second basis vector $w$ reduced along $v$. Their
dyadic lengths $A,B$ satisfy $A\le B$ and $AB\asymp H$
by the angle bound. There are $O(A^5B^5)$ pairs in constant
enlargements of these boxes. Each line supplies $\gg B/A$
such pairs by replacing $w$ with $w+jv$ for $0\le j\le B/A$.
This gives $O(H^5)$ lines on summing over dyadic $A\ll\sqrt H$,
since $\sum A^2/H\ll1$. Each line has $O(U^2/H)$ integer
points of height at most $U$ since both basis lengths are
$O(U)$ and the angle is bounded away from zero.

For a fixed $Y$, if $P(sv+tw,Y)$ is nonzero as a binary
form, it has boundedly many projective roots. The basis
is independent modulo $p$ by saturation. Distinct rational
directions of height at most $U$ remain distinct modulo $p$
since $2U^2<p$ for large $K$. Each direction gives at most
two primitive vectors. These cases therefore cost
$$
                   O(K^8 U^{15/4}).                             \tag{7}
$$

### 3.2. Lines on which the binary form vanishes

First remove $X$ for which $P(X,Y)$ is identically zero
in $Y$. The coefficient polynomials in $X$ have no common
nonconstant factor by irreducibility. Their simultaneous
zero set has dimension at most three, so the cost is
$O(U^3K^8)$. Here and below a codimension-one component of
a common zero set would give a common irreducible factor.
The degree bounds are uniform by bounded-degree intersection.

On each assigned line expand $P(sv+tw,Y)$ in $s,t$.
If its coefficients in $k[Y]$ have no common nonconstant
factor, their common zero set has dimension at most six.
For each assigned $X$ this costs $O(K^6)$ choices of $Y$,
giving $O(U^5K^6)$ in total.

Consider the remaining lines, for which the coefficient
polynomials have a common nonconstant factor. The property
is basis independent. We claim the number of such lines
with $D\asymp H$ is
$$
                              O(H^{9/2}).                        \tag{8}
$$
To see this, treat $v,w$ first as independent indeterminates
in two groups of five. The polynomials $P(v,Y),P(w,Y)$ are
coprime in $k[v,w,Y]$, since they are irreducible and
nonassociate. For each $Y_i$ appearing in $P$, their
resultant in $Y_i$ is nonzero by Gauss's lemma. Select one
nonzero coefficient of that resultant in the other $Y$
variables. The product of the selected coefficients is a
nonzero polynomial $L(v,w)$ of bounded degree.

For any basis of a remaining line, the common factor divides
both endpoint evaluations. It depends on some $Y_i$, so
the corresponding resultant specializes to zero identically
in the other variables. This also holds if an endpoint
polynomial vanishes identically, by the Sylvester determinant
with the original positive degrees. Thus $L(v,w)=0$ for
every basis of the line, including all the shifts used in
Section 3.1. By the polynomial grid bound in boxes of side
lengths comparable to $A,B$, there are
$O(A^4B^5+A^5B^4)$ such pairs. Divide by $B/A$ and sum
over dyadic $A\ll\sqrt H$. The bound per range of $A$ is
$O(H^4 A)$, giving (8).

Each remaining $X$ outside the removed base set still imposes
at least one equation in $Y$. Thus the last cost, summed
over dyadic $H\ll U^{3/4}$, is
$$
       \ll K^7\sum_H H^{9/2} U^2/H \ll K^7 U^{37/8}.
$$
Finally split the original $X$ by the gcd $g$ of its entries
and take $U=2K/g$. Homogeneity removes the factor $g$.
Every power of $U$ above exceeds one, so summing over $g$
preserves the bounds with $U=2K$. The largest is (7),
which proves (6).

## 4. What can still contribute

### 4.1. Upper tail and concentration

Cauchy between (1) and (3) and pointwise truncation give,
for $T>0$,
$$
\begin{aligned}
 \langle d_x^3\rangle&\ll K^{3/8},\\
 \langle\mathbf1_{d_x>T}\rangle
       &\ll \min(T^{-2},K^{3/4}T^{-4}),\\
 \langle d_x^3\mathbf1_{d_x>T}\rangle
       &\ll K^{3/4}/T,\qquad
 \langle d_x^3\mathbf1_{d_x\le T}\rangle\ll T .
\end{aligned}                                                    \tag{9}
$$
In particular the upper tails satisfy these same bounds for
$(R_x)_+=\max(R_x,0)$ since it is at most $d_x$.

For any choice of at most $m$ other rows, let $S$ be the sum
of their $z_a$. Then $S^2\le mF_x$ and $S\le d_x$, so
$$
           \boxed{\langle S^3\rangle\le m\langle F_xd_x\rangle
                                    \ll m K^{-1/2}.}            \tag{10}
$$
In particular, on $S\ge c d_x$ for fixed $c>0$ the contribution
of $d_x^3$ is $O(c^{-2}m K^{-1/2})$ by using $c^2 d_x^2\le mF_x$.
There is no union bound over subsets here.

One can sharpen the test by adapting it to the size of the
energy. Fix $0<\epsilon<1/10$ and put
$$
  m(d)= K^{1/5-\epsilon}\max(K/d,d)\quad(d>0).
$$
Discard rows with $d_x>0$ and $d_x^2\le m(d_x)F_x$. On these
rows
$$
       d_x^3\le K^{1/5-\epsilon}(K+d_x^2)F_x .
$$
By (1) and (3) the entire discarded cubic moment is
$O(K^{1/5-\epsilon})$. In combination with (9) this proves
$$
 \mathbb E\mathcal U_3
  = \langle d_x^3\mathbf1_{\mathcal W}\rangle
       +O(K^{1/5-\epsilon}),                                    \tag{11}
$$
where $\mathcal W$ requires
$$
 \boxed{\quad K^{1/5-\epsilon}< d_x\le K^{11/20+\epsilon},
       \qquad d_x^2> K^{1/5-\epsilon}\max(K/d_x,d_x)F_x .\quad}     \tag{12}
$$
In this range $v_x=d_x-O(1)$ and $R_x=d_x-O(1)$.
The effective number of other rows $n_x=v_x^2/F_x$
(with value zero for $F_x=0$) must therefore be
$\gg K^{1/5-\epsilon}\max(K/d_x,d_x)\ge K^{7/10-\epsilon}$
for large $K$. By Cauchy $n_x\le K-1$. The lower bound is
stronger away from $d_x\asymp\sqrt K$. For example, near
$d_x=K^{1/3}$ it is $\gg K^{13/15-\epsilon}$. This statistic
measures participation by squared correlations, so one
especially large entry can reduce it substantially.

### 4.2. The signed one-row sum

Recall $\mathcal B=1+K^{-5}\sum_{b,j}\operatorname{tr}G^3$,
$\mathbb E\mathcal B\ll1$, $\mathbb E\mathcal B^2\ll K^{4/5}$.
By [the signed reduction (19)](PRIVATE_ROW.md#5-the-remaining-large-samples),
for any event $E$ on the arithmetic samples,
$$
 |\mathcal T(E)|\ll K^{-1}
    +K^{-1/2}\mathbb E\mathbf1_E\,\mathcal B\,\mathcal U_3^{1/2}.
$$
For an unrestricted estimate,
$\mathcal U_3^{1/2}\ll(1+[d_x^4]_\omega)^{3/8}$ by bounded mass.
Hölder with exponents $8/5,8/3$ and
$\mathbb E\mathcal B^{8/5}\le
(\mathbb E\mathcal B)^{2/5}(\mathbb E\mathcal B^2)^{3/5}$ gives
$$
            |\mathcal T(E)|\ll
            K^{-1/2+(3/8)(4/5+3/4)}=K^{13/160}.                 \tag{13}
$$
This improves the previous exponent $1/10$ but is still positive.

For the power-saving question let $\mathcal W'$ be (12)
with lower cutoff **raised** to $K^{1/3-\epsilon}$.
Retain the [simultaneous large event $E_*$](PRIVATE_ROW.md#11-three-statistics-of-the-same-sample).
Then
$$
 \boxed{|\mathcal T(\mathrm{all})|
 \ll K^{-\epsilon/2}
 + K^{-1/10}
    \left(\mathbb E\mathbf1_{E_*}
         [d_x^3\mathbf1_{\mathcal W'}]_\omega\right)^{1/2}.}      \tag{14}
$$
Indeed, the complement of $E_*$ costs $O(K^{-1/20})$.
Inside $E_*$ use subadditivity of the square root to split
the majorant. Small rows and the added constant in $\mathcal U_3$
cost $O(K^{-1/2}K^{(1/3-\epsilon)3/2}\mathbb E\mathcal B)$
directly. The high and concentrated tails from (11) cost
$O(K^{-1/10}K^{(1/5-\epsilon)/2})$ by Cauchy against $\mathcal B$.
The same Cauchy step on the remainder gives (14).
This is a restriction on the positive majorant. No row-dependent
cut has been inserted into the original shape weights.

### 4.3. How many large rows must occur together

There is a further restriction at the level of a single
arithmetic sample. Take $0<\epsilon<1/20$, and write
$$
 V(\omega)=[d_x^3\mathbf1_{\mathcal W'}]_\omega,\qquad
 \Omega=E_*\cap\{V>K^{1-\epsilon}+K^{-3/5-\epsilon}\mathcal B^2\}.
$$
One may **replace $E_*$ by $\Omega$ in (14)**. Indeed in the
signed majorant, before the final Cauchy step, the part of
$E_*$ outside $\Omega$ costs at most a constant times
$$
 K^{-1/2}\left(K^{(1-\epsilon)/2}\mathbb E\mathcal B+
          K^{-3/10-\epsilon/2}\mathbb E\mathcal B^2\right)
 \ll K^{-\epsilon/2}.
$$
Moreover $\Pr(\Omega)\ll K^{-5/8+\epsilon}$ by (9) and Markov.

On $\Omega$, each summand in $V$ is at most
$K^{33/20+3\epsilon}$. Thus at the **same** $(\gamma,\tau)$,
$$
 \#\{(b,j,x)\in\mathcal W'\}
  \ \gg\ K^{87/20-4\epsilon}
           (1+K^{-8/5}\mathcal B^2).                             \tag{15}
$$
In particular there are $\gg K^{67/20-4\epsilon}$ distinct
vectors $b$ each having a role with $\gg K^{7/20-4\epsilon}$
distinct root rows in $\mathcal W'$. Indeed there are at most
$O(K^4)$ vector-role pairs. Those with fewer rows than a
sufficiently small constant times $K^{7/20-4\epsilon}$ account
for at most half the lower bound. Each remaining pair accounts
for at most $K$ rows and each vector has just two roles.
Every such root also has the participation bound of (12).
This excludes isolated large rows even when their individual
correlations are spread out. The count concerns simultaneous
occurrence and makes no independence assumption.

## 5. Arithmetic calculation

The [calculation](checks/row_energy_tail.py) uses the same
[inner box](PRIVATE_ROW.md#71-the-original-signed-test) as before,
with $1\le m,n\le\lfloor K^2/8\rfloor$, $(m,n)=1$,
$(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and all active vectors.
All admissible directions are enumerated. Signs and denominators
are grouped by common scale with their exact multiplicities.
The Kloosterman traces and aggregates are evaluated numerically
in double precision. As in the
[earlier diagnostics](PRIVATE_ROW.md#72-matrix-diagnostics),
take the mean over the $N$ active vectors, both roles and all
$K$ rows. Write $\mathbf E$ and $\mathbf P$ for this convention
including the original arithmetic probabilities. Multiply
$\mathbf E$ by $2N/K^4$ to obtain $\langle\cdot\rangle$.
No admissibility renormalization is made.

### 5.1. Large energy and the self term

Here $L=\{d_x>8\}$. The last three columns are respectively
the fraction of the full cubic moment in $L$, and the ratios
of the self cube and the off-diagonal cube to the full cube
**within** $L$. All are ratios of sums. The last two ratios
omit the two mixed terms in $(G_{xx}^2+v_x)^3$.

| $K$ | $p$ | $N$ | $\mathbf E d_x^3$ | $\mathbf P(L)$ | Cubic share | Self ratio | Off-diagonal ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 7 | 157.585 | 5.412% | 81.55% | 49.91% | 2.82% |
| 6 | 1297 | 11 | 112.670 | 4.272% | 73.70% | 45.44% | 3.15% |
| 7 | 2437 | 22 | 90.830 | 3.596% | 67.20% | 43.78% | 3.19% |
| 8 | 4099 | 41 | 73.042 | 2.918% | 59.46% | 41.81% | 3.30% |
| 9 | 6571 | 61 | 60.624 | 2.359% | 51.83% | 40.19% | 3.41% |
| 10 | 10009 | 89 | 51.961 | 1.914% | 44.96% | 38.90% | 3.49% |

For example, at $K=10$ the mixed terms account for about
57.6% of the cubic moment above 8. Cubing the off-diagonal
energy alone on exactly those rows retains only 3.49%.
Since the self term is bounded uniformly in $K$, interpreting
this finite tail as a growing off-diagonal effect would be
misleading.

### 5.2. Centered rectangles and concentration

The two positive expressions in (2) are included here.
The positive and negative columns are the moments of
$\max(R_x,0)$ and $\max(-R_x,0)$ separately. The last
column is the fraction of the positive cubic moment from
$R_x>2$.

| $K$ | $\mathbf E(R_x)_+^3$ | $\mathbf E(R_x)_-^3$ | $\mathbf E R_x^4$ | $\mathbf E J_xR_x^2$ | $\mathbf P(R_x>2)$ | Positive cubic share |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 0.25867 | 0.17752 | 1.36378 | 1.01075 | 0.5609% | 69.43% |
| 6 | 0.22598 | 0.12257 | 0.91503 | 0.63601 | 0.4926% | 62.32% |
| 7 | 0.17834 | 0.09752 | 0.61116 | 0.39741 | 0.3925% | 53.50% |
| 8 | 0.14806 | 0.07927 | 0.43878 | 0.27146 | 0.3150% | 46.05% |
| 9 | 0.12478 | 0.06603 | 0.32939 | 0.19508 | 0.2471% | 39.30% |
| 10 | 0.10682 | 0.05612 | 0.25485 | 0.14573 | 0.1938% | 33.41% |

For an independent view of concentration put $v'_x=v_x-\max_a z_a$.
Here the denominator for both fractions is $\mathbf E v_x^3$
over the full sample.

| $K$ | $\mathbf E v_x^3$ | $\mathbf E (v'_x)^3/\mathbf E v_x^3$ | Share of $v_x^3$ where $n_x\ge(K-1)/2$ |
| ---: | ---: | ---: | ---: |
| 5 | 5.4353 | 7.11% | 51.21% |
| 6 | 4.5214 | 10.24% | 42.68% |
| 7 | 3.8902 | 13.03% | 36.15% |
| 8 | 3.4004 | 15.91% | 31.61% |
| 9 | 3.0433 | 18.73% | 28.16% |
| 10 | 2.7763 | 21.38% | 25.23% |

Removing one strongest neighbor has a substantial effect at
all six sizes. The last column uses a fixed fraction of the
available neighbors. This descriptive cutoff differs from
the asymptotic test (12).

The [Gram calculation](checks/private_row_gram.csv) gives
$\max_\omega\mathcal B=1.241,1.207$ at $K=9,10$, respectively.
Both are below $K^{3/5}=3.737,3.981$, as also happened at
$K=5,\ldots,8$. The rare event $E_*$ is empty at all six
sizes for this box. The numerical tails concern the full
arithmetic sample. They cannot establish decay on the
remaining event in (14) or an asymptotic exponent.

### 5.3. Reproduction and scope

The [tail archive](checks/row_energy_tail.csv) gives strict
thresholds $0,1,2,4,8,16,32,64$. The ordinary columns use
$d_x>T$. The columns `R_mass` and `R_positive` use $R_x>T$,
`R_negative` uses $R_x<-T$ with the sign reversed for the cube,
and `R_fourth` and `R_sq_repeated` use $|R_x|>T$.
All tail moments include the indicator without division by
the tail mass. The `spread_cubic` column adds the participation
test in the last table.

From the Lean directory run the following. Both scripts print
CSV to standard output and accept a smaller maximum $K$.

```text
python -B checks/row_energy_tail.py
python -B checks/private_row_gram.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_row_energy_tail.py) expand ordered
rectangles and the tied private rows directly, check the
tail inequalities and nesting, regenerate $K=5$, and compare
$\mathbf E d_x^3$ and $K\mathbf E F_x$ with the
[separate Gram calculation](checks/private_row_gram.csv).

[MixedRowEnergyTail.lean](BitstringSieve/MixedRowEnergyTail.lean)
checks the finite equal-column subtraction, repeated-row
identity, uncentering, selected-entry bound, interpolation,
upper cutoff, concentration inequality and exponent arithmetic.
The trace estimates, projective grid count, arithmetic transfer
and asymptotic conclusions are outside Lean.

## 6. Next question

I would study two distinct root rows in the same matrix on
the samples in (15). If $N_{bj}$ counts the roots in
$\mathcal W'$ for that vector and role, Cauchy gives
$\sum_{b,j}N_{bj}(N_{bj}-1)\gg K^{47/10-8\epsilon}$ on
$\Omega$, since $\sum N_{bj}\gg K^{87/20-4\epsilon}$ and
there are $O(K^4)$ pairs $(b,j)$. The diagonal is negligible
for this range of $\epsilon$. This points to a two-root tail
estimate with shared denominators and direction.

A precise sufficient estimate is available. Put
$w_{bjx}=d_x^3\mathbf1_{\mathcal W'}$ in each matrix and
$$
  P_2=K^{-6}\sum_{b,j}\sum_{x\ne x'}w_{bjx}w_{bjx'} .
$$
Cauchy in $(b,j)$ and the upper cutoff give
$$
 V^2\ll P_2+K^{-6}\sum_{b,j,x} w_{bjx}^2
       \le P_2+K^{13/20+3\epsilon}V
$$
up to a fixed factor. On $\Omega$ the last term can be
absorbed for large $K$, since $V>K^{1-\epsilon}$. Hence
$\mathbb E\mathbf1_\Omega V\ll
K^{-1+\epsilon}\mathbb E\mathbf1_\Omega P_2$. In particular
$$
 \boxed{\mathbb E\mathbf1_\Omega P_2\ll K^{6/5-2\epsilon}
     \quad\Longrightarrow\quad
      |\mathcal T(\mathrm{all})|\ll K^{-\epsilon/2}.}             \tag{16}
$$
This criterion only counts **different** root rows for the
same vector and role. A bound for the left side of (16) at
this strength is open.

The [two-root continuation](TWO_ROOT_TAIL.md) bounds the
joint tail using the cube of the matrix mean. It also
keeps the interaction through the other rows in the signed
estimate, improving the unrestricted exponent to $11/420$.
The sufficient estimate for $P_2$ in (16) remains open.
