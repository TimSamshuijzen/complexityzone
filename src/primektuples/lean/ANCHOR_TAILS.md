# Exceptional anchored rectangle sums

[Equation (17) of the large-height note](LARGE_HEIGHT.md#51-a-direct-consequence-before-squaring)
leaves the signed terms in which at least one normalized anchor
$A=K^2 a_{bz}$ exceeds $K^{1/18}$ in absolute value. What makes
one anchor large?

* The two rectangles have a common multiplier $W$ and two
  signed sums $U_t,U_r$ over private corners. The error in
  $A=W U_tU_r+E$ has **bounded second moment**, uniformly even
  at a fixed vector and cell.
* The two averages $D_t,D_r$ of squared private weights have
  correlation $1/3+O(K^{-1})$. The leading covariance comes
  from the first trace on the two sides through the anchor.
  It persists after weighting by any fixed polynomial of the
  common traces with positive mean and nonnegative values.
* Unless both signed sums reinforce across rows and columns,
  the large anchors contribute $O(K^{-1/108})$ in first
  absolute moment. For the original signed sum one can also
  discard all products $|A A'|\le K^{17/90}$ at a cost
  $O(K^{-1/144+o(1)})$.
* If just one anchor exceeds the old cutoff, its two private
  sums can now both be required to exceed a constant times
  $K^{17/480}$ in magnitude, with the sign of the anchor fixed
  by $W U_t U_r$. The case of two large anchors still has
  fewer restrictions. Neither remaining signed sum is bounded
  here by a quantity tending to zero.

Sections 1–5 give the arguments for review. Section 6 separates
the small numerical samples from the asymptotics. The
[Lean companion](BitstringSieve/MixedAnchorTails.lean) checks
finite steps only.

## 1. Cutting the two rectangles apart

Use the [gap-two law](DIRECTION_LAGS.md#1-the-probability-law-and-the-estimate)
with $p\asymp K^4$ prime, $p\equiv1\bmod 6$, $G=\mathbb F_p^\times$,
$I=[K,2K)\cap\mathbb Z$. The coprime denominators $d,e$ are
uniform in $(K^2,2K^2]$ with $(de,1080p)=1$. Choose a uniform
sign $\sigma$ and take $\tau$ uniform in $(e/d)G^2$. The
scale is $\gamma=2\sigma g_0/(1080e^3)$ with fixed $g_0$.
In Sections 1–4 we may **fix** $d,e,\sigma$, the primitive
vector $b$ of height $O(K^2)$ and the cell $z=(x,y)\in I^2$.
Write $s,t,r$ for the values at $b$ of the three fixed rational
linear forms, pairwise independent. Assume these values are
nonzero and distinct in the field. Other vectors contribute zero.

For $a=(v,w)\in I^2$ put
$$
 L_\tau(a)=\tau(w-\tau v),\qquad
 g_j(a)=f(\gamma j L_\tau(a)),\qquad
 f(q)=p^{-1/2}\sum_{h\in G}\exp(2\pi i(h+q/h)/p).
$$
The grid is admissible if all $K^2$ labels $L_\tau(a)$ are
distinct and nonzero. Put all statistics below equal to zero
on excluded grids, keeping the original probability denominator.
The traces are real and bounded by 2. A private corner $(X,Y)$
has $X\ne x$, $Y\ne y$. With
$$
 B_{XY}=\{(x,Y),(X,y),(X,Y)\},\qquad
 W=g_s(z)^2g_t(z)g_r(z),
$$
let $P^j_{XY}$ be the product of $g_s(a)g_j(a)$ over $a\in B_{XY}$
for $j=t,r$. Retain this product only if all eight inputs
of the full rectangle, **including** the two at $z$, are
distinct. Otherwise put it equal to zero. Write $P^j_{X*}$
and $P^j_{*Y}$ for unnormalized row and column sums. Define
$$
\begin{aligned}
 U_j&=K^{-1}\sum_{X,Y}P^j_{XY},&
 D_j&=K^{-2}\sum_{X,Y}(P^j_{XY})^2,\\
 R_j&=K^{-2}\sum_X(P^j_{X*})^2,&
 C_j&=K^{-2}\sum_Y(P^j_{*Y})^2,\\
 H_j&=\max(R_j,C_j,D_j),&
 Q_j&=|U_j|/\sqrt{H_j}.
\end{aligned}                                                    \tag{1}
$$
Use $Q_j=0$ when $H_j=0$. Define the overlap
$$
 O=K^{-2}\left(\sum_X P^t_{X*}P^r_{X*}
       +\sum_Y P^t_{*Y}P^r_{*Y}
       -\sum_{X,Y}P^t_{XY}P^r_{XY}\right).
$$
Let $C_*$ be $K^{-2}$ times the sum of $P^t_{XY}P^r_{X'Y'}$
with $X\ne X'$, $Y\ne Y'$ that fail the remaining cross
checks. Of the 16 inputs, merge the two copies of the $s$
slot at $z$ and require the 15 labelled slots so obtained
to be pairwise distinct. This is the
[original clean shape](CUBIC_LINES.md#11-the-two-copies-of-a-shape).
The normalization of $a_{bz}$ is $K^{-4}$ per shape.
Inclusion-exclusion gives the exact identity
$$
 \boxed{A=K^2a_{bz}=W(U_tU_r-O-C_*),\qquad
                |O|\le 3\sqrt{H_t H_r}.}                       \tag{2}
$$
The bound follows by Cauchy on each inner product. No division
by a potentially tiny common trace was used.

### 1.1. What the ratio measures

Cauchy gives $Q_j^2\le K-1$. If $Q_j>L$, any $m$ selected
rows contribute in absolute value at most $\sqrt m/L$ times
the magnitude of the total. The same holds for any $m$
columns or any $m$ individual entries. Indeed their sum in
absolute value is at most $\sqrt m\,K\sqrt{H_j}$. Also
$$
 K^{-2}\sum_{X\ne X',\ Y\ne Y'}P^j_{XY}P^j_{X'Y'}
       = U_j^2-R_j-C_j+D_j
       \ge (1-2/L^2) U_j^2.                                    \tag{3}
$$
This last test forces a positive disjoint contribution for
$L>\sqrt2$. The numerical thresholds in Section 6 are much
closer to 1, so that implication is only asymptotic there.

## 2. Uniform bounds for the strips and corrections

Write $\mathbb E$ for the direction mean at the fixed data.
The required estimates are
$$
 \boxed{\mathbb E U_j^2\ll1,\quad \mathbb E H_j^2\ll1,\quad
        \mathbb E C_*^2\ll1,\quad
        \mathbb E |A-WU_tU_r|^2\ll1.}                           \tag{4}
$$
In particular $\mathbb E|A|\ll1$ by Cauchy. The estimates
hold also after averaging over the other data.

### 2.1. The trace input

Use the [quadratic input argument](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
and its [moment version](DIRECTION_CYCLES.md#5-applying-the-band-estimate-to-kloosterman-products).
For boundedly many distinct polynomials
$\gamma j \tau(w-\tau v)$, any fixed joint monomial in their
traces has direction mean equal to the independent Haar
$\mathrm{SU}(2)$ trace moment up to $O(K^{-2})$. The moments
of one trace are zero in odd degree and
$\mathrm{Cat}_h=\binom{2h}{h}/(h+1)$ in degree $2h$.
In particular a singleton polynomial gives mean $O(K^{-2})$.
The constants can depend on the fixed degrees.

For clarity, the geometric input is the product criterion in
[Fouvry, Kowalski and Michel, Lemma 2.4](https://arxiv.org/pdf/1405.2293#page=9)
and the [Kloosterman case in Section 3.2](https://arxiv.org/pdf/1405.2293#page=17).
Different nonzero simple roots distinguish the pullbacks.
For equal roots one first separates the scalar translates,
then pulls their connected product back by the common quadratic.
The normalized determinant is trivial. The constant term in
the tensor decomposition therefore gives the stated moments.
The remaining terms have square-root cancellation, including
with the quadratic twist selecting the coset. The excluded
grids remove $O(K^2)$ directions by the coordinate and
coordinate-difference ratios, at cost $O(K^{-2})$.
For any fixed list of rectangles the extra numerical masks
remove only $O(1)$ directions unless two polynomials coincide
identically inside a rectangle. Such a rectangle is always zero.

### 2.2. A fourth moment along one row

The [single rectangle argument](LARGE_HEIGHT.md#41-clean-single-rectangles)
works with the six nonanchor slots as well. Two surviving
rectangles with different polynomial sets have a singleton.
For a fixed rectangle at most six partners have the same set,
since the $s$ polynomial at the partner's opposite corner
determines both coordinates. Thus for any fixed list of $m$
distinct corners the unnormalized sum has second moment
$O(m+K^{-2}m^2)$. This proves the first assertion of (4).

Fix a private row $X$. I claim
$$
                  \mathbb E (P^j_{X*})^4\ll K^2.                \tag{5}
$$
In a surviving quadruple, nominate the $s$ polynomial at
$(X,Y)$ in each of the four factors. It cannot match a slot
at the common cell $(X,y)$ of the row, since that slot occurs
in its own rectangle already. To avoid a singleton it must
match a slot in another factor with variable column $Y'$.
Each possible match fixes $Y'$ from $Y$ and conversely, by
the linear coefficient of $\tau$. Draw one such edge per
factor. Every connected component has at least two vertices,
including when column values repeat. The boundedly many edge
patterns therefore give $O(K^2)$ choices in all, by fixing
one value per component. The other $O(K^4)$ terms each have
mean $O(K^{-2})$. This proves (5). For columns use the
coefficient of $\tau^2$ instead.

Now $R_j^2\le K^{-4}(K-1)\sum_X (P^j_{X*})^4$, and similarly
for $C_j$. Since $D_j$ is bounded pointwise this proves the
second assertion of (4), and (2) gives $\mathbb E O^2\ll1$.

### 2.3. Cross collisions

As in the [cross-collision count](LARGE_HEIGHT.md#42-removing-extra-overlaps-and-cross-collisions),
a polynomial identity between different scalar values imposes
both a row and a column equation. Neither can have both its
coordinates fixed to the anchor. There are $O(K^2)$ such
shapes, contributing $O(1)$ pointwise to $C_*$. Identical
forms at distinct cells cannot collide on an admissible grid.
For every other collision the normalized absolute sum has mean
$O(K^{-2} K^4/p)=O(K^{-2})$ and supremum $O(K^2)$. Their
product bounds its second moment. This proves the remaining
assertions of (4), since $|W|\le16$.

## 3. Where the private energies are correlated

Let $\Psi$ be a fixed polynomial of $(g_s(z),g_t(z),g_r(z))$,
with $m_\Psi$ its mean under three independent Haar traces.
By Section 2.1,
$$
 \mathbb E\Psi=m_\Psi+O_\Psi(K^{-2}),\qquad
 \mathbb E W^{2h}=\mathrm{Cat}_{2h}\mathrm{Cat}_h^2+O_h(K^{-2}).
                                                                    \tag{6}
$$
In particular $\mathbb E W^2=2+O(K^{-2})$. All expectations
of polynomials here include the grid indicator. Put $n=K-1$.
For $j,k\in\{t,r\}$ set $v_{jj}=3$ and $v_{tr}=v_{rt}=1$.
Then
$$
\begin{aligned}
 \mathbb E[\Psi D_j]&=\frac{n^2}{K^2}m_\Psi+O_\Psi(K^{-2}),\\
 \mathbb E[\Psi R_j],\ \mathbb E[\Psi C_j]
      &=m_\Psi+O_\Psi(K^{-1}),\\
 \mathbb E[\Psi(D_j-1)(D_k-1)]
      &=\frac{2n^2(n-1)}{K^4}\,v_{jk}m_\Psi+O_\Psi(K^{-2}).
\end{aligned}                                                       \tag{7}
$$
In particular the covariance matrix of $(D_t,D_r)$ is
$$
                 \boxed{\frac1K
                     \begin{pmatrix}6&2\\2&6\end{pmatrix}
                      +O(K^{-2}).}                                \tag{8}
$$
For $\Psi\ge0$, $m_\Psi>0$, normalization by $\mathbb E\Psi$
gives the same leading matrix under that weight. Thus even
under $W^2$ weighting the correlation tends to $1/3$. This
says nothing directly about conditioning on $|A|$.

### 3.1. Counting the shared sides

Write $V_j(a)=g_s(a)^2g_j(a)^2$. In the independent trace
calculation each cell has $\mathbb E V_j=1$,
$\mathbb E V_j^2=4$ and $\mathbb E V_t V_r=2$. The last
expectation comes from the fourth moment of $g_s$ and two
second moments. Thus the covariance at a common cell is
precisely $v_{jk}$.

Here is the error count for passing to this calculation.
A polynomial identity between slots of different forms
requires proportional row coordinates and proportional
column coordinates with the same prescribed ratio unequal
to 1. In a single corner it is impossible if either coordinate
is shared. Otherwise it determines $X,Y$, giving $O(1)$
exceptions among $n^2$ corners, even including the three
anchor slots. For two corners it costs $O(K^2)$ exceptions
among $n^4$ ordered pairs, since a row and a column variable
are determined. All same-form identities at equal cells
are retained. Each other term has the error from Section 2.1,
uniformly including the extra masks. These errors cost
$O_\Psi(K^{-2})$ after averaging.

In the resulting calculation $(P^j_{XY})^2$ is the product
of $V_j$ at three cells. This proves the first line of (7).
Pairs of distinct private corners in the same row or column
share exactly one of those cells. There are $2n^2(n-1)$
ordered pairs of this kind. Other distinct pairs share none.
Identical corners number only $n^2$, hence cost $O(K^{-2})$
in the normalized second moment. Centering at 1 instead of
$n^2/K^2$ changes the centered product mean by $O_\Psi(K^{-2})$.
This proves the last line of (7).

The identical corners matter at small $K$. With independent
Haar traces per scalar and cell and **all** corners retained,
the exact model covariance is
$$
 \frac{n^2}{K^4}\Big(2(n-1)v_{jk}+(1+v_{jk})^3-1\Big).             \tag{9}
$$
Thus the model correlation is $(2(n-1)+7)/(6(n-1)+63)$.
The diagonal contributes 63 to the variance coefficient and
only 7 to the cross coefficient. Formula (9) is a finite
comparison. The arithmetic error in (7) is of the same order
as the diagonal term.

### 3.2. Locating the fluctuations on two lines

A more explicit version uses only the sides through $z$. Set
$$
 S_j=1+K^{-1}\sum_{a\in B_z}(V_j(a)-1),\qquad
 B_z=\{(x,Y):Y\ne y\}\cup\{(X,y):X\ne x\}
$$
with coordinates in $I$ and $S_j=0$ off admissible grids.
Then
$$
                  \mathbb E(D_j-S_j)^2\ll K^{-2}.                \tag{10}
$$
Indeed, the same count gives
$$
\begin{aligned}
 \mathbb E (S_j-1)(S_k-1)&=2n v_{jk}/K^2+O(K^{-2}),\\
 \mathbb E (D_j-1)(S_k-1)&=2n^2 v_{jk}/K^3+O(K^{-2}).
\end{aligned}
$$
There are $2n$ choices of a common side cell in the first
line and two choices per corner in the second. Different-form
identities cost $O(1)$ exceptional side pairs or $O(K)$
exceptional corner and side pairs by the same two coordinate
equations. The excluded grids themselves cost $O(K^{-2})$.
Subtract twice the mixed line from the sum of the two square
estimates. The terms of order $1/K$ cancel. Thus the sides
account for the entire leading variance of $D_j$.

### 3.3. Row and column means

For $\mathbb E[\Psi R_j]$ the diagonal is already known.
For a row $X$ and distinct $Y,Y'$, nominate $s$ at $(X,Y)$.
Unless $sX$ equals one of $sx,jx,kx$ with $k$ the third
scalar, this polynomial is a singleton, even including
the anchor traces. At row $X$ the other $s$ cells have
different columns, and $jX\ne sX$. The $O(K^3)$ off-diagonal
terms in these ordinary rows cost $O_\Psi(K^{-1})$ in total.
There are $O(1)$ exceptional rows. The row second moment
from Section 2.2 bounds their full weighted squares by
$O_\Psi(K)$ each before normalization. Their diagonals
obey the same bound. The column calculation interchanges
the two polynomial coefficients. This proves (7).

One consequence is $\mathbb E Q_j^2\ll1$. Where $D_j\ge1/2$
use $Q_j^2\le2U_j^2$. The complement has probability
$O(K^{-1})$ by (7), and there $Q_j^2\le K-1$ suffices.

## 4. A tail estimate for individual anchors

Call the event $Q_t>L,\ Q_r>L$ **joint** and its complement
$B_L$, for $L\ge1$. With $T>0$ we have
$$
\begin{aligned}
 \mathbb E[|A|^{4/3}\mathbf1_{B_L}]&\ll L^{4/3},\\
 \Pr(|A|>T,\ B_L)&\ll (L/T)^{4/3},\\
 \mathbb E[|A|\mathbf1_{|A|>T,\ B_L}]&\ll L^{4/3}T^{-1/3}.
\end{aligned}                                                       \tag{11}
$$
Indeed on $B_L$,
$$
 |A|\le 16L(\sqrt{H_t}|U_r|+\sqrt{H_r}|U_t|)
                       + |A-WU_tU_r|.
$$
The products are bounded in $L^{4/3}$ by Hölder with exponents
4 and 2, using (4). The other lines follow by truncation.
The same estimates hold on the union of $B_L$ with the event
$$
                |A|\le L |W| (|O|+|C_*|),                        \tag{12}
$$
since the right hand side has second moment $O(L^2)$.
Write $B_L^+$ for this union. Also
$\mathbb E[|A|\mathbf1_{|W|\le\eta}]\ll\eta$ by (2) and (4).

Take
$$
 \theta=1/144,\qquad L=K^\theta,\qquad R=K^{8\theta}=K^{1/18}.
$$
At $T=R$ the last two lines of (11) give $O(K^{-7/108})$
in probability and $O(K^{-1/108})$ in first absolute moment
on $B_L^+$. Outside it the two sums reinforce, and the total
absolute correction is less than $K^{-\theta}|A|$. In
particular $A$ and $W U_t U_r$ have the same sign. The full
tail still has only the general bound $\Pr(|A|>T)\ll1/T$.
A small probability alone gives no control of its weighted
contribution to the signed sum.

## 5. Returning to the signed sum

Use the [original height test](LARGE_HEIGHT.md#1-the-sum-and-the-cutoff).
For a nontrivial cube root $\zeta$ in $G$ put
$$
 F(g)=\frac{h(\zeta g)+h(\zeta^2 g)-2h(g)}3,\qquad
 h(g)=\mathbf1_{K<\mathfrak h(g)\le\lfloor\sqrt p/2\rfloor},
$$
where $\mathfrak h(g)$ is the least maximum of absolute
numerator and positive denominator representing $g\bmod p$.
Set $F(0)=F(\infty)=0$. Write $\ell_b$ for the integer
obtained by clearing a fixed denominator in $s(b)$, and
$M(\tau)=(y'-\tau x')/(y-\tau x)$. Use **one** common sample
$\omega=(\gamma,\tau)$ for $i=(b,z)$ and $i'=(b',z')$.
Say large if $|A|>R$. Let
$$
                  Z=K^{17/90},\qquad \eta=K^{-9\theta}.
$$
Retain the following event $\mathcal E$.

1. Require $|A_i A_{i'}|>Z$.
2. If both anchors are large, impose no further condition.
3. Otherwise, at the unique large anchor require
   $$
       (B_L^+)^c,\qquad |W|>\eta,\qquad
       \eta\le |U_t|/|U_r|\le\eta^{-1}.                           \tag{13}
   $$

There must be a large anchor since $R^2<Z$. Then
$$
 \boxed{\Delta(F)=K^{-12}
 \sum_{i,i':\,xy'\ne x'y}
 \mathbb E_\omega\!\left[
  A_i A_{i'} F\big((\ell_{b'}/\ell_b) M(\tau)\big)
  \mathbf1_{\mathcal E}\right]+O(K^{-1/144+o(1)}).}              \tag{14}
$$
In particular the remaining pairs have
$\max(|A_i|,|A_{i'}|)>K^{17/180}$, an event of probability
$O(K^{-17/180})$ for each prescribed pair. In the case of
one large anchor its magnitude exceeds $Z/R=K^{2/15}$.
By (12)–(13) and $|W|\le16$ this forces
$$
             \min(|U_t|,|U_r|)\gg K^{(2/15-1/16)/2}
                                  =K^{17/480}.                 \tag{15}
$$
The powers quantify an asymptotic restriction. At small $K$
the constants and the slow growth of $L$ matter.

### 5.1. A weighted matrix estimate

Start from [equation (17)](LARGE_HEIGHT.md#51-a-direct-consequence-before-squaring),
which already removes parallel cells and the case of two
small anchors at cost $O(K^{-1/18+o(1)})$. The weight $K^{-12}$
in (14) comes from replacing each $a$ there by $A/K^2$.
Put $N=K^2$. For a fixed nonparallel cell pair the same
section gives
$$
 P_{\ell m}=F((m/\ell)M(\tau)),\qquad q=\|P\|_{\rm op}/N,\qquad
                  \mathbb E q^4\ll K^{-1/2+o(1)}.               \tag{16}
$$
There are $O(N)$ possible scalars and $O(N)$ vector lifts
of each scalar. For arbitrary local weights $B_{bz}$ put
$$
 G_z(\ell)=N^{-1}\sum_{b:\ell_b=\ell} B_{bz},\qquad
 h_z=\left(N^{-1}\sum_\ell |G_z(\ell)|^2\right)^{1/2}.
$$
Then the magnitude of
$K^{-8}\sum_{b,b'} B_{bz} B'_{b'z'} P_{\ell_b,\ell_{b'}}$
is at most $q h_z h'_{z'}$, by the operator norm. For every
fixed $a\ge2$,
$$
            \mathbb E h_z^a \ll_a \sup_b\mathbb E |B_{bz}|^a      \tag{17}
$$
by the two finite power mean inequalities, padding missing
entries by zeros. These estimates allow sample-dependent
weights and complex phases. Finally sum over the cell pairs
with weight $K^{-4}$. No independence between anchors or
between $q$ and the weights is required.

### 5.2. One large anchor

With the second anchor small, first remove terms with the
large anchor in $B_L^+$. Split its magnitude at $T_0=K^{31\theta}$.
Up to $T_0$, the restricted weights have second moment
$\ll T_0^{2/3}L^{4/3}$ by (11)–(12). The small weights have
fourth moment $\ll R^3$ since $\mathbb E|A|\ll1$. Hölder
with exponents $4,2,4$ in (16)–(17) gives the bound
$$
 K^{-1/8+o(1)}T_0^{1/3}L^{2/3}R^{3/4}=K^{-\theta+o(1)}.
$$
Above $T_0$, absolute values cost
$O(R L^{4/3}T_0^{-1/3})=O(K^{-\theta})$.
A common multiplier of magnitude at most $\eta$ costs
$O(R\eta)=O(K^{-\theta})$ by Section 4. On the remaining
large anchors $|A|\ll |U_t U_r|$ for sufficiently large $K$.
Where the ratio in (13) fails,
$|U_t U_r|\le\eta(U_t^2+U_r^2)$. This costs the same by (4).
Interchanging the anchors covers the reverse order.

### 5.3. A sharp product cutoff

It remains to remove $|A_i A_{i'}|\le Z$ on each of the
surviving sets from Section 5.2 and on the two-large set.
Before the product test each is given by separate conditions
on the two anchors. In fact the estimate below works with
any such local restrictions.

Discard magnitudes $\le K^{-4}$ at cost $O(K^{-2})$ by the
pointwise bound $|A|\ll K^2$. Divide both remaining magnitudes
into dyadic intervals with upper ends $T,V$. Only $TV\le4Z$
can contribute. For a full pair of intervals the first
absolute moment gives $\mathbb E |B|^{8/3}\ll T^{5/3}$ and
similarly for $V$. Thus (16)–(17) with Hölder exponents
$4,8/3,8/3$ give
$$
       K^{-1/8+o(1)} (TV)^{5/8}\ll K^{-1/144+o(1)}.             \tag{18}
$$

The boundary of the product test needs care since the terms
are signed. Fix the sample and the cell pair. Sort the $m_0$
column vectors by increasing magnitude of their anchor.
In each row the product test accepts a prefix of length
$j_b$. For a column of rank $k=1,\ldots,m_0$ it is the
indicator of $j_b-k\in[0,m_0]$ modulo $2m_0+1$. Expand that
interval in normalized cyclic Fourier coefficients. Their
absolute sum is $O(\log(2+m_0))$ by the geometric series
bound $O(1/\min(a,2m_0+1-a))$ for frequency $a\ne0$.
Each character separates into a row phase and a column
phase. The two norms in Section 5.1 can be bounded using
the same absolute weights for every phase. This proves (18)
also for the sharp cutoff up to a logarithm. There are
$O(\log^2 K)$ pairs of intervals and $m_0=O(K^4)$. Absorbing
the logarithms proves (14).

## 6. What the finite distribution shows

The [calculation](checks/anchor_tails.py) uses the complete
inner-box samples $1\le m,n\le\lfloor K^2/8\rfloor$ with
$(m,n)=1$, $(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and the
original denominator and sign weights. The
[distribution](checks/anchor_tails_distribution.csv) averages
uniformly over active vectors and all cells, with the original
law of the sample. Evaluations count admissible directions
and distinct scales after merging equal values, times vectors
and cells. They have unequal weights. Excluded grids still
contribute their mass at zero.

| $K$ | $p$ | Vectors | Evaluations | $\Pr(\lvert A\rvert>R)$ | Share of first absolute moment | Share of second moment | Joint among large |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 7 | 1,346,800 | 2.0365% | 47.42% | 92.22% | 13.73% |
| 6 | 1297 | 11 | 9,789,120 | 3.2115% | 52.51% | 93.39% | 14.73% |
| 8 | 4099 | 41 | 356,150,272 | 4.7077% | 57.01% | 94.14% | 16.30% |

The large event here is exactly that of the previous note,
$\lvert A\rvert>R$. Joint means just $Q_t,Q_r>L$. The
increasing frequencies in these three samples illustrate
how far the finite cutoffs are from a useful asymptotic
probability bound.

### 6.1. Energy and reinforcement

The model column uses (9) for $D_t,D_r$. The last column uses the sides alone.

| $K$ | $K\,\mathrm{Var}(D_t)$ | $K\,\mathrm{Var}(D_r)$ | $K\,\mathrm{Cov}(D_t,D_r)$ | Correlation | Model correlation | Correlation of $S_t,S_r$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 8.913 | 8.926 | 1.388 | 0.156 | 0.160 | 0.351 |
| 6 | 8.868 | 8.911 | 1.707 | 0.192 | 0.172 | 0.377 |
| 8 | 9.078 | 9.158 | 1.859 | 0.204 | 0.192 | 0.361 |
| Limit from (7)–(10) | 6 | 6 | 2 | 1/3 | 1/3 | 1/3 |

At $K=8$ the following rows condition on progressively more
extreme events. The share of the second moment is relative
to the whole sample. The other three statistics on the right
are conditional. A sign reversal means $A W U_t U_r<0$.

| Event | Probability | Share of second moment | Mean $W^2$ | Joint | Sign reversal |
| --- | ---: | ---: | ---: | ---: | ---: |
| All | 1 | 100% | 1.95 | 5.87% | 26.76% |
| $\lvert A\rvert>1$ | 0.053518 | 95.04% | 13.37 | 15.82% | 14.78% |
| $\lvert A\rvert>4$ | 0.007738 | 72.48% | 23.98 | 23.34% | 10.09% |
| $\lvert A\rvert>8$ | 0.001964 | 50.51% | 31.84 | 28.89% | 7.64% |
| $\lvert A\rvert>16$ | 0.000349 | 26.90% | 41.68 | 36.02% | 5.30% |
| $\lvert A\rvert>32$ | 0.00003869 | 9.63% | 53.36 | 45.06% | 3.31% |
| $\lvert A\rvert>64$ | 0.00000230 | 1.99% | 65.19 | 57.68% | 2.04% |

At the last threshold every retained sample has $|W|>1$.
The mean of $(D_t+D_r)/2$ rises from 0.740 overall to 6.274
there. The common traces, private energy and joint reinforcement
are all elevated. This selection also changes dependence.
For example, conditional on $|A|>8$ the correlation of the
two $D$ values is only 0.008. The unconditional $1/3$ law
cannot be substituted inside the tail.

At the original cutoff $R$, sign reversals occur in 17.22%
of the large nonjoint cases and only 0.0168% of the large
joint cases at $K=8$. Even in the latter group the correction
has magnitude at least $|A|/2$ about 51% of the time. This
distinction between sign and size matters for a signed estimate.

### 6.2. The signed contribution

The [ordered pairs](checks/anchor_tails_pairs.csv) use the
same sample at the two anchors and all nonparallel cell pairs.
The table reports $256\cdot10^9$ times the signed sum with
the $K^{-12}$ normalization of (14). The two middle columns
combine both orders of one large and one small anchor.
These are raw splits at $R,L$ **before** the further tests
in (12)–(14).

| $K$ | Both small | One large, nonjoint | One large, joint | Both large | Total |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | −11.574951 | −2.237952 | 93.550338 | −1545.722502 | −1465.985066 |
| 6 | 1.126922 | 5.808684 | 10.285410 | 102.323382 | 119.544398 |
| 8 | −0.002601 | −3.537609 | −1.478865 | 6.069245 | 1.050170 |

The full $K=8$ sample has a positive two-large part and a
negative one-large part of comparable size. The earlier
[one-vector calculation](LARGE_HEIGHT.md#62-two-further-checks)
used only $(1,1)$ at $K=8$. Every total here agrees with
the previous [determinant computation](checks/partial_triples_by_det.csv).
No rate of decay follows from these three rows.

### 6.3. Reproduction and scope

Run from this directory. The script emits the distribution
on standard output and the ordered pairs on standard error.
An optional integer argument limits the maximum $K$.
For parallel runs use one BLAS thread per worker.

```text
python -B checks/anchor_tails.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

In the distribution CSV the first three rows per $K$ form
one partition. The other eight form a second partition with
upper ends $1,2,4,8,16,32,64,\infty$. Each statistic is an
**unconditional** mean of the quantity multiplied by the
event indicator. Divide by the probability for conditional means.
`abs_main`, `abs_overlaps` and `abs_cross` include $|W|$.
`mean_strip_energy` averages $R_j,C_j,D_j$ over both forms.
`big_correction` requires $A\ne0$ and $|A-WU_tU_r|\ge |A|/2$.
The last two columns give squared errors in (10).

The [tests](checks/test_anchor_tails.py) enumerate input sets
directly, compare with the earlier summation, test cutoff
boundaries, verify the two partitions and the signed totals,
and regenerate the $K=5$ tables. The
[Lean module](BitstringSieve/MixedAnchorTails.lean) proves
the shared-side count and covariance cancellation algebra,
overlap identity, strip inequalities, selected-row estimate,
disjoint lower bound, sign and error criteria, moment
truncation and exponent checks. The geometric input, arithmetic
moment and tail bounds, operator estimates and asymptotic
conclusions are outside Lean.

## 7. Two large anchors on the same sample

We can remove one part of the two-large case as well.
At a fixed sample put
$$
 B_z=K^{-4}\sum_b |A_{bz}|\mathbf1_{|A_{bz}|>R},\qquad
 E_z=K^{-4}\sum_b |A_{bz}|\mathbf1_{|A_{bz}|>R,\ (12)}.
$$
Here $E_z$ retains only large anchors for which the absolute
overlap and collision bound in (12) is substantial. For a
relation $\mathcal R$ of cell pairs with at most $d_0$
partners in either order per cell we have
$$
 \boxed{K^{-4}\mathbb E\sum_{(z,z')\in\mathcal R} E_z B_{z'}
                \ll \frac{d_0}{K^2} L K^{17/24}.}                 \tag{19}
$$
In particular all pairs with a common row or column cost
$O(K^{-41/144})$ here, even with no upper bound imposed on
the second anchor. This applies also to the subset retained
in (14), by positivity and $|F|\le1$.

Indeed, (4) and (12) give $\mathbb E E_z^2\ll L^2$ by
Cauchy over the $O(K^4)$ vectors. The
[averaged second moment](DIRECTION_LAGS.md#21-a-first-absolute-moment)
gives
$$
 K^{-2}\sum_z\mathbb E B_z^2
   \ll K^{-6}\mathbb E \sum_{b,z}|A_{bz}|^2
   = K^{-2}\mathbb E \sum_{b,z}|a_{bz}|^2
   \ll K^{17/12}.
$$
Apply Cauchy over the sample and the edges of $\mathcal R$,
using the degree bound on the two square sums. This proves
(19). One may even choose the relation after seeing the
sample provided the degrees are bounded pointwise.

### 7.1. Next question

For the part of (14) with two large anchors and a failure of
the relative correction test, the next target is
$$
 K^{-4}\sum_{\substack{xy'\ne x'y\\x\ne x',\ y\ne y'}}
                         \mathbb E E_z B_{z'}=o(1).
$$
The degree estimate loses its saving on this dense set.
The anchors now have different rows and different columns,
but their sides still meet at $(x,y')$ and $(x',y)$. It
would be useful to isolate the traces at those two cells
and see how much of the dependence remains after removing
them from the private sums. The target uses absolute values
and is sufficient for this part. The signed test could still
give cancellation if that stronger estimate fails.

The [crossing calculation](CROSSING_CELLS.md) identifies the
effect on the side energies, bounds the signed contribution
of all shape pairs sharing a physical cell, and transfers the
positive target above to sums with both crossings deleted.
