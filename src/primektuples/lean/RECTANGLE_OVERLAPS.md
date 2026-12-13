# How signed rectangle correlations accumulate

The [quartic monodromy study](QUARTIC_MONODROMY.md#comparison-with-gap-two)
separates individual rectangles on a fixed denominator line.
Here we keep the gap fixed and use the average over the lines
as well. The main result is a **uniform weighted second moment**
for rectangles. The new geometric step holds one entire
rectangle fixed. The previous complete second moment counted
exceptional pairs with both rectangles free.

Two consequences concern the original scale $1/K$.

* In the square of the signed mean, pairs sharing a row or a
  column cost $O(K^{-3})$, even with absolute values on the
  products of the two individual sample means. In the mean
  of the square, the **signed** overlap costs $O(K^{-5/2})$.
  Both are smaller than the target scale $K^{-2}$.
* Keep each row and column independently with probability $L/K$
  and correct for the retention probability of a rectangle.
  After taking the arithmetic mean, **any $L\to\infty$** preserves
  the answer to root mean square error $o(1/K)$. Before the
  arithmetic mean the exact threshold for this accuracy is
  $L/\sqrt K\to\infty$.

The two squares have different meanings. Keeping them separate
matters for using either estimate. **The contribution from
disjoint pairs at gap two is open.** So is the long signed
tail in the prime-tuple problem.

## 1. Notation and results

Use the [fixed-gap sample](GAP_AVERAGES.md#1-statements),
with $p\asymp K^4$ prime, $I=[K,2K)\cap\mathbb Z$, $J=K^2$,
$M=1080$. Let $\mathbb E_h$ average uniformly over the $N$
ordered triples
$$
 J<d,e\le2J,\quad (de,Mp)=(d,e)=1,\qquad
 1\le j\le J,\quad (j,pde)=1,\qquad
 (u,v)=\frac{hj}{M(de)^2}(-e,d)\pmod p .
$$
Here $h\ne0\bmod p$ is fixed, including $h=2$. Recall
$N\asymp K^6$ and each unit pair occurs $O(1)$ times. Use
$$
 f(s)=p^{-1/2}\sum_{a\bmod p}^*e_p(a+s/a),
 \qquad A_{xy}=f(ux+vy).
$$
A rectangle $R=(X,Y)$ is a pair of **unordered two-element
subsets** of $I$. Treat rows and columns as separate labels
even if their integers agree. Set
$$
 B_R=\prod_{x\in X,\ y\in Y} A_{xy},\qquad C_R=\mathbb E_h B_R,
 \qquad w=4/K^4,\qquad D=w\sum_R B_R,\qquad S_h=w\sum_R C_R.
$$
Thus $D=T_{\rm dist}$ with the original ordered normalization.
Let $T=K^{-4}\|AA^{\mathsf T}\|_F^2$ include repeats, with
$\|\cdot\|_F$ the unnormalized Frobenius norm. We use the
[earlier bounds](RECIPROCAL_SECTIONS.md#62-prime-moduli-and-a-leading-term)
$$
       \mathbb E_h T^2\ll K^{-2},\qquad
       \mathbb E_h T\ll K^{-1},\qquad |A_{xy}|\le2 .           \tag{1}
$$

### 1.1 Arbitrary rectangle weights

**Theorem 1.** For arbitrary real coefficients $a_R$,
$$
 \boxed{p^{-2}\sum_{u,v\bmod p}^*
      \left|\sum_R a_R B_R(u,v)\right|^2
               \ll \sum_R a_R^2.}                             \tag{2}
$$
In particular, for arbitrary real weights $b_z$ on sample
triples $z$,
$$
 \boxed{\sum_R |\mathbb E_h b_z B_R|^2
                  \ll K^2\,\mathbb E_h |b_z|^2.}               \tag{3}
$$
Indeed the mean square of the linear combination in (2) over
the sample is bounded by $O(p^2/N)$ times its complete mean
square. Cauchy against $b$ followed by duality gives (3).
The constants are uniform in $h$. Neither a sampling
independence assumption nor a change of gap is needed.

For $b=1$ the root mean square of $C_R$ over rectangles is
$O(1/K)$. In particular for **any** family $\mathcal F$ of
$m$ rectangles,
$$
 \boxed{w\sum_{R\in\mathcal F}|C_R|\ll\sqrt m/K^3,\qquad
   \mathbb E_h\left|w\sum_{R\in\mathcal F} a_R B_R\right|^2
       \ll m/K^6\quad (|a_R|\le1).}                           \tag{4}
$$
The first even permits choosing $\mathcal F$ from the signed
means themselves. In the second the weights and family must
be common to all triples. Thus every $o(K^4)$ family can be
removed at cost $o(1/K)$ with the original normalization.
For example all rectangles meeting any prescribed $m_0$ rows
or columns cost $O(K^{-1}\sqrt{m_0/K})$.

An equivalent way to state the obstruction is that if
$|S_h|\ge c/K$ for fixed $c>0$, then $\gg_c K^4$ rectangles
of its sign have $|C_R|\asymp_c 1/K$. Indeed values below
$\eta/K$ cost $O(\eta/K)$ in the normalization of (4), and those
above $B/K$ cost $O(1/(BK))$ by (3). On the remaining range
keep the sign of the sum.

### 1.2 What an overlap can contribute

Write $R\sim R'$ if the two rectangles share **at least one**
row or at least one column, including equality. Write
$R\perp R'$ if neither happens. Then
$$
 \begin{aligned}
 w^2\sum_{R\sim R'} |C_RC_{R'}| &\ll K^{-3},\\
 w^2\,\mathbb E_h\left|\sum_{R\sim R'} B_R B_{R'}\right|
                                  &\ll K^{-5/2}.               \tag{5}
 \end{aligned}
$$
Pairs of rectangles are ordered in both sums. For the first
estimate each rectangle has $O(K^3)$ neighbors. Use
$2|C_RC_{R'}|\le C_R^2+C_{R'}^2$ and (3). More generally
**any** symmetric relation of maximum degree $\Delta$
costs $O(\Delta/K^6)$ there. Thus even a row or column of one
rectangle within distance $o(K)$ of one of the other rectangle
can be excluded at cost $o(K^{-2})$ in that square.
Without a degree bound, Cauchy gives
$$
 w^2\sum_{(R,R')\in E}|C_R C_{R'}|
 \le w^2\sqrt{|E|}\sum_R C_R^2
 \ll \sqrt{|E|}/K^6 .
$$
Thus any $o(K^8)$ exceptional pairs can be discarded in
the square of the mean. For example, coincidences among
the eight directions, including internal ones, impose at
least one nontrivial determinant equation on the eight row
and column positions. There are $O(K^7)$ such pairs by
fixing seven positions, so the cost is $O(K^{-5/2})$.

The second estimate in (5) sums the products before taking
the absolute value. Section 3 proves it.

In particular the two disjoint sums satisfy
$$
 \begin{aligned}
 S_h^2 &= w^2\sum_{R\perp R'} C_R C_{R'}+O(K^{-3}),\\
 \mathbb E_h D^2 &= w^2\,\mathbb E_h\sum_{R\perp R'} B_R B_{R'}
                         +O(K^{-5/2}).                         \tag{6}
 \end{aligned}
$$
The first is equivalent to the original target when asking
whether the disjoint sum with its prefactor is $o(K^{-2})$.
The corresponding second estimate would be stronger. In
particular, cancellation between two independently sampled
triples is allowed in the first.

A useful refinement follows by taking
$b_z=\operatorname{sgn}D(z)$ in (3). The first line of (6)
then holds for $(\mathbb E_h|D|)^2$ with $C_R$ replaced by
$\mathbb E_h b_z B_R$. This uses the **same** sign for all
rectangles at a given triple.

## 2. A complete Gram bound with one rectangle fixed

Let
$$
       G_{RR'}=p^{-2}\sum_{u,v\bmod p}^* B_R(u,v)B_{R'}(u,v).
$$
A corner vector is $(x,y)$, and its direction is $[x:y]$.
Divide the rectangles into two families, $\mathcal G$ with
four different directions and $\mathcal P$ with a proportional
pair. In the latter the pair is a diagonal and is unique.
Indeed two such pairs would require opposite row values and
opposite column values, impossible for our positive interval
when $p>4K$.

**Fixed-rectangle lemma.** For either family $\mathcal H$,
$$
          \sup_{R\in\mathcal H}\sum_{R'\in\mathcal H}|G_{RR'}|
                                      \ll 1.                  \tag{7}
$$
This suffices for (2). Apply the symmetric row-sum bound
to each family separately, using $2|a_Ra_{R'}|\le a_R^2+a_{R'}^2$.
The squared norm of the sum of the two resulting functions is
at most twice the sum of their squared norms. This avoids
requiring an absolute row bound between the two families.

### 2.1 Correlation inputs and counting rule

The diagonal is bounded. For different rectangles we always
have $G_{RR'}=O(p^{-1/2})$. Some corner vector occurs once.
Slice by lines in a direction nonorthogonal to all eight
vectors. Off the central line the distinct vectors give
distinct nonconstant affine maps. Use [Fouvry, Kowalski and
Michel, Corollary 1.6](https://arxiv.org/pdf/1405.2293#page=6)
as in [the complete correlation argument](RECIPROCAL_SECTIONS.md#6-the-complete-moment).
The central line and the two axes cost $O(1/p)$.

For the stronger $G_{RR'}=O(1/p)$ use the
[reciprocal-section criterion](RECIPROCAL_SECTIONS.md#3-why-ordinary-double-points-are-allowed).
Here are its precise conditions in this application, writing
$L_i=(a_i,b_i)$ for the eight corner vectors.

1. For a boundary point with zero coordinates indexed by $T_0$,
   the columns there either span the plane or lie in one
   direction. A singleton zero set is impossible. In our use,
   each direction occurs at most twice, so the rank-one case
   is a pair. With $i_0$ in that pair, require that no signed
   sum of $\sqrt{\det(L_{i_0},L_i)}$ over the six remaining
   indices vanishes.
2. On the finite cover choosing nonzero square roots
   $r_i^2=a_i+t b_i$ put $F(t)=\sum_i r_i$. Require that
   there be only finitely many solutions of $F=F_t=0$,
   all with $F_{tt}\ne0$. At infinity use the interchanged
   chart and its origin.

The argument for [the boundary](RECIPROCAL_SECTIONS.md#4-checking-the-boundary)
is local at the zero set. In particular it works with two
different duplicated directions if the rank-one test holds
at each pair. A zero set containing both pairs has rank two.
In that case the coordinate change and [smooth base change](https://stacks.math.columbia.edu/tag/0EYU)
are unchanged. For the torus the criterion is the
[projective Hessian test](RECIPROCAL_SECTIONS.md#51-a-one-variable-test).
It leaves only ordinary nodes, whose top correction cancels
in the point count. These inputs are the geometric arguments
of the earlier note.

We will allow $O(K^2)$ exceptional partners **for each fixed**
$R$ within its family. Then the row sum is
$O(1+K^2/\sqrt p+K^4/p)=O(1)$. All dimension counts below
are over the algebraic closure, in the four coordinates of
the **second** rectangle, keeping the first fixed. A locus of
bounded complexity and dimension at most two contributes
$O(K^2)$ points in $I^4$ by successive projection and counting
finite fibres, as in [the earlier counting rule](RECIPROCAL_SECTIONS.md#61-two-forced-positions).
The degrees and numbers of tests and auxiliary variables are
bounded independently of the first rectangle. We can assume
$p>128$ and $p>4K$ throughout.

### 2.2 Boundary with four directions in each rectangle

Take $R,R'\in\mathcal G$. Two distinct cross-direction
coincidences impose at least two conditions. Each equality
has the form $x_i'=\rho y_j'$ for a fixed first direction
$\rho$, and the linear forms are nonproportional unless the
corner and direction both agree. For one equality we must
check the signed sum in condition 1. The other row of $R'$
is free. It occurs in exactly two of the six determinants,
as a linear variable with nonzero coefficient and with two
different simple zeros. Consequently no signed sum vanishes
identically. Near one such zero its radical has an odd power
of a square-root parameter and all other terms have only even
powers. Taking the product over signs gives a nonzero polynomial
on the equality locus. Thus failure forces a second condition.

### 2.3 Boundary with a proportional pair in each rectangle

Now let $R,R'\in\mathcal P$. After permuting the second rows
and columns its four corners have the form
$$
       (a,b),\quad (a,\lambda b),\quad
       (\lambda a,b),\quad (\lambda a,\lambda b).
$$
Here $ab\lambda\ne0$, $\lambda\ne\pm1$. This gives three free
parameters. It suffices to cut the dimension once. Any shared
direction with the fixed first rectangle does this, so exclude
all such coincidences.

For the first proportional pair take its representative
$(x,y)$. Among the determinants from the second rectangle,
$x\lambda b-ya$ has a simple zero in $a$ shared with none
of the others. Indeed the other zeros are $xb/y$ and
$xb/(\lambda y)$. This gives the required nonidentity by
the same parity argument.

For the second proportional pair take $(a,b)$. The four
first-block determinants are constant as $\lambda$ varies.
The other two determinants are $(\lambda-1)ab$ and its
negative. No signed sum of their square roots can be zero
in odd characteristic. Their sum with any signs is a nonzero
multiple of $\sqrt{\lambda-1}$, so cannot cancel a constant
identically. Each failed test therefore leaves dimension at
most two. This explains why two internal proportionalities
can be included without a logarithmic loss.

### 2.4 Torus with a fixed first rectangle

After the exclusions above at least one of the eight directions
occurs just once. The product of $F$ over the choices of signs
is a polynomial in $t$ of degree at most 128, nonzero by the
simple zero of a singleton radicand. Hence only boundedly many
critical points arise. We bound the locus where
$$
                         F=F_t=F_{tt}=0 .                     \tag{8}
$$

First take $t\ne0$ finite. Write $S$ for the sum of the four
signed roots in the second block and $R_0$ for the sum of
their reciprocals. Here we may vary the second rectangle
in all four parameters, even when bounding its intersection
with $\mathcal P$.

If $R_0\ne0$, translating both second rows has derivative
$R_0/2$ on $F$. Adding $th$ to both second rows and subtracting
$h$ from both second columns leaves the radicands fixed and
has derivative $-R_0/2$ on $F_t$. Thus the first two equations
have independent differentials on the second block. Stratify
by the order $m\ge3$ of the zero in $t$, at most 128. Then
$F,F_t,\partial_t^{m-1}F$ vanish with independent differentials,
since only the last has nonzero $t$ derivative. This leaves
dimension at most $4+1-3=2$, as required.

Suppose $R_0=0$. At fixed $t$ and fixed nonzero row and
column differences, the second radicands are
$A,A+B,A+C,A+B+C$ with $BC\ne0$. At least one of these has a
simple zero in $A$ unique in the list. The corresponding
reciprocal radical has a pole, so $R_0=0$ leaves dimension at
most three in the four parameters. Also $S\ne0$. If both sums
vanished the polynomial with the four roots would be even,
since its cubic and linear coefficients would vanish. Pairing
opposite roots would force two pairs of equal squares, impossible
for this list.

Now scale all second-block coordinates by $\lambda^2$ and
their signed roots by $\lambda$. This action preserves $R_0=0$
and varies $S$ by the factor $\lambda$. Thus $F=0$ cuts the
dimension to at most two for fixed $t$. Explicitly one may
normalize $S=1$ along every scaling orbit, with the old value
of $S$ as a free nonzero coordinate. The equation $F=0$ fixes
that coordinate.

**The additional cut for a fixed first block** comes from
the second derivative along the translation which preserves
the roots. In this block the contribution to $-4F_{tt}$ is
$$
              \sum_{i\text{ in second block}} b_i^2/r_i^3 .
$$
Replacing $b_i$ by $b_i-h$ and $a_i$ by $a_i+th$ makes it a
quadratic in $h$ with leading coefficient $\sum 1/r_i^3$.
That coefficient is nonzero. Four reciprocals with vanishing
sum and vanishing sum of cubes would pair as opposites by
Newton's identities, again impossible. At fixed roots and
differences the common column translation is a free parameter
for $R_0=F=0$. For instance take the first column as parameter
and recover the two rows from the radicands. One can allow
zero coordinates on this translation line before imposing
the open restrictions. Therefore $F_{tt}=0$ leaves dimension
at most one for fixed $t$. Allowing $t$ to vary gives at most
two. We did not need $F_t=0$ in this case.

### 2.5 The two axes

At $t=0$ the two roots in a row are equal up to sign. If any
row of the second block has like signs, $F=0$ cuts its two
row parameters by one. Then $F_t=0$ is a nonconstant affine
linear equation on the two columns, because reciprocal roots
down a column cannot cancel for different row values.

Otherwise let $u,v$ be the reciprocal roots in its first
column, $\Delta$ the first column minus the second, and $Y$
their sum. The second contributions to $2F_t$ and $-4F_{tt}$
are $(u+v)\Delta$ and $(u^3+v^3)\Delta Y$. The first
coefficient is nonzero so $\Delta$ is fixed by the first
block and the two second rows. If $u^3+v^3\ne0$, the second
equation fixes $Y$ since $\Delta\ne0$. If it vanishes, that
already cuts the row parameters by one. Either way at most
two parameters remain. Interchanging rows and columns treats
the point at infinity. This completes (7) and Theorem 1.

## 3. Shared coordinates at a single coefficient pair

For an array $b_R$ and $0\le r,c\le2$ put
$$
 P_{rc}(b)=w^2\sum_{\substack{|U|=r\\|V|=c}}
               \left(\sum_{X\supseteq U,\ Y\supseteq V}
                                  b_{X,Y}\right)^2 .
$$
The empty sets are allowed. If $k(R,R')$ counts common row
labels plus common column labels, the binomial theorem gives
$$
 \sum_{r,c} P_{rc}(b)t^{r+c}
       =w^2\sum_{R,R'} b_R b_{R'}(1+t)^{k(R,R')}.             \tag{9}
$$
In the product expansion one selects a subset of the shared
labels. Summing over the rectangles containing it gives the
square on the left. At $t=0$ we get the full square and at
$t=-1$ just the disjoint sum, with $0^0=1$.

Here are the bounds for nonempty choices. The two columns
can have quite different sizes.

| $(r,c)$ up to transposition | $\mathbb E_h P_{rc}(B)$ | $P_{rc}(C)$ |
| --- | ---: | ---: |
| $(1,0)$ | $O(K^{-5/2})$ | $O(K^{-3})$ |
| $(2,0)$ | $O(K^{-3})$ | $O(K^{-4})$ |
| $(1,1)$ | $O(K^{-7/2})$ | $O(K^{-4})$ |
| $(2,1)$ | $O(K^{-4})$ | $O(K^{-5})$ |
| $(2,2)$ | $\asymp K^{-4}$ | $O(K^{-6})$ |

For the last column Cauchy in each incidence sum costs
$O(K^{4-r-c})$, and each rectangle is used at most four times
at a given $(r,c)$. Thus (3) gives
$$
                   P_{rc}(C)\ll K^{-2-r-c}.                  \tag{10}
$$
For the middle column all estimates below are pointwise until
taking the sample mean. Write $G=AA^{\mathsf T}$ in this section,
so $\|G\|_F=K^2\sqrt T$. Put $H_{U,V}=\sum_{X\supseteq U,Y\supseteq V}B_{X,Y}$.

**One row.** Put $q_x=\sum_X G_{xX}^2$, with $X$ here an
individual row index. Then
$$
 2H_{\{x\},\varnothing}=q_x+O(K^2),\qquad \sum_x q_x=K^4 T .
$$
Indeed the square of each row inner product includes the
repeated columns and $q_x$ includes the matching row. Removing
these costs $O(K^2)$ by boundedness. For the row vector $a_x$,
$$
 q_x=a_x A^{\mathsf T}A a_x^{\mathsf T}
    \le \|a_x\|_2^2\|A^{\mathsf T}A\|_F
    \le 4K^3\sqrt T .
$$
Bound the sum of squares by the maximum times the sum. Thus
$P_{10}(B)\ll K^{-1}T^{3/2}+K^{-3}$. Now
$\mathbb E_h T^{3/2}\le(\mathbb E_h T^2)^{3/4}\ll K^{-3/2}$
by (1).

**Two rows.** For $x\ne X$,
$2H_{\{x,X\},\varnothing}=G_{xX}^2+O(K)$. Since
$|G_{xX}|\le4K$, summing fourth powers gives
$P_{20}(B)\ll K^{-2}T+K^{-4}$.

**One row and one column.** Including both possible repetitions
first gives
$$
 H_{\{x\},\{y\}}=A_{xy}(GA)_{xy}+O(K).
$$
Writing $\sigma_i$ for the singular values of $A$ gives
$$
 \|GA\|_F^2=\sum_i\sigma_i^6\le(\sum_i\sigma_i^4)^{3/2}=K^6 T^{3/2}.
$$
Hence $P_{11}(B)\ll K^{-2}T^{3/2}+K^{-4}$.

**Two rows and one column.** Here
$H_{\{x,X\},\{y\}}=A_{xy}A_{Xy}(G_{xX}-A_{xy}A_{Xy})$.
Squaring and summing gives $P_{21}(B)\ll K^{-3}T+K^{-5}$.
Transposition gives the corresponding column bounds without
any symmetry assumption on the gap.

**All four labels.** The upper bound follows from boundedness.
For the lower bound apply the full rectangle statistic to
the entrywise squares of $A$. Two applications of Cauchy
bound it below by $(K^{-2}\sum_{x,y}A_{xy}^2)^4$.
Its repeated part is $O(K^{-1})$. The
[fixed-gap row estimate](GAP_AVERAGES.md#52-from-collisions-to-the-error)
gives $\mathbb E_h K^{-2}\sum A_{xy}^2=1+o(1)$ by averaging
$1+Z(ux,v)$ in $x$. Jensen now yields
$$
   \mathbb E_h P_{22}(B)
    =w\,\mathbb E_h\left(w\sum_R B_R^2\right)
    \ge (4-o(1))K^{-4}.                                      \tag{11}
$$
This completes the table. The second line of (5) follows
from (9) by summing the nonconstant entries of the middle
column. In particular the potentially largest overlap comes
from one shared label. The full overlap equals
$P_{10}(B)+P_{01}(B)$ up to mean absolute error $O(K^{-3})$.

## 4. Random restrictions and the square-root threshold

Independently keep each of the $K$ rows and each of the $K$
columns with probability $\theta=L/K$, $1\le L\le K$.
Use the same random grid $\Omega$ at **every** triple, and set
$$
 D_\Omega=w\theta^{-4}\sum_{R\subseteq\Omega}B_R,\qquad
 S_{h,\Omega}=\mathbb E_h D_\Omega .
$$
The denominator uses expected side length $L$, including
when fewer than two rows survive. Both statistics are unbiased
over $\Omega$. Two rectangles sharing $k$ labels have joint
inclusion probability $\theta^{8-k}$. Thus for
$t=\theta^{-1}-1$ equation (9) gives exactly
$$
 \begin{aligned}
 \mathbb E_\Omega |S_{h,\Omega}-S_h|^2
       &=\sum_{r+c>0}t^{r+c}P_{rc}(C),\\
 \mathbb E_\Omega\mathbb E_h |D_\Omega-D|^2
       &=\sum_{r+c>0}t^{r+c}\mathbb E_h P_{rc}(B).
 \end{aligned}                                                 \tag{12}
$$
All terms on the right are nonnegative. Substituting the
table and $t\le K/L$ yields
$$
 \boxed{\begin{aligned}
 K^2\mathbb E_\Omega |S_{h,\Omega}-S_h|^2 &\ll 1/L,\\
 K^2\mathbb E_\Omega\mathbb E_h |D_\Omega-D|^2
       &\ll x+x^2+x^4,\qquad x=\sqrt K/L .
 \end{aligned}}                                                \tag{13}
$$
The term of degree three costs $O(x^3/\sqrt K)$.
For $L\le K/2$ the second line is also bounded **below**
by a constant times $x^4$, by (11) and $t\ge K/(2L)$.
It follows that the second scaled error tends to zero
if and only if $L/\sqrt K\to\infty$.

The first line has a different implication. For any choice
$L\to\infty$, even $L=\log\log K$, the original signed target
is equivalent to
$$
                       K S_{2,\Omega}\longrightarrow 0
                    \quad\text{in probability over }\Omega.  \tag{14}
$$
Indeed $K(S_{2,\Omega}-S_2)$ tends to zero in mean square and
$S_2$ is deterministic. Typically the retained grid has only
$O(L^4)$ rectangles by concentration of the two side counts.
This is a reduction in the number of rectangles for the signed
question. The individual means must still be estimated to
the **original** precision $o(1/K)$ after averaging on this
smaller grid. The much weaker $o(1/L)$ would not suffice.

## 5. Checks and the next question

The [calculation](checks/rectangle_overlaps.py) computes $C_R$
and both columns of the table using the actual coefficient
multiplicities. At $L=\sqrt K$ the last two columns below
are the second and first scaled errors of (13), respectively.
They are exact mask averages up to floating point rounding,
computed by (12) without Monte Carlo sampling.

| $K$ | $p$ | $S_2$ | $\sum C_R^2/K^2$ | Before arithmetic mean | After arithmetic mean |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 257 | −0.0042560 | 0.0055483 | 1.8513 | 0.0061913 |
| 6 | 1297 | −0.0006424 | 0.0018569 | 2.6522 | 0.0006155 |
| 8 | 4099 | −0.0000022 | 0.0007872 | 3.0203 | 0.0001715 |
| 10 | 10007 | −0.0000819 | 0.0003002 | 3.2106 | 0.0000424 |

The [archive](checks/rectangle_overlaps.csv) also gives the
signed decomposition of $\mathbb E_2 D^2$ into disjoint and
overlapping pairs. In these small examples the overlap can
account for almost the entire observed second moment. The
bound (5) compares it with $K^{-2}$, so it allows this behavior
if the actual second moment is much smaller than $K^{-2}$.
The [tests](checks/test_rectangle_overlaps.py) use direct
enumeration of the $2^8$ grids at $K=4$, all intersection
patterns at $K=5$, the transposed sample, the complete Gram
matrix at $p=257$ and the earlier repeated-coordinate formula.
They also check the independent-sample identity below directly
at $K=3,4$.

[MixedRectangleOverlaps.lean](BitstringSieve/MixedRectangleOverlaps.lean)
checks the cubic obstruction and shift algebra, the symmetric
row-sum and dual inequalities, incidence and mask identities,
and some of the row and exponent estimates. The geometric
argument, counting and asymptotic deductions are outside Lean.
From this directory run

```text
python -B checks/rectangle_overlaps.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

A sufficient target is
$$
                           \sum_R C_R^2=o(K^2).
$$
It suffices for the signed estimate by Cauchy and would even
give $w\sum_R|C_R|=o(1/K)$. The table motivates testing it,
without establishing a rate. Expanding this energy uses two
independent triples on the **same** rectangle. More precisely,
for their two matrices $A,A'$ we have
$$
 w\sum_R C_R^2=\mathbb E_{z,z'} T_{\rm dist}(A\circ A'),
$$
where $\circ$ means entrywise product. The issue is to evaluate the
distinct part for that product below the $K^{-2}$ scale,
retaining the cancellation of its repeated coordinates.
The [two-sample study](PRODUCT_MATRICES.md) evaluates the
triple diagonal, controls pairs satisfying polynomial relations
and proves a maximal estimate for one varying coordinate.
