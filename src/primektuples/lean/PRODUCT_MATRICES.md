# Two independent samples on the same rectangle

The [overlap argument](RECTANGLE_OVERLAPS.md#5-checks-and-the-next-question)
left a question about the sum of the squared signed means of
individual rectangles. This note uses the entrywise product of
two independently sampled Kloosterman matrices. The main new
estimate is a moment bound on a set of **pairs of coefficient
vectors**. The dimension of this set determines the moment to use.

There are three consequences at a fixed gap.

* Pairs of triples with a common arithmetic coordinate contribute
  $O(K^{-9/4})$ in absolute value to the normalized energy.
  Any fixed nontrivial polynomial condition on the four field
  coefficients costs $O(K^{-8/3})$. Both are below the target
  scale $K^{-2}$.
* We get cancellation from varying **any one** of $d,e,j$
  and averaging the resulting squares over the other two
  coordinates and the rectangles. This works even for blocks
  of arbitrarily slowly growing length. Section 3 gives the
  normalization and a maximal inequality.
* For the product matrix the repeated rows and columns give
  $2/K+O(K^{-21/16})$ in mean, with a mean absolute error
  bound. We keep their exact contribution separate throughout.

The remaining problem is cancellation on the unrestricted pairs.
**The fixed-gap asymptotic and the prime-tuple conjecture remain
open.** The proof below uses the stratification theorem of
Fouvry, Kowalski, Michel and Sawin in the version specified
in Section 4.

## 1. The energy and the relation between the two samples

Let $I=[K,2K)\cap\mathbb Z$, $J=K^2$, $p\asymp K^4$ prime
and $h\in\mathbb F_p^\times$, in particular $h=2$. Use
[the arithmetic sample](GAP_AVERAGES.md#1-statements) of
$N\asymp K^6$ ordered triples
$$
 z=(d,e,j),\quad J<d,e\le2J,\quad (de,1080p)=(d,e)=1,\quad
 1\le j\le J,\quad (j,pde)=1.
$$
Write
$$
 s(z)=(u,v)=\frac{hj}{1080(de)^2}(-e,d),\qquad
 A_s(x,y)=f(ux+vy),\qquad
 f(a)=p^{-1/2}\sum_{b\ne0} e_p(b+a/b).
$$
Each coefficient vector has $O(1)$ preimages by the
[direction count](GAP_AVERAGES.md#3-the-overlaps-of-two-gap-samples).
Write $\mathbb E_z$ for the uniform arithmetic mean, keeping
multiplicities. Let $R=(X,Y)$ consist of two unordered pairs of
distinct indices in $I$, one pair on each side. Set
$$
 B_R(s)=\prod_{x\in X,y\in Y} A_s(x,y),\quad
 C_R=\mathbb E_z B_R(s(z)),\quad w=4/K^4,\quad S_h=w\sum_R C_R.
$$
For an arbitrary matrix $A$ write $T(A)=K^{-4}\|AA^{\mathsf T}\|_F^2$,
and remove the terms with a repeated row or a repeated column
to obtain $T_{\rm dist}(A)$ with the same denominator. Write
$\circ$ for entrywise product. Our kernel and its mean are
$$
 \begin{aligned}
 D(s,t)&=T_{\rm dist}(A_s\circ A_t)=w\sum_R B_R(s)B_R(t),\\
 \mathcal E_h&=\mathbb E_{z,z'}D(s(z),s(z'))=w\sum_R C_R^2.
 \end{aligned}                                                 \tag{1}
$$
The second equality uses independent samples. In particular
$|S_h|^2\le w\sum_R C_R^2$ since $w\#\{R\}\le1$.
The [weighted second moment](RECTANGLE_OVERLAPS.md#11-arbitrary-rectangle-weights)
gives $\mathcal E_h\ll K^{-2}$. The goal here is
$\mathcal E_h=o(K^{-2})$, sufficient for $S_h=o(1/K)$.
Individual entries $D(s,t)$ can have either sign.

**Theorem 1 (complete pair moments).** Let $1\le m\le4$ be an
integer. Let $V$ be a constructible set of coefficient pairs
$(s,t)\in(\mathbb G_m^2)^2$ over $\mathbb F_p$ of dimension
at most $m$, defined by a bounded number of polynomial tests
of bounded degree. Uniformly with these bounds fixed,
$$
 \boxed{\displaystyle
 \sum_{\substack{(s,t)\in V(\mathbb F_p)\\s\ne t}}
                      |D(s,t)|^{2m}\ll K^{2m}.}               \tag{2}
$$
The sum is unnormalized. For $m=4$ the diagonal can be
restored since it has $O(p^2)$ bounded terms. For $m=3$
it is essential to separate it in this argument. For instance
the hypersurface of parallel vectors contains the whole
diagonal. The proof in Section 4 also works for the statistic
including repeated indices.

## 2. Which pairs can carry the energy?

The unrestricted eighth moment in (2) and bounded multiplicity
give
$$
               \mathbb E_{z,z'}|D(s(z),s(z'))|^8\ll K^{-4}.
$$
For any event $E$ on the two triples of probability $\rho$,
Hölder gives
$$
        \boxed{\mathbb E_{z,z'}\mathbf1_E |D|
                     \ll K^{-1/2}\rho^{7/8}.}                 \tag{3}
$$
In particular **any** family of probability $o(K^{-12/7})$
is negligible at the target scale, even if chosen using the
values of $D$. Terms with $|D|\ge\lambda$ cost
$O(K^{-4}\lambda^{-7})$, so those larger than
$K^{-2/7+\epsilon}$ cost $O(K^{-2-7\epsilon})$.

A nonzero polynomial of bounded degree in the six arithmetic
coordinates modulo $p$ has at most $O(J^5)=O(K^{10})$ zeros
in the box by the polynomial grid bound. Thus one such equality
costs $O(K^{-9/4})$ by (3). This applies to any coordinate
shared between the two triples. More generally the event that
some two corresponding coordinates differ by at most $H$ as
integers has probability $O((H+1)/J)$, costing
$O(K^{-9/4}(H+1)^{7/8})$. We may take $H=o(K^{2/7})$.

For a nonzero polynomial $P(u,v,u',v')$ of bounded degree,
there is a stronger estimate,
$$
 \boxed{\mathbb E_{z,z'}\mathbf1_{P(s(z),s(z'))=0}|D|
                              \ll K^{-8/3}.}                   \tag{4}
$$
The pullback remains nonzero after clearing denominators.
Indeed on the algebraic torus the ratio $u/v=-e/d$ can be
chosen arbitrarily and $j$ then supplies any scale. This
argument applies to both vectors independently. So the
arithmetic box still gives $O(K^{10})$ pairs. Away from the
diagonal sum the sixth powers using (2) with $m=3$, giving
$O(K^6)$ before normalization. The average with absolute
values is at most
$$
             O\left((K^{10})^{5/6}(K^6)^{1/6}/K^{12}\right).
$$
The diagonal costs $O(1/N)$ by bounded multiplicity. This
proves (4). Examples include parallel directions and prescribed
ratios of either coefficient.

Consequently, for any fixed finite list of these polynomial
relations, define $\mathcal U$ by excluding their zeros, all
corresponding arithmetic equalities and $|D|\ge K^{-1/4}$.
Equations (3) and (4) yield
$$
          \mathcal E_h=\mathbb E_{z,z'}\mathbf1_{\mathcal U}D
                                     +O(K^{-9/4}).             \tag{5}
$$
The mean here retains the original denominator $N^2$.
No assertion about a small number of atypical gaps is needed.

## 3. Varying just one arithmetic coordinate

Fix two coordinates of $z$ and let the other run over its
length-$J$ interval. Call the two fixed values $\nu$ and the
free coordinate $k$. Give omitted triples value zero. If
$s=(u,v)$ and $t=(u',v')$ come from two entries of this
same list, their coefficients obey the following relations.

| Vary | Multiplier $a$ | $t$ | Equation |
| --- | --- | --- | --- |
| $j$ | $j'/j$ | $(au,av)$ | $uv'=vu'$ |
| $d$ | $d/d'$ | $(a^2u,av)$ | $u'v^2=u(v')^2$ |
| $e$ | $e/e'$ | $(au,a^2v)$ | $v'u^2=v(u')^2$ |

Distinct allowed entries in one list give distinct vectors.
Each row of the table therefore permits the sixth moment in (2)
off the arithmetic diagonal.

**Theorem 2 (short blocks).** For each $\nu$ partition the free
interval into disjoint consecutive blocks $B$ of length at most
$H$, $1\le H\le J$. For complex weights $|b_z|\le1$ common
to all rectangles, put
$$
 L_R(\nu,B')=\sum_{\substack{k\in B'\\ z=(\nu,k)\ {\rm allowed}}}
                   b_z B_R(s(z)).
$$
The notation $(\nu,k)$ puts $k$ back in its proper coordinate.
Uniformly for any of the three choices,
$$
 \boxed{\displaystyle
 \frac{w}{NH}\sum_{\nu,B,R}
       \max_{\substack{B'\subseteq B\\ B'\ {\rm interval}}}
                         |L_R(\nu,B')|^2 \ll H^{-1/6}.}         \tag{6}
$$
The maximizing interval can depend on the rectangle. The
partition is common to the rectangles. For blocks of size $H$
apart from the final remainder, this is, up to bounded factors,
the average of the squared sums divided by $H^2$ over blocks,
lists and rectangles. We normalize by the length before the
coprimality exclusions. For $H=J$ the mean square is
$O(K^{-1/3})$, giving root mean square $O(K^{-1/6})$.

To prove (6) first omit the maximum. Sum the squares over
rectangles using (1) and expand within each block. There are
$N$ diagonal terms of bounded size. At most $NH$ ordered
off-diagonal pairs occur, each at most once as a pair of
triples. Their total sixth moment is $O(K^6)=O(N)$ by
(2) and the table. Thus
$$
 w\sum_{\nu,B,R}|L_R(\nu,B)|^2
               \ll N+(NH)^{5/6}N^{1/6}\ll NH^{5/6}.           \tag{7}
$$
Here disjoint parts of cardinality at most $H$ would suffice
without any interval assumption.

For the maximum pad each block separately by zeros to a common
power of two $H_0$ with $H\le H_0<2H$. Within each padded block
a subinterval is a disjoint union of at most two dyadic intervals
at each scale, by taking maximal contained dyadic intervals.
For a fixed scale $l$ the contribution to its absolute sum is
at most $\sqrt2$ times the square root of the sum of squared
absolute sums over all children of length $l$ in that block.
At this scale (7) for all children bounds the squared norm over
$\nu,B,R$ with weight $w$ by $O(N l^{5/6})$. The triangle
inequality for this norm costs
$$
 \ll\sqrt N\sum_{l\ {\rm dyadic}\le H_0} l^{5/12}
 \ll\sqrt N H^{5/12}.
$$
Squaring proves (6).

In particular varying $j$ controls the scalar sums of the
[fourfold Kloosterman product](QUARTIC_FIBRES.md#1-setting-and-result)
at gap two. This estimate averages over the fixed denominator
pairs and the rectangles. It still leaves open cancellation for a prescribed
short trace sum. Applying Jensen to (6) at $H=J$ gives
only $O(K^{-1/3})$ for $\mathcal E_h$, weaker than the known
$O(K^{-2})$. Its strength is that the square can be taken
**before** averaging the other two arithmetic coordinates.

## 4. Proof of the complete pair moment

### 4.1 Four edges

Over a finite extension $F/\mathbb F_p$ write $Q=|F|$.
Continue $f$ using the lifted additive character and normalization
$Q^{-1/2}$. Let $E$ be the set of directed edges $(s,t)$
in $V(F)$ with $s\ne t$. Its vertices are the coefficient
vectors. We have $|E|\ll Q^m$ by the dimension and degree
bounds. A vertex occurring in just one of the eight endpoint
positions of four chosen edges will be called a singleton.

The number of ordered quadruples of edges without a singleton
is $O(|E|^2)$. In fact, **the first edge and one more edge
cover every vertex**. The first edge has two different
endpoints, each needing another occurrence. This leaves at most
four endpoint positions outside the first edge, so at most
two further vertices. If there are two, each occurs at least
twice among three remaining edges, so some edge contains
both. If there is at most one, the covering assertion is
immediate. After choosing the two covering edges and their
positions, only boundedly many orientations and choices
remain. This also handles repeated edges and opposite edges.

### 4.2 Cancellation for a singleton

For a field rectangle $\mathbf x=(x_1,x_2,y_1,y_2)\in F^4$
allow all coincidences and write
$$
      B_{\mathbf x}(u,v)=\prod_{i,j=1}^2 f(ux_i+vy_j).
$$
For an edge $e=(s,t)$ put $b_e(\mathbf x)=B_{\mathbf x}(s)B_{\mathbf x}(t)$.
If there is a singleton among four edges,
$$
        \left|\mathbb E_{\mathbf x\in F^4}
                         \prod_{i=1}^4 b_{e_i}(\mathbf x)\right|
                           \ll Q^{-1}.                        \tag{8}
$$
This is the [two-row argument](KLOOSTERMAN_BOXES.md#31-an-estimate-over-every-finite-extension)
with eight coefficient vectors. Fix the two columns off their
axes and exclude the bounded list of lines $v_i y_1=v_j y_2$
for endpoint vectors with equal first coordinates. On the
remaining columns the singleton gives a nonconstant affine
map occurring once among the sixteen maps of a row variable.
The mean in each row is $O(Q^{-1/2})$ by
[Fouvry, Kowalski and Michel, Theorem 1.5 and Section 3.2](https://arxiv.org/pdf/1405.2293#page=5).
Indeed the distinct affine pullbacks of the Kloosterman sheaf
have independent geometric $\mathrm{SL}_2$ factors. The
singleton kills geometric invariants. This works over each
extension, by the trace formula with bounded conductors. The
two rows are independent, and the excluded columns cost
$O(1/Q)$ by boundedness.

### 4.3 The fourth moment and stratification

Put $n=2m$, take $n$ independent field rectangles, and form
$$
 C_F(\mathbf x_1,\ldots,\mathbf x_n)
                      =\sum_{e\in E}\prod_{a=1}^n b_e(\mathbf x_a).
$$
Expanding the fourth power, the four edges without a singleton
cost $O(Q^{2m})$ in the normalized mean. The rest cost
$O(Q^{4m-n})$ by (8) on each independent rectangle. Thus
over every extension we have
$$
            \sum_{\mathbf x\in F^{4n}} |C_F(\mathbf x)|^4
                      \ll Q^{4n+2m}.                          \tag{9}
$$
Only a fourth moment in the geometry is needed. The number
of independent rectangles changes with $m$.

For precision about the trace complex, use the construction
of [the earlier stratification](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four).
For each of the $8n$ factors introduce a nonzero variable $b$
and add $b+(ux_i+vy_j)/b$ to the phase, using the coefficient
vector and rectangle for that factor. Use the compactly
supported direct image of the corresponding Artin-Schreier
sheaf, with Tate twist $4n$, along all the auxiliary variables
and the two coefficient vectors. Restrict those vectors to
$V$ off the diagonal. This gives exactly the normalized
$C_F$, even at zero arguments. A constructible restriction is
handled by decomposing it into disjoint locally closed pieces
and taking the direct sum of the resulting complexes. The
complex is mixed of integral weights with bounded complexity
by the same fixed-degree operations as in the earlier proof,
using [Sawin et al., Quantitative sheaf theory](https://arxiv.org/pdf/2101.00635#page=30).
The number of factors, variables and degrees is bounded.

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4, version 4](https://arxiv.org/pdf/2511.09459v4#page=14)
with **their moment parameter equal to 2** and $A=4n+2m$.
By (9) their stratum $X(m+j)$ has dimension at most $4n-2j$.
The total degrees are bounded. The generic bound is $O(p^{m/2})$,
and we obtain the pointwise majorant
$$
 |C_{\mathbb F_p}|\ll p^{m/2}
        +\sum_{j=1}^m p^{(m+j)/2}\mathbf1_{X(m+j)}.            \tag{10}
$$
At the final stratum use the trivial $O(p^m)$ bound.
Averaging on $I^{4n}$ costs $O(K^{-2j})$ for each such
indicator by the [short box argument](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).
Since $p\asymp K^4$ each summand has mean $O(K^{2m})$.

Finally expand $D^n$ using **ordered** rectangle indices,
each with factor $K^{-4}$ and the two distinctness indicators.
Interchange with the edge sum. This is the box mean of $C$
with those indicators, bounded by the mean of $|C|$. The
even exponent makes the original summands nonnegative.
This proves (2). Dropping the distinctness indicators before
expansion gives the stated variant for $T$.

## 5. The repeated terms of the product

The scale of $T(A_s\circ A_t)$ is much larger than the
target for its distinct part. Write $T_{\rm rep}=T-T_{\rm dist}$.
For two independent samples,
$$
 \boxed{\mathbb E_{z,z'}
       \left|T_{\rm rep}(A_{s(z)}\circ A_{s(z')})-2/K\right|
                            \ll K^{-21/16}.}                  \tag{11}
$$
In particular by (1) the mean of the full statistic is
$2/K+O(K^{-21/16})$. The error here is larger than
$K^{-2}$, so (11) cannot be used to replace the exact
subtraction in (1) at the precision of the energy problem.

### 5.1 Centered products on one row

Set $g(a)=f(a)^2-1$ and
$$
 Z(a,b)=K^{-1}\sum_{y\in I} g(a+by),\qquad
 Z_2(a,b,c,d)=K^{-1}\sum_{y\in I}g(a+by)g(c+dy).
$$
We need the complete bound
$$
                 \sum_{a,b,c,d\bmod p}^* |Z_2(a,b,c,d)|^{16}
                                      \ll K^8.                \tag{12}
$$
Use the graph proof again with vertices now affine maps
$y\mapsto a+by$ and edges ordered pairs of different maps.
The diagonal has $O(p^2)$ bounded terms. For four off-diagonal
edges, a singleton in the eight maps gives a mean of
$O(Q^{-1/2})$ in $y$. Indeed away from zeros $g$ is the trace
of the trace-zero endomorphism representation, so the singleton
has no invariants by the same joint monodromy argument as in
[the one-map eighth moment](COLUMN_RATIOS.md#81-repeated-rows-and-columns).
The possible zeros cost $O(1/Q)$ in the field mean. To retain
the exact values at zero in the trace complex one can simply
expand $f^2-1$ using the explicit phase construction and the
constant sheaf, with shifts for minus signs.

Use sixteen independent $y$ variables. There are $O(Q^4)$
edges. In the fourth moment of the complete edge sum the
normalized mean is
$O(Q^8+Q^{16}Q^{-16/2})=O(Q^8)$ by Section 4.1.
The unnormalized exponent is $16+8=24$.
The same stratification theorem gives codimension at least
$2j$ at weight $4+j$, for $1\le j\le4$. The analogue of (10)
averaged on $I^{16}$ gives $O(p^2)=O(K^8)$, proving (12).

### 5.2 The arithmetic collision count

For uniform $x\in I$ independent of both triples consider
$$
       (z,z',x)\longmapsto (ux,v,u'x,v').
$$
The sum of squared multiplicities is $O(K^{13})$. Indeed
the [single-sample collision count (12)](GAP_AVERAGES.md#5-a-fixed-gap-and-the-repeated-coordinates)
gives $O(K^7)$ choices of $(z,x),(\tilde z,\tilde x)$
matching the first two outputs. There are $N$ choices of
$z'$, and its outputs together with $\tilde x$ fix the coefficient
vector of $\tilde z'$. That vector has bounded multiplicity.
Since $N^2 K\asymp K^{13}$, Cauchy and (12) imply
$$
 \mathbb E_{z,z',x}|Z_2(ux,v,u'x,v')|^8
      \ll \frac{(K^{13} K^8)^{1/2}}{K^{13}}=K^{-5/2}.
$$
Hence its mean absolute value is $O(K^{-5/16})$.
The two single terms $Z(ux,v)$ and $Z(u'x,v')$ each have
mean absolute value $O(K^{-3/8})$ by
[the single-sample estimate](GAP_AVERAGES.md#52-from-collisions-to-the-error).

The mean squared entry of row $x$ in the product matrix is
$$
           q_x=1+Z(ux,v)+Z(u'x,v')+Z_2(ux,v,u'x,v').
$$
Since $0\le q_x\le16$, $|q_x^2-1|\le17|q_x-1|$.
The repeated-row contribution $K^{-1}\mathbb E_x q_x^2$
therefore differs from $1/K$ in mean absolute value by
$O(K^{-21/16})$. Transpose both inputs, swapping $d,e$ and
negating $h$, to treat the columns. Their intersection costs
$O(K^{-2})$ by boundedness. This proves (11).

## 6. The diagonal has a main term

The previous [all-four-label estimate](RECTANGLE_OVERLAPS.md#3-shared-coordinates-at-a-single-coefficient-pair)
bounded the mean diagonal above and below by constants. We
can now evaluate it. In fact
$$
 \boxed{\mathbb E_z|D(s(z),s(z))-1|\ll K^{-3/8}.}             \tag{13}
$$

To see this form the centered matrix $G_s(x,y)=g(ux+vy)$.
Its full rectangle moment satisfies
$$
                       \sum_s T(G_s)^4\ll K^4                 \tag{14}
$$
over all unit coefficient pairs. Here is the modification of
Section 4. Use **one** coefficient vector per summand and
four independent rectangles. In the fourth moment of the
complete coefficient sum there are $O(Q^4)$ quadruples with
no singleton vector. For the other quadruples the centered
singleton estimate of Section 5.1 on each row, with the
exceptional columns of Section 4.2, gives $O(Q^{-1})$ in each
independent rectangle. This costs $O(Q^8 Q^{-4})=O(Q^4)$
in all. The trace complex uses the same centered expansion
as in Section 5.1. The stratification parameters are $2,20$
on sixteen coordinates, giving codimensions two and four at
weights three and four. Thus (14) follows from
$p+p^{3/2}/K^2+p^2/K^4\ll K^4$. On the sample,
$\mathbb E_z T(G_{s(z)})\ll(K^4/N)^{1/4}\ll K^{-1/2}$ by
bounded multiplicity and nonnegativity.

Now expand $T(A_s\circ A_s)$ with each entry $1+G_s(x,y)$.
The constant is one and the term using all four positions
is $T(G_s)$. Each other nonempty choice of positions in
the two-by-two array has a row or column used exactly once.
Average over that free index first. This leaves a single
centered line average times bounded factors. By Section 5.2
and transposition each such term is $O(K^{-3/8})$ in mean
absolute value. This expansion uses independent indices,
including coincidences. Removing repetitions costs $O(K^{-1})$
pointwise. This proves (13) and sharpens the earlier result to
$\mathbb E_z P_{22}(B)=(4/K^4)(1+O(K^{-3/8}))$ in the
notation of the overlap study.

There are only $O(K^4)$ ordered pairs of **different** triples
with the same vector. Indeed equality implies
$$
                d'/d=e'/e=\rho,\qquad j'/j=\rho^3
                        \quad\text{in }\mathbb F_p^\times .
$$
A positive reduced lift $a/b$ of $\rho$ of height
$\max(a,b)<p/(2J)$ would force $bd'=ad$ and $be'=ae$
over the integers. Coprimality within both denominator pairs
then forces equality of the triples. Thus a nontrivial
collision needs height $\gg J$. For each such $\rho$ the
[height count](GAP_AVERAGES.md#3-the-overlaps-of-two-gap-samples)
leaves $O(1)$ possibilities for $(d,d')$ and for $(e,e')$.
There are $J^2$ choices of $(j,j')$, each fixing $\rho$ up
to at most three choices. This proves the count. It follows
that the full contribution from equal coefficient vectors is
$$
 \mathbb E_{z,z'}\mathbf1_{s(z)=s(z')}D(s(z),s(z'))
             =\frac{1+O(K^{-3/8})}{N}+O(K^{-8}).              \tag{15}
$$
The last error is specifically the extra cost of distinct
triples mapping to the same vector. The whole contribution
has order $K^{-6}$. It can be a substantial fraction of the
observed energy in small samples.

## 7. Numerical checks and the remaining estimate

The [calculation](checks/product_matrices.py) evaluates (1),
the exact repeated part and the one-coordinate estimates at
$H=J$, $b_z=1$ without the maximum. For each subset of the
three coordinates it groups the rectangle products by those
coordinates, squares the group sums and sums over rectangles.
By (1) this computes the contribution with the indicated
equalities using the original $N^2$ denominator. Inclusion
and exclusion gives the last column below. That column
requires $d\ne d'$, $e\ne e'$, $j\ne j'$, with no further
exclusions. See the [complete data](checks/product_matrices.csv).

| $K$ | $N$ | $\mathbb E T_{\rm rep}$ | $\mathcal E_2$ | Same triple | No corresponding equality |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 320 | 0.620814 | 0.00138707 | 0.00170994 | −0.000137100 |
| 6 | 3150 | 0.387589 | 0.00020632 | 0.00021711 | −0.000003475 |
| 8 | 15682 | 0.281557 | 0.00004920 | 0.00004886 | 0.000000805 |
| 9 | 29964 | 0.247034 | 0.00002681 | 0.00002637 | 0.000000178 |

The last column can be negative even though the full energy
is nonnegative. At $K=9$ the three values of the left
side of (7) divided by $NJ$ are approximately $0.009759$,
$0.009754$ and $0.009744$ for varying $d,e,j$, respectively.
The common diagonal alone is $0.00975588$ at this normalization,
so the signed off-diagonal for varying $j$ is about
$-0.00001230$. These examples do not establish a decay exponent.

The [tests](checks/test_product_matrices.py) check every
arithmetic pair at $K=3,4$ against the grouped sums, all three
coefficient relations, the covering by two edges, the
sixth-moment expansion on a small parallel graph, centering,
the diagonal expansion, actual coefficient collisions at
$K=8$ and the archived values.
[MixedProductMatrices.lean](BitstringSieve/MixedProductMatrices.lean)
checks finite steps including the independent product, the
edge covering argument given the incidence counts, the
sixth and eighth power inequalities, the three relations,
the grouped-square identity, centering and the exponent
arithmetic. The trace-function inputs, stratification,
maximal inequality and asymptotic arguments are outside Lean.
From this directory run

```text
python -B checks/product_matrices.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next question I would pursue is **the signed contribution
of different scalars on one denominator line**. In the
varying-$j$ case take $H=J$ and $b_z=1$. The exact diagonal
in the left side of (7), divided by $NJ$, is
$(1+O(K^{-3/8}))/J$ by (13). Does the off-diagonal contribute
$o(1/J)$ at this normalization? This asks for cancellation
between $j\ne j'$ after the absolute-moment argument in (7).
It would put the scalar mean square at its diagonal scale.
One would still need cancellation between different denominator
lines to reach $\mathcal E_2=o(K^{-2})$.

The [scalar ratio study](SCALAR_RATIOS.md) proves the diagonal
asymptotic after averaging over gaps, including certain cosets.
At a fixed gap it controls all pairs of sufficiently small
reduced height.
