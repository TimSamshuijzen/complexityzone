# Which eigenvectors contribute at the prescribed gap?

This follows the [signed determinant calculation](LARGE_DETERMINANTS.md#52-the-common-contribution).
The question is how much of the arithmetic second moment a
constant vector sees at $h=2$. We use the exact-one-cell
weight and two prescribed triangular matrices with a common
first row and independent second rows.

The main new estimate is a **complete second moment** for
the signed sum of pairs of rectangles. It saves a power of
$K$ after summing the six grid coordinates and both copies of
the rectangle pair. It gives the following restrictions at
the original gap.

* If the squared sum stays bounded below, some leading
  eigenvector must both overlap the constant direction and
  give a large value at the prescribed dilation relative to
  its own mean square over dilations. Equation (6) quantifies
  these simultaneous requirements.
* For each mode, even after seeing the data, select at most
  $M$ multiplicative characters. The sum of squares of the
  selected amplitudes at gap two is $O(M/K)$. The same bound
  holds for the absolute cost of $M$ specified character ratios
  in the square. Taking $M=o(K)$ makes both bounds vanish.
* All eigenvalues of algebraic degree at most $D$ **together**
  contribute $O(D/K)$ to the squared sum. For the prescribed
  sample at $K=4,5,6$, exact computations give degrees
  $192$, $2205$ and $3564$ respectively for every eigenvalue, every
  squared overlap and every individual contribution.

The mean over dilations includes many gaps. The original
gap is the single point $\rho=1$. The argument does not
control coherent addition of many characters at that point.
The analytic estimates below are for review, with the finite
checks identified in Section 7.

## 1. The matrix and the complete estimate

Use $N=K^2$, $p\asymp K^4$ prime, $I=[K,2K)\cap\mathbb Z$,
and the ordered denominator pairs
$$
 \mathcal P=\{(d,e):N<d,e\le2N,\ (d,e)=(de,1080p)=1\}.
$$
Write $P=|\mathcal P|\asymp K^4$, and as in the
[common-cell study](SHARED_CELLS.md#1-normalization-and-results) put
$$
 \lambda=-d/e,\quad v=-2ge/(1080(de)^2),\quad
 L(x,y)=x+\lambda y,\qquad
 f(z)=p^{-1/2}\sum_{a\ne0} e_p(a+z/a).
$$
Here $g\ge1$ is fixed. Let $\mathcal B$ be any set of
$B>0$ primitive vectors $u=(m,n)$ with $m>0$ and
$m,|n|\le CN$. Let
$$
 T=\begin{pmatrix}a&0\\ b&c\end{pmatrix},\qquad
 S=\begin{pmatrix}a&0\\ b'&c'\end{pmatrix},
 \qquad acc'(bc'-b'c)\ne0
$$
over the field. For $\rho\in\mathbb F_p^\times$ put
$$
 s=\rho vam,\quad t=\rho v(bm+cn),\quad
 r=\rho v(b'm+c'n)=\alpha s+\beta t,\qquad
 \beta=c'/c,\quad \alpha=(b'-\beta b)/a .
$$
Both $\alpha$ and $\beta$ are nonzero. The numerical pair
has $s=2\rho vm$, $t=5\rho vn$ and $r=s/2+7t/5$.

For an unordered rectangle $R$ with distinct rows and columns
let $H_R(s)=\prod_{z\in R} f(sL(z))$. For three independent
arguments define
$$
 U_\lambda(s,t,r)= K^{-4}
   \mathbf1_{str(s-t)(s-r)\ne0}
   \sum_{|R\cap Q|=1} H_R(s)H_R(t)H_Q(s)H_Q(r).
$$
The pair $(R,Q)$ is ordered. The restriction tests physical
cells before assigning priority to other input equalities.
Center in the partner scalar by
$$
 Y_\lambda(s,t)=U_\lambda(s,t,\alpha s+\beta t),\qquad
 F_\lambda(s,t)=Y_\lambda(s,t)-\mathbb E_{r\in\mathbb F_p} U_\lambda(s,t,r).
$$
This agrees exactly with partner centering since $m$ is a
unit. The exclusions also apply in the mean.

**Theorem 1.** With uniform $s,t$ in the entire field,
$$
 \boxed{\mathbb E_{de}\mathbb E_{s,t}
       \big(|Y_\lambda(s,t)|^2+|F_\lambda(s,t)|^2\big)
                                                \ll K^{-1}.}    \tag{1}
$$
This is uniform in the indicated matrices. The nonparallel
hypothesis on the second rows is used in the proof.

Define the $P$ by $B$ real matrix
$$
 A_\rho((d,e),u)=P^{-1/2}N^{-2}F_\lambda(s,t),\qquad
 G=A_1^{\mathsf T}A_1,\qquad e_0=B^{-1/2}\mathbf1.
$$
The arguments on the right now use $u,\rho$ and the specified
denominators. The desired quantity is
$\mathcal C=\|A_1\mathbf1\|_2^2=B e_0^{\mathsf T}G e_0$.
By [the previous reduction](LARGE_DETERMINANTS.md#52-the-common-contribution)
it differs from the signed off-diagonal by $O(K^{-3/2})$.
The earlier partner mean tends to zero in denominator mean
square, so $\mathcal C=o(1)$ would suffice for the uncentered
estimate too.

A consequence of (1) is
$$
 \boxed{\mathbb E_{\rho}\|A_\rho\|_F^2\ll K^{-5},\qquad
        \mathbb E_\rho \|A_\rho\mathbf1\|_2^2\ll K^{-1}.}        \tag{2}
$$
For each denominator pair the map $(\rho,u)\mapsto(s,t)$
has bounded multiplicity. Indeed $T$ is invertible, each
field direction has [boundedly many primitive lifts](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs),
and the lift fixes $\rho$. The first bound follows from (1)
with multiplier $O(p^2/((p-1)N^4))=O(K^{-4})$. Cauchy with
$B\ll K^4$ gives the second. The diagonal scale in (2) is
smaller than the available fixed-row bound
$\mathrm{tr}(G)\ll K^{-3/2}$. The latter comes from the
[anchored fourth moment](LARGE_DETERMINANTS.md#1-the-signed-matrix-at-a-prescribed-pair).

## 2. Simultaneous conditions on a contributing eigenvector

Take an orthonormal eigenbasis $v_i$ of $G$ with eigenvalues
$g_i$ in decreasing order. Keep this basis fixed throughout
the dilation average. Write
$$
 a_i=|\langle v_i,e_0\rangle|^2,\qquad
 d_i=\mathbb E_\rho\|A_\rho v_i\|^2,\qquad
 R_i=g_i/d_i
$$
with $R_i=0$ if $d_i=0$, in which case $g_i=0$ as well.
The following four identities or bounds use the same basis,
$$
 \mathcal C=B\sum_i a_i g_i,\qquad
 \sum_i a_i=1,\qquad
 \sum_i g_i\ll K^{-3/2},\qquad
 \sum_i d_i\ll K^{-5}.                                         \tag{3}
$$
The last bound is (2) by orthogonal invariance of the
Frobenius norm. In particular
$$
                         \mathcal C\ll K^{-1}\max_i a_i R_i.   \tag{4}
$$
The ratio alone can be large if a mode is very small on
average. The factor $a_i$ asks whether that mode points in
the direction being tested.

More precisely, for $L,U,H\ge0$ the sum of the contributions
$B a_i g_i$ from all indices satisfying **at least one** of
$g_i\le L$, $a_i\le U$, $a_i R_i\le H$ is at most
$$
               \ll K^4 L+K^{5/2} U+H/K.                        \tag{5}
$$
Use $a_i g_i\le L a_i$, $a_i g_i\le U g_i$ or
$a_i g_i\le H d_i$ respectively, then (3). Thus if
$\mathcal C\ge c>0$ along a sequence, at each such size some
single index satisfies all three inequalities
$$
 \boxed{g_i\gg_c K^{-4},\qquad
        a_i\gg_c K^{-5/2},\qquad a_i R_i\gg_c K.}              \tag{6}
$$
Such an index lies among the first $O_c(K^{5/2})$ by (3).
For a box with $B\asymp K^4$ its eigenvector must have
$|\sum_u v_i(u)|\gg_c K^{3/4}$. These are necessary
conditions. One index satisfying (6) need not itself carry
a positive fraction of the answer.

## 3. Multiplicative characters at the fixed point

Let $\widehat A_\chi=\mathbb E_\rho\overline{\chi(\rho)}A_\rho$.
Inversion at one and Parseval give
$$
 A_1=\sum_\chi\widehat A_\chi,\qquad
 \sum_\chi\|\widehat A_\chi\|_F^2\ll K^{-5}.                     \tag{7}
$$
For $g_i>0$ put $w_i=A_1 v_i/\sqrt{g_i}$. These are orthonormal
left singular vectors. There are two ways to get the same
contribution at one. Use the scalar and vector coefficients
$$
 l_{i\chi}=w_i^{\mathsf T}\widehat A_\chi\mathbf1,\qquad
 r_{i\chi}=(v_i^{\mathsf T}\mathbf1)\widehat A_\chi v_i .
$$
The $r_{i\chi}$ here are vectors indexed by denominator pairs.
For each index,
$$
 \sum_\chi l_{i\chi}=\sqrt{g_i}\,v_i^{\mathsf T}\mathbf1,\qquad
 \sum_\chi r_{i\chi}=w_i\sum_\chi l_{i\chi}.
$$
Either sum has squared norm $B a_i g_i$. At other dilations
they are different projections. Bessel on the left and (7)
on the right imply
$$
       \sum_{i,\chi} \big(|l_{i\chi}|^2+\|r_{i\chi}\|^2\big)
             \ll K^{-1}.                                      \tag{8}
$$
Indeed the right-hand family has energy $B\sum_i a_i d_i$
over the indices used. Thus (8) bounds the diagonal in the
character expansion of $\mathcal C$ at the **prescribed** gap.

For either family $b_{i\chi}$, select sets $\mathcal J_i$ of
at most $M$ characters each, independently for every mode.
Even a selection using the values of the coefficients satisfies
$$
       \sum_i\left\|\sum_{\chi\in\mathcal J_i}b_{i\chi}\right\|^2
                         \ll M/K                               \tag{9}
$$
by Cauchy. Removing these characters changes $\sqrt{\mathcal C}$
by at most $O(\sqrt{M/K})$ in the norm comparison. In the
expanded square one can also remove any $M$ ratios per mode,
$$
 \sum_i\sum_{\psi\in\mathcal J_i}\sum_\chi
       |\langle b_{i\chi},b_{i,\psi\chi}\rangle|\ll M/K.        \tag{10}
$$
This follows by Cauchy in $\chi$ since multiplication by
$\psi$ permutes the characters. For $M=o(K)$ both bounds
vanish. A total of $p-1$ characters is available, so this
still leaves many possible cross terms.

There is an exact parity restriction. Interchanging $d,e$
and transposing the grid negates $vL(x,y)$, including its
denominator factor. If $J$ denotes the row permutation
$(d,e)\leftrightarrow(e,d)$ then
$$
       A_{-\rho}=J A_\rho,\qquad J\widehat A_\chi
                                =\chi(-1)\widehat A_\chi.       \tag{11}
$$
This uses the ordered denominator list and the transpose
invariance of the rectangle test. The complete partner mean
is unchanged by reindexing its scalar. The right-hand family
has zero inner products for opposite character parities,
even at one fixed $i$. Thus all odd ratios drop out of (10)
for that family. The left scalar family need not have this
property term by term.

## 4. Proof of the complete second moment

### 4.1. Complete scalar cancellation for two shapes

A pair of rectangles sharing exactly one cell has a unique
description by a shape $X=(x,X_1,X_2,y,Y_1,Y_2)$,
$$
 R=\{x,X_1\}\times\{y,Y_1\},\qquad
 Q=\{x,X_2\}\times\{y,Y_2\}.
$$
Require the three row coordinates to be distinct and likewise
the three column coordinates. There are $O(K^6)$ shapes.

For an edge $e=(\lambda,s,t)$ with $\lambda\ne0$, set
$r=\alpha s+\beta t$. Use edges with $str(s-t)(s-r)\ne0$.
Let $b_e(X)=H_R(s)H_R(t)H_Q(s)H_Q(r)$. We will also use this
product over finite extension fields, with the lifted additive
character and the square root of the field size in the
normalization. In the complete shape sums set $b_e=0$ if
two **columns** coincide. Allow repeated rows in those
auxiliary sums so that the three row sums are independent.
Repeated rows are still excluded on the final short grid.

For two valid short shapes $X,X'$ set
$$
                     C(X,X')=\sum_e b_e(X)b_e(X').
$$
The sum uses all field directions $\lambda\ne0$. We first
claim the uniform bound
$$
                    |C(X,X')|\ll p^2\quad(X\ne X').             \tag{12}
$$
Discard $O(1)$ directions where a cell label in either shape
is zero or two distinct physical cells among the two shapes
have the same label. The cost is $O(p^2)$ since labels are
linear polynomials in $\lambda$. For any remaining direction
put $B_1=H_R H_{R'}$, $B_2=H_Q H_{Q'}$, $B_0=B_1B_2$ as
functions of one scalar. Up to $O(p)$ from adding the excluded
lines, the scalar sum is
$$
            \sum_{s,t} B_0(s)B_1(t)B_2(\alpha s+\beta t).       \tag{13}
$$

At least two of these three factors have no geometrically
constant constituent. If $R\ne R'$ and $Q\ne Q'$ then
$B_1,B_2$ each have a singleton label. If $R=R'$ and
$Q\ne Q'$, the symmetric difference $Q\triangle Q'$ contains
at least four cells. At most two belong to $R$ since each
rectangle shares exactly one cell with it. Thus $B_0$ and
$B_2$ each have a singleton. The other case is symmetric.
This uses [independence of distinct Kloosterman translates](https://arxiv.org/pdf/1405.2293#page=17).
If one factor has a constant summand, its contribution is
$O(p)$ by the two independent scalar sums. Indeed any two
of $s,t,\alpha s+\beta t$ are independent.

For the other summands extend the
[earlier three-factor parity argument](GAP_CHARACTER_MOMENT.md#52-a-triangular-correlation-on-one-line)
from products of four and eight factors to products of eight
and sixteen. Here are the details of the extension.

* Replace the products on the punctured line by their middle
  extensions, at cost $O(p)$ on a bounded number of lines.
  The nonconstant constituents have bounded conductor and
  are not Artin–Schreier sheaves. In the product of the
  independent $\mathrm{SL}_2$ factors the only rank-one
  constituent before twisting is geometrically constant.
* At zero all blocks have **odd** lengths. Each rank-two
  input has one unipotent block of length two, and an even
  tensor power has only even highest weights for the
  diagonal $\mathrm{SL}_2$. This gives odd block lengths,
  also on each direct summand. All breaks at infinity are
  at most $1/2$. See the local data in
  [Ebadi, Theorem 2.1](https://arxiv.org/pdf/2610.04099v2#page=10).
* By [Laumon stationary phase as explained by Katz](https://web.math.princeton.edu/~nmk/old/travlaumon.pdf#page=11)
  only the point zero contributes at dual infinity. The local
  transform for extension by zero preserves unipotent block
  sizes, as in [Ebadi, Lemma 4.13](https://arxiv.org/pdf/2610.04099v2#page=46).
  For the middle extension one quotients by the invariant
  line in each block, so nonempty blocks have **even** lengths
  after transformation. See the [block calculation](GAP_CHARACTER_MOMENT.md#51-the-block-rule)
  for this distinction.

With square-root normalized Fourier transforms, (13) on
the nonconstant summands becomes, up to convention on signs,
$$
 \sqrt p\sum_{\xi}\mathcal F B_0(-\alpha\xi)
             \mathcal F B_1(-\beta\xi)\mathcal F B_2(\xi).
$$
The tensor product of the last two transforms has only odd
block lengths at infinity by the unipotent tensor rule.
The dual of the first has only even lengths. Geometric
semisimplicity on the common open follows from purity, so a
common irreducible constituent would give shared blocks.
There is none. The trace formula and Deligne's bound give
$O(\sqrt p)$ before the prefactor, with bounded conductor.
Thus (13) costs $O(p)$ and summing over directions proves
(12). For $X=X'$ the trivial bound is $O(p^3)$.

### 4.2. The exchange of the two shape sums

We need a better bound for generic pairs of shapes. Over
every extension field of size $q$ we prove
$$
             \sum_{X,X'\in\mathbb F_q^6}|C(X,X')|^2
                                  \ll q^{15}.                 \tag{14}
$$
Here $C$ uses the edges over the extension. Kloosterman sums
are real. Exchanging the two shapes with two edges reduces
(14) to
$$
 \sum_{e,e'}\left|\mathbb E_X b_e(X)b_{e'}(X)\right|^2
                                  \ll q^3,                     \tag{15}
$$
since the normalization costs $q^{12}$. Write
$P_1=\{s,t\}$, $P_2=\{s,r\}$, and use primes for $e'$.
Each pair consists of distinct nonzero scalars. Each unordered
pair fixes $s,t$ up to two choices, since
$t=(r-\alpha s)/\beta$ in the second case.

Condition on distinct columns. In a row variable $z$ an
argument is $a(z+\lambda y_j)$ with $a$ one of the slopes
and $y_j$ a specified column. The three averages over
$x,X_1,X_2$ now factor. Any singleton affine argument in a
row gives $O(q^{-1/2})$ for that row by the same independence
and trace estimate used above.

1. If $P_1\ne P'_1$ and $P_2\ne P'_2$, both private rows
   have a singleton for **every** distinct column triple.
   A slope missing on the other side occurs at two different
   intercepts. For the common row $x$ use an unmatched slope
   at $Y_1$. When $\lambda=\lambda'$ the distinct columns
   suffice. When $\lambda\ne\lambda'$ exclude any equality
   $\lambda y_i=\lambda' y_j$ among the column lists.
   Each is a nontrivial linear equation, of total proportion
   $O(q^{-1})$. On these exceptions the two private row
   savings remain. Hence the mean is
   $O(q^{-3/2}+q^{-1}q^{-1})$ for $O(q^6)$ edge pairs.
2. If at least one pair agrees, there are $O(q^4)$ choices
   for the two edges by the recovery observation. When
   $\lambda\ne\lambda'$, outside the same exceptional columns
   even the first private row has a singleton since the two
   intercept lists are disjoint. The mean is $O(q^{-1/2})$.
3. In the second case with $\lambda=\lambda'$ there are only
   $O(q^3)$ edge pairs. Use boundedness.

Squaring and summing proves (15). The restriction to distinct
columns was imposed before the exchange. No condition
coupling two row variables was imposed in this step.

### 4.3. Returning to the interval

Use [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4,
version 4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter $1$, exponent $15$ and the twelve
shape coordinates. As in the
[parallel-pair fourth moment](FIXED_TRIANGLES.md#2-a-fourth-moment-for-parallel-pairs),
the trace sum is a compact direct image of the 32 individual
Kloosterman phases with Tate twist 16, restricted by the
open conditions on edges and columns. Complexity is bounded
uniformly and the weights are integral. The extension-field
estimate (14) gives a bounded-degree exceptional locus
$X(4)$ of dimension at most $15-4=11$. Off it
$|C|\ll p^{3/2}$. Its intersection with $I^{12}$ has
$O(K^{11})$ points by the
[short grid bound](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).

Each denominator direction occurs $O(1)$ times. Use
positivity to extend the sum of squares in $\lambda$ to
**all** nonzero directions before expanding it. After
expansion use the generic bound, (12) on exceptional
distinct shapes, and the trivial bound on identical shapes.
The result is
$$
 \begin{aligned}
 \mathbb E_{de,s,t}|Y_\lambda(s,t)|^2
 &\ll \frac{K^{-8}}{Pp^2}
       \big(K^{12}p^{3/2}+K^{11}p^2+K^6p^3\big)\\
 &\ll K^{-2}+K^{-1}+K^{-2}.                                  \tag{16}
 \end{aligned}
$$
The middle term is the largest. A generic square-root
estimate alone would leave the exceptional locus uncontrolled.

### 4.4. Partner centering

Fix one arithmetic direction and $s\ne0$. Write $H(t)$ for
the vector indexed by rectangles,
$M_s=\mathrm{diag}(H(s))$ and
$W_{RQ}=\mathbf1_{|R\cap Q|=1}$. The row and column sums of
$W$ are $O(K^2)$. Recall the
[complete second moment matrix](SHARED_CELLS.md#4-averaging-one-scalar-over-the-field)
$D=\mathbb E_t H(t)H(t)^{\mathsf T}$ with
$\|D\|_{\rm op}\ll K^2$. The vector
$h_s=\mathbb E_r\mathbf1_{r\ne0,\ r\ne s}H(r)$ has norm
$O(1)$ since each entry is $O(p^{-1/2})$ by grid injectivity
and the singleton estimate. The two deletions cost $O(1/p)$
per entry. Put $c_s=K^{-4}M_s W M_s h_s$. Then
$\|c_s\|\ll K^{-2}$ and
$$
 \mathbb E_t|\mathbb E_r U_\lambda(s,t,r)|^2
             \le c_s^{\mathsf T}D c_s\ll K^{-2}.
$$
For $s=0$ the expression vanishes. Together with (16) this
proves (1).

## 5. Galois conjugates and the constant direction

Write $G_\rho=A_\rho^{\mathsf T}A_\rho$ and
$\mathcal C_\rho=\mathbf1^{\mathsf T}G_\rho\mathbf1$.
For $\zeta=\exp(2\pi i/p)$ and $\sigma_k(\zeta)=\zeta^k$,
the raw Kloosterman sum obeys
$$
 \sigma_k\left(\sum_{x\ne0}\zeta^{x+z/x}\right)
                 =\sum_{y\ne0}\zeta^{y+k^2z/y}
$$
by $y=kx$. Each rectangle uses four factors, hence the
normalizing divisor $p^2$ is rational. The factor $P^{-1/2}$
in $A_\rho$ also disappears upon forming $G_\rho$. Reindex
the partner mean just as in (11). It follows that
$$
        \sigma_k(G_\rho)=G_{k^2\rho},\qquad G_{-\rho}=G_\rho.    \tag{17}
$$
Thus the entries of $G$ belong to the fixed field
$$
   L_p=\mathbb Q(\zeta)^{\{k:k^4=1\}},\qquad
   D_p=[L_p:\mathbb Q]=\frac{p-1}{\gcd(p-1,4)} .
$$
We use this as an upper bound on the coefficient field.
The average over Galois conjugates of $\mathrm{tr}(G)$ is
$O(K^{-5})$ by (2). Indeed the squares form half of the units
and all traces are nonnegative. The average of the conjugates
of $\mathcal C$ is likewise $O(K^{-1})$. When $p\equiv3\bmod4$,
the symmetry in (17) makes the square average exactly the
full dilation average.

For each **distinct** eigenvalue $\gamma$ let $P_\gamma$ be
its orthogonal projector. Use the basis-independent quantities
$$
       a_\gamma=e_0^{\mathsf T}P_\gamma e_0,\qquad
       c_\gamma=B\gamma a_\gamma .
$$
They lie in $L_p(\gamma)$, since the projector is obtained
by interpolating the value one at $\gamma$ and zero at all
other distinct roots. Equivalently, if $M$ is the square-free
part of the characteristic polynomial, evaluate
$M(X)/((X-\gamma)M'(\gamma))$ at $G$. No choice inside a
multiple eigenspace is needed.

**Theorem 3.** For degree over $\mathbb Q$ and $D\ge1$,
$$
 \boxed{\displaystyle
 \sum_{\deg\gamma\le D} c_\gamma+
 \sum_{\deg c_\gamma\le D} c_\gamma\ll D/K .}                  \tag{18}
$$
In particular either type of low degree, up to $o(K)$, can
be discarded in the actual fixed-gap sum.

To prove this take uniform automorphisms of a common finite
normal extension containing the entries and eigenvalues.
Every conjugate of $G$ is real positive semidefinite by (17).
Every conjugate projector is the corresponding orthogonal
projector, by the polynomial description. Consequently every
conjugate of $\gamma$ and $c_\gamma$ is nonnegative. If such
an algebraic number $x$ has degree at most $D$, its identity
value is at most $D\mathbb E_\sigma\sigma(x)$, since each
distinct conjugate occurs equally often. For the first sum
use $c_\gamma\le B\gamma$, then bound the sum of all conjugated
eigenvalues by the conjugated trace. The result is
$O(B D K^{-5})$. For the second sum use
$\sum_\gamma\sigma(c_\gamma)=\sigma(\mathcal C)$, giving
$O(D K^{-1})$. This proves (18). A small degree of the
**overlap alone** does not imply either hypothesis.

## 6. Exact degrees in the small boxes

Take $p$ the first prime above $K^4$, $g=1$, all positive
primitive pairs up to $\lfloor K^2/8\rfloor$ on each side and
$$
 T=\begin{pmatrix}2&0\\0&5\end{pmatrix},\qquad
 S=\begin{pmatrix}2&0\\1&7\end{pmatrix}.
$$
For each of the following three samples the spectrum is
simple. **Every** eigenvalue, every $a_\gamma$, and every
$c_\gamma$ has degree $B D_p$ over $\mathbb Q$. This is the
maximum allowed by $L_p(\gamma)$. The degrees use an exact
[modular calculation](checks/constant_degrees.py) and the
[archived certificates](checks/constant_degrees.csv).

| $K$ | $p$ | $B$ | $D_p$ | Degree of each quantity | Split prime $\ell$ |
| --- | --- | --- | --- | --- | --- |
| 4 | 257 | 3 | 64 | 192 | 1007441 |
| 5 | 631 | 7 | 315 | 2205 | 1003291 |
| 6 | 1297 | 11 | 324 | 3564 | 1003879 |

Here is how to check the conclusion. Use $G^*=256G$ because
the previous numerical convention includes a factor $16$
in each data entry. This scales the eigenvalues and the
contributions by a nonzero rational, preserving all degrees.

1. Choose a prime $\ell=1\bmod p$ and an element $z$ of
   order $p$ in $\mathbb F_\ell^\times$. Reduce $\zeta$ to
   $z$. Compute the raw sums literally in this field. The
   data use the same zero tests and the mean over all $p$
   partner scalars. All rational denominators are units.
   Running through square dilations in (17) evaluates every
   conjugate at this place. In case $p\equiv1\bmod4$ the
   program checks equality under opposite signs.
2. To recover the squared overlaps without eigenvectors, put
   $H_{ij}=\mathrm{tr}((G^*)^{i+j})$ and
   $m_i=\mathbf1^{\mathsf T}(G^*)^i\mathbf1$ for $0\le i,j<B$.
   Solve $H b=m$ and set $W=\sum_{j<B}b_j(G^*)^j$.
   The trace matrix factors as a Vandermonde matrix times
   its transpose. Its verified invertibility at each place
   gives simplicity and ensures the denominators are units
   for this interpolation. In an eigenbasis the equations
   say exactly that $W$ has eigenvalue $B a_\gamma$ at the
   eigenvalue $256\gamma$ of $G^*$. Hence
   $G^*, W/B, G^*W$ have the three desired spectra up to
   rational scaling.
3. For each of the three characteristic polynomials the
   program finds exactly $D_p$ distinct coefficient lists
   modulo $\ell$ over the conjugates. At one square dilation
   all three polynomials reduce to irreducibles. For the
   prime dimensions $B$ here the test for a monic $P$ is
   $X^{\ell^B}=X\bmod P$ and $\gcd(P,X^\ell-X)=1$.
   The first condition restricts factor degrees to divisors
   of $B$ without repeated factors, and the second excludes
   degree one. The latter is checked by invertibility of
   multiplication by $X^\ell-X$ in the quotient ring.
4. Irreducible reduction gives irreducibility over $L_p$ at
   that conjugate, hence at all conjugates. Indeed any monic
   factors would be integral at the chosen place. The $D_p$
   reduced lists prove that the conjugate polynomials over
   $L_p$ are pairwise distinct. The minimal polynomial over
   $\mathbb Q$ of any root must contain all these distinct
   irreducibles over $L_p$, giving degree at least $B D_p$.
   The upper bound follows from the tower law.

Only integer arithmetic is needed for this part. The code
uses 64-bit arrays with reductions at each stage. In these
boxes $\ell<2\cdot10^6$, $B\le11$, and the longest sum of
products of two reduced entries uses at most $225$ terms.
The larger factors in the Newton recurrences use Python
integers. The [tests](checks/test_constant_degrees.py) check
the reduction against literal rectangle and partner sums,
the irreducibility criterion against root enumeration for
degrees two and three, the projector interpolation on a
rational example and all three certificates.

The degree result rules out using (18) to dismiss the
observed leading mode in these samples. High degree by itself
does not determine the size or sign of a Fourier correlation.

## 7. Numerical projections and Lean checks

The [floating-point calculation](checks/constant_direction.py)
uses the same pair and samples as Section 6, also including
$K=7$. It forms all $p-1$ dilations for each denominator
pair, with $\rho=1$ first. The [archive](checks/constant_direction.csv)
includes a factor $256$ in all squared quantities to match
the earlier work. Ratios cancel this factor.

Let $T_1=B a_1 g_1$ be the leading contribution, and put
$D_{\rm all}=\mathbb E_\rho\|A_\rho\mathbf1\|^2$,
$D_L=\sum_\chi |l_{1\chi}|^2$ and
$D_R=\sum_\chi\|r_{1\chi}\|^2=B a_1 d_1$.
Thus $T_1/D_R=R_1$ when $a_1>0$. The following comparisons
use exactly the eigenvectors selected at the prescribed gap
throughout each row of the table.

| $K$ | $B$ | $\mathcal C/D_{\rm all}$ | $T_1/\mathcal C$ | $T_1/D_L$ | $T_1/D_R$ |
| --- | --- | --- | --- | --- | --- |
| 4 | 3 | 1.718 | 77.48% | 42.14 | 3.36 |
| 5 | 7 | 1.426 | 51.77% | 29.83 | 2.87 |
| 6 | 11 | 2.186 | 67.96% | 128.68 | 16.96 |
| 7 | 23 | 1.448 | 60.40% | 111.78 | 5.11 |

At $K=7$ the leading contribution in archive units is
$1.26505\cdot10^{-5}$. Projecting the total vector on the
chosen left singular direction has a tiny average over
dilations, $1.13177\cdot10^{-7}$. Tracking the chosen right
vector instead gives $2.47647\cdot10^{-6}$. The left
direction was fitted to the same data at $\rho=1$, so its
large ratio should not be read as a typical arithmetic
enhancement. In the [larger undilated samples](LARGE_DETERMINANTS.md#6-numerical-and-formal-checks)
the leading share falls to $1.28\%$ at $K=10$. None of
these small sizes establishes an asymptotic trend.

The [tests](checks/test_constant_direction.py) compare the
dilation sum with the earlier fixed computation, enumerate
all scalar pairs in a small field, and check the two
projections with an independent SVD and explicit Fourier
matrix. They also check private-cell support and the sparse
character bounds. [MixedConstantDirection.lean](BitstringSieve/MixedConstantDirection.lean)
verifies the recovery of scalars, phase algebra, moment
exchange, lift inequality, orthogonal sum, equality of modal
contributions, sparse scalar estimate, the finite inequality
behind (5) and exponent arithmetic. The trace estimates,
stratification, asymptotics and Galois arguments are outside
Lean. The modular certificates use Python. From this
directory run

```text
python -B checks/constant_direction.py
python -B checks/constant_degrees.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next quantity I would study is the sum over **even
character ratios** $\psi\ne1$ of
$$
          \sum_{i,\chi}\langle r_{i\chi},r_{i,\psi\chi}\rangle.
$$
After removing the diagonal it is exactly the missing
contribution to $\mathcal C$. By (10) it is safe to remove
any $o(K)$ ratios, even chosen after examining the data.
The remaining issue is their collective cancellation at one
field element. This step, the other parts of the
[triangular square](FIXED_TRIANGLES.md) and the prime-tuple
conjecture remain open.

The [follow-up on even ratios](EVEN_RATIOS.md) sharpens (1)
to $O(K^{-6/5})$, bounds differences between long blocks
of ratios and reduces the common contribution to a single
shorter, triangularly weighted block.
