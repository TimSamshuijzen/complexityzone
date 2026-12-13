# Two triangular matrices with a common first row

This note takes up the [shared cell question](FIXED_TRIANGLES.md)
at the fixed gap $h=2$. There are two different averages.

* Keep one matrix $T$ prescribed. Vary just the second row of
  its partner over the field. The signed one-cell contribution
  has a small mean and an even smaller variance. The same mean
  estimate holds on **every affine line** of partner rows, for
  instance with the second diagonal entry fixed. No gap average
  is used.
* Keep the original prime-coefficient lists. Summed over pairs
  with equal first rows, the shared-cell contribution is
  $O(A^3 K^{5/4}/\log^{21/8}(2A))$ before any cancellation
  between matrix pairs. This is $o(A^4)$ even at $A=K^{5/4}$.

The original limit takes $K$ to infinity at **fixed** $A$.
The two estimates leave that problem open. Section 6 gives
a pointwise identity for exactly what would have to cancel
at a prescribed partner. Even there the cross terms from
primitive pairs with determinant at distance between $1$ and
$K^{3/2-\delta}$ from a multiple of $p$ contribute $o(1)$ for
each fixed $\delta>0$. The bounds are analytic arguments
for review. Section 8 identifies the parts checked in Lean.

## 1. Normalization and results

Use the [fixed triangular sample](FIXED_TRIANGLES.md#1-the-square-and-its-surviving-terms).
Let $J=K^2$, $p\asymp K^4$ prime, $I=[K,2K)\cap\mathbb Z$,
and average uniformly over
$$
 \mathcal P=\{(d,e):J<d,e\le2J,\ (d,e)=(de,1080p)=1\}.
$$
Write $P=|\mathcal P|\asymp K^4$. For fixed $g\ge1$ put
$$
 \lambda=-d/e,\quad v=-2ge/(1080(de)^2),\quad
 L(x,y)=x+\lambda y,\qquad
 f(z)=p^{-1/2}\sum_{a\ne0} e_p(a+z/a).
$$
All kernel arguments are in $\mathbb F_p$. Use unordered
rectangles $R$ with two distinct rows and two distinct columns.
For a grid cell $z$ and scalars $s,t$ set
$$
 H_R(s)=\prod_{z\in R} f(sL(z)),\qquad
 q_R(s,t)=\mathbf1_{st(s-t)\ne0} H_R(s)H_R(t),\qquad
 C_{s,t}(z)=K^{-2}\sum_{R\ni z}q_R(s,t).
$$
These are real. Dependence on $d,e$ is suppressed.
The last expression is the same anchored average as in
[Section 4 of the fixed-gap study](FIXED_TRIANGLES.md#4-input-equalities-between-independent-forms).

For the first result let $\mathcal B$ be any set of primitive
pairs $m>0,\ (m,|n|)=1,\ m,|n|\le C J$ for a fixed constant
$C$. Fix $T$ and use a variable row $\theta=(b',c')$,
$$
 T=\begin{pmatrix}a&0\\ b&c\end{pmatrix},\qquad
 S_\theta=\begin{pmatrix}a&0\\ b'&c'\end{pmatrix},\qquad ac\ne0.
$$
Write $s=vam,\ t=v(bm+cn),\ t'=v(b'm+c'n)$.
Let $W$ be either of the two matrices
$$
 W^{\rm cell}_{RQ}=|R\cap Q|,\qquad
 W^{\rm one}_{RQ}=\mathbf1_{|R\cap Q|=1}.
$$
Define the contribution on one denominator line by
$$
 Y_{mn}(\theta)=K^{-4}q(s,t)^{\mathsf T}W q(s,t'),\qquad
 X_{de}(\theta)=J^{-2}\sum_{(m,n)\in\mathcal B}Y_{mn}(\theta).
                                                                    \tag{1}
$$
With $W^{\rm cell}$ the summand $Y$ is the signed inner product
$\sum_z C_{s,t}(z) C_{s,t'}(z)$. With $W^{\rm one}$ only pairs
sharing exactly one cell are counted. The **ordered matrix
pair** contributes $16\mathbb E_{de}X_{de}$ in the square,
since $(4/K^4)^2=16J^{-2}K^{-4}$. No further multiplicities
are needed. The common first scalar gives identical Kloosterman
inputs at each cell shared by the two rectangles. Section 2
addresses the other possible input equalities.

**Theorem 1 (one prescribed matrix).** Use uniform $\theta$ on
$\mathbb F_p^2$, including the rows with $c'=0$ to make the
finite average exact. Let $\mu_{de}=\mathbb E_\theta X_{de}(\theta)$.
For either choice of $W$, uniformly in $T$ and $\mathcal B$,
$$
 \boxed{\begin{aligned}
 \mathbb E_{de}|\mu_{de}|^2 &\ll K^{-9/8},\\
 \mathbb E_{de}\mathbb E_\theta|X_{de}(\theta)-\mu_{de}|^2
                         &\ll K^{-47/16}.
 \end{aligned}}                                                   \tag{2}
$$
In particular $\mathbb E_{de,\theta}|X_{de}(\theta)|^2=o(1)$.
For **any** affine line $\ell$ in the partner plane,
$$
 \left|\mathbb E_{\theta\in\ell} X_{de}(\theta)-\mu_{de}\right|
                       \ll K^{-2}\quad\text{for every }(d,e).  \tag{3}
$$
For a line with $c'$ fixed the left side vanishes identically.
This is a signed mean over the line. The variance in (2) uses
the two-dimensional average.

For example, for any nonempty subset $\Theta$ of partner rows,
$$
 \mathbb E_{de}\mathbb E_{\theta\in\Theta}|X_{de}(\theta)|^2
       \ll K^{-9/8}+\frac{K^{81/16}}{|\Theta|}.                  \tag{4}
$$
This follows by discarding nonnegative terms in the variance
and using $p^2\asymp K^8$. The first term tends to zero and
the second does too if $|\Theta|/K^{81/16}\to\infty$.
Consequently the same conclusion holds for two coefficient
intervals of length at least $K^{81/32+\epsilon}$ when these
fit in the field. At any fixed positive threshold the number
of exceptional partner rows for the denominator root mean
square is $O(K^{81/16})$, with a threshold-dependent constant.
This count could contain every prescribed small partner.

**Theorem 2 (prime-coefficient lists).** Let $2\le A\le J$,
and take any sublist $\mathcal L$ with $A\le a<2A\le c<4A$,
$a,c$ primes, $0\le b<c$. Now impose $m,|n|\le C J/A$ as
in the original problem. For either $W$,
$$
 \boxed{\displaystyle
 \sum_{\substack{T,S\in\mathcal L\\a_T=a_S}}
         \mathbb E_{de} |X_{de,T,S}|
                    \ll \frac{A^3 K^{5/4}}{(\log(2A))^{21/8}}.}        \tag{5}
$$
The notation in (5) uses (1) with the two specified matrices.
Even the sum of absolute values over primitive pairs **after**
taking the signed rectangle sum satisfies (5). The estimate
also survives the removal of independent input equalities.
For $A\ge K^{5/4+\delta}$ with fixed $\delta>0$ this gives
$O(A^{4-\delta/2})$ since $A\le K^2$. At $A=K^{5/4}$ the
saving is logarithmic. This result concerns one physical
overlap class and leaves the full triangular estimate open.

## 2. Exactly one common cell

Let $I_1$ be the rectangle by cell incidence matrix, and $I_2$
the rectangle by edge incidence matrix. An edge here consists
of either two cells in a row or two in a column of the rectangle.
For two rectangles with $i$ common rows and $j$ common columns,
the counts of common cells and edges are $ij$ and
$\mathbf1_{i=2}j+\mathbf1_{j=2}i$. Thus
$$
 W^{\rm cell}=I_1I_1^{\mathsf T},\qquad
 W^{\rm one}=I_1I_1^{\mathsf T}-2I_2I_2^{\mathsf T}+4\,\mathrm{Id}.
                                                                    \tag{6}
$$
An identical pair has four common cells and four common edges.
This explains the last correction in (6). Each rectangle
contains four cells and four edges. A cell belongs to
$(K-1)^2$ rectangles and an edge belongs to $K-1$.
By Cauchy or the maximum row and column sums,
$$
       \|I_1\|_{\rm op}\ll K,\qquad
       \|I_2\|_{\rm op}\ll K^{1/2},\qquad
       \|W^{\rm one}-W^{\rm cell}\|_{\rm op}\ll K.              \tag{7}
$$

For $c'\ne0$ and $bc'-b'c\ne0$ the only proportional forms
across the two matrices are the identical first forms.
Grid injectivity means that such inputs match precisely at
the same physical cell. The exact-one expression therefore
gives the [rank-two term](FIXED_TRIANGLES.md#1-the-square-and-its-surviving-terms)
for this matrix pair after removing independent coincidences.
The cost of that removal in $X_{de}$ is $O(K^{-2})$ even in
absolute contribution. Indeed there are $O(K^6)$ rectangle
pairs sharing a cell. On fixing both rectangles each independent
equality determines the field direction $[m:n]$ and hence
$O_C(1)$ possible primitive pairs. Apply the weight $K^{-8}$
of (1). We used the
[bounded-lift count](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs)
and nonzero grid entries. Thus the mean-square conclusion
holds for the actual rank-two terms over the rows with $c'\ne0$ and
$bc'-b'c\ne0$ as well. If the second rows are proportional, there may
be additional matches at different cells. Equations (1)–(5)
always refer to the stated physical-cell tests.

## 3. A short average at the first scalar

Write $\int F\,d\nu=\mathbb E_{de}J^{-2}\sum_{\mathcal B}F$.
The mass is bounded, and remains bounded if we enlarge to a
full integer box of side $O(J)$ without the primitivity condition.
Use
$$
 D_T=4K^{-4}\sum_R q_R(s,t),\quad Z_T=|D_T|+K^{-1},\qquad
 A_T=\|C_{s,t}\|_2^2.
$$
The norm here sums over all cells without division. We need
$$
 \int |D_T|^4\,d\nu\ll K^{-2},\qquad
 A_T\ll K^2 Z_T^{3/2},\qquad
 \left(\int A_T^2\,d\nu\right)^{1/2}\ll K^{5/4}.                \tag{8}
$$
These bounds hold for any invertible $T$, also on the enlarged
box. The input is the [fourth moment (4)](FIXED_TRIANGLES.md#2-a-fourth-moment-for-parallel-pairs),
whose argument uses [Fouvry, Kowalski, Michel and Sawin,
Theorem 2.4, version 4](https://arxiv.org/pdf/2511.09459v4#page=14).
The sum of fourth powers over $(\lambda,s,t)$ with both
scalars distinct and nonzero is $O(K^6)$. Each triple occurs
a bounded number of times, since $\lambda$ has boundedly many
denominator lifts, and then $s,t$ determine the pair modulo
$p$ by invertibility. Division by $PJ^2$ gives the first
bound.

For the second, recall the [anchored estimate](FIXED_TRIANGLES.md#7-the-two-partial-matches).
For active scalars put $B_{xy}=f(sL(x,y))f(tL(x,y))$.
Restoring repeated rows and columns gives
$K^{-4}\|BB^{\mathsf T}\|_F^2\ll Z_T$ and
$$
 C_{s,t}(x,y)=K^{-2}B_{xy}(BB^{\mathsf T}B)_{xy}+O(K^{-1}).
$$
The sum of sixth powers of singular values is at most the
$3/2$ power of the sum of fourth powers. This gives the
second bound of (8), including the repeated-coordinate error.
With excluded scalars $C_{s,t}=0$. The last bound in (8)
follows by integrating $K^4 Z_T^3$ and using Hölder.

For each denominator pair average $m$ uniformly over
$1\le m\le\lfloor CJ\rfloor$ and let $l$ be an independent
copy. The shared scalar is $s_m=vam$. Introduce
$$
 \Gamma_{RQ}=\mathbb E_m H_R(s_m)H_Q(s_m),\qquad
 \rho_{de}=K^{-6}\sum_z\sum_{R,Q\ni z}|\Gamma_{RQ}|.
$$
The key saving is
$$
                  \|\rho_{de}\|_{L^2(de)}\ll K^{-3/8}.          \tag{9}
$$
Indeed, for each denominator pair, exchange the two copies
of the scalar with the two rectangles,
$$
 \sum_z\sum_{R,Q\ni z}|\Gamma_{RQ}|^2
   = \mathbb E_{m,l}\sum_z
        \left(\sum_{R\ni z} H_R(s_m)H_R(s_l)\right)^2 .
$$
For $m\ne l$ the sum over $z$ is
$K^4\|C_{s_m,s_l}\|_2^2$. Apply (8) on the full square with
matrix $a\,\mathrm{Id}$. For $m=l$ use $O(K^6)$ and its
frequency $O(K^{-2})$. Averaging over the denominators therefore
gives $O(K^{4+5/4}+K^4)$. There are $O(K^6)$ summands on the
left. Cauchy gives $\mathbb E_{de}\rho_{de}^2\ll K^{-3/4}$.
Keeping this second moment will allow both factors of the
mean estimate to use the same denominators.

## 4. Averaging one scalar over the field

Write $H(r)$ for the column of all $H_R(r)$, and put
$$
 G=\mathbb E_r H(r)H(r)^{\mathsf T},\qquad
 \bar H=\mathbb E_r H(r)
$$
with $r$ uniform over the whole field. Uniformly for our
denominators,
$$
 |\bar H_R|\ll K^{-2},\quad
 |G_{RQ}|\ll \mathbf1_{R=Q}+K^{-2},\quad
 |(G^2)_{RQ}|\ll 1,\quad \|G\|_{\rm op}\ll K^2.                \tag{10}
$$
Indeed the [grid argument](SCALAR_RATIOS.md#31-count-the-proportional-rectangles)
makes all cell labels distinct and nonzero. A rectangle has
four singleton labels and two different rectangles have at
least one singleton in their union counted with multiplicity.
[Independence of Kloosterman translates](https://arxiv.org/pdf/1405.2293#page=17)
gives $O(p^{-1/2})$ for each such complete mean. The diagonal
uses boundedness. The last two assertions follow from the
squared row norms and the absolute row sums, respectively,
since the number of rectangles is $O(K^4)$.

Put $M_s=\mathrm{diag}(H(s))$. Before discarding $r=0,s$,
write
$$
 \widetilde C_s(r)=K^{-2}I_1^{\mathsf T}M_s H(r),\qquad
 P_s=K^{-4}M_s I_1 I_1^{\mathsf T} M_s,\qquad
 U_s=\mathbb E_r\widetilde C_s(r)\widetilde C_s(r)^{\mathsf T}.
$$
By (7), $P_s$ is positive semidefinite of operator norm
$O(K^{-2})$. Its average over the short scalar $s=s_m$ has
entries $K^{-4}W^{\rm cell}_{RQ}\Gamma_{RQ}$. For each
denominator pair, (10) thus gives
$$
 \mathbb E_m\|\mathbb E_r\widetilde C_s(r)\|_2^2
   =\bar H^{\mathsf T}(\mathbb E_m P_s)\bar H
   \ll K^{-8}K^6\rho_{de}.
$$
The two excluded values of $r$ change the mean vector by
$O(K/p)$ in Euclidean norm since each entry is bounded.
Consequently (9) implies
$$
 \left\|\mathbb E_m\|\mathbb E_r C_{s_m,r}\|_2^2
                         \right\|_{L^2(de)}\ll K^{-19/8}.       \tag{11}
$$

For the second moment use cyclicity of trace and positivity
of $G P_s G$,
$$
 \|U_s\|_F^2=\mathrm{tr}(G P_s G P_s)
    \le \|P_s\|_{\rm op}\mathrm{tr}(G^2 P_s).
$$
Bound the operator norm uniformly first. The remaining $P_s$
can now be averaged with its signs. By (10),
$$
 \mathbb E_m\|U_s\|_F^2
   \ll K^{-2}\mathrm{tr}(G^2\mathbb E_m P_s)
   \ll K^{-6} K^6\rho_{de}.
$$
Deleting the two excluded values decreases the second moment
matrix in positive semidefinite order and hence decreases its
Frobenius norm. Set $U_s^*=\mathbb E_r C_{s,r}C_{s,r}^{\mathsf T}$.
We have proved
$$
            \mathbb E_{de,m}\|U_{s_m}^*\|_F^2\ll K^{-3/8}.       \tag{12}
$$
Equivalently, two independent complete second scalars give a
small mean square for the signed inner product, even though
the common first scalar is sampled on its short interval.
We next prescribe one of the two second scalars.

## 5. One prescribed matrix and one variable row

Fix $d,e,m,n$. The partner scalar $t'$ is uniform over the
field because $m$ is a unit. First use $W^{\rm cell}$. Then
$$
 |\mathbb E_\theta Y_{mn}|
    \le \sqrt{A_T}\,\|\mathbb E_r C_{s_m,r}\|_2,\qquad
 \mathbb E_\theta |Y_{mn}|^2
    = C_{s,t}^{\mathsf T}U_s^* C_{s,t}\le A_T\|U_s^*\|_F .
$$
For each denominator pair, Cauchy in $(m,n)$ gives
$$
 |\mu_{de}|^2\ll
   \left(J^{-2}\sum_{\mathcal B} A_T\right)
   \left(\mathbb E_m\|\mathbb E_r C_{s_m,r}\|_2^2\right),
$$
since each $m$ occurs $O(J)$ times. By (8) the first factor
has $L^2(de)$ norm $O(K^{5/4})$. Apply Cauchy in the
denominators with (11) to obtain the first bound of (2),
$O(K^{5/4-19/8})=O(K^{-9/8})$. Similarly (8) and (12) give
$$
 \int\mathbb E_\theta |Y_{mn}|^2\,d\nu
                 \ll K^{5/4-3/16}=K^{17/16}.                  \tag{13}
$$

To handle $W^{\rm one}$, the difference at $t'=r$ is
$\mathbf1_{r\ne0,s}\,u^{\mathsf T}H(r)$ with
$$
 u=K^{-4}M_s(W^{\rm one}-W^{\rm cell})q(s,t),\qquad
 \|u\|_2\ll K^{-4}K K^2=K^{-1}.
$$
By (10), $\|\bar H\|_2\ll1$ and the two omitted values change
this vector by $O(K^2/p)$. Thus the difference has mean
$O(K^{-1})$ and second moment at most
$u^{\mathsf T}G u\ll1$. Both bounds suffice to retain the
first part of (2) and (13).

Now center each $Y_{mn}$ by its own partner mean. For two
different field directions $[m:n]\ne[r:l]$, the map
$$
 \theta\longmapsto
  \big(v(b'm+c'n),v(b'r+c'l)\big)
$$
is bijective. The two centered summands therefore have zero
covariance. No joint independence of three or more evaluations
is needed. Group the pairs by their field direction. Each
group has bounded size by primitivity and the bounded-lift
count of Section 2. Cauchy within each group yields
$$
 \begin{aligned}
 \mathbb E_{de}\operatorname{Var}_\theta X_{de}
   &\ll J^{-4}\mathbb E_{de}\sum_{\mathcal B}
                            \mathbb E_\theta |Y_{mn}|^2\\
   &\ll J^{-2}K^{17/16}=K^{-47/16}.
 \end{aligned}
$$
This proves (2).

## 6. What remains at one prescribed row

For $\ell=\theta_0+\mathbb F_p w$ with $w\ne0$, $t'$ is
still uniform on the line unless $w\cdot(m,n)=0$. Write
$Y_{mn}^\circ=Y_{mn}-\mathbb E_\theta Y_{mn}$. Exactly,
$$
 D_\ell(\theta_0):=\mathbb E_{\theta\in\ell}X_{de}(\theta)-\mu_{de}
       =J^{-2}\sum_{\substack{(m,n)\in\mathcal B\\w\cdot(m,n)=0}}
                          Y_{mn}^\circ(\theta_0).              \tag{14}
$$
The sum is over at most one group. There are $O(K^6)$ pairs
of rectangles sharing a cell, so $|Y_{mn}|\ll K^2$. This gives
(3). When $c'$ is fixed, $w=(1,0)$ works and the sum is empty.

Each primitive pair selects exactly one line through $\theta_0$.
Summing (14) over the $p+1$ lines gives the pointwise inversion
$$
 \boxed{X_{de}(\theta_0)-\mu_{de}
                      =\sum_{\ell\ni\theta_0}D_\ell(\theta_0).} \tag{15}
$$
There is a saving for the sum of **squares** even with both
matrices prescribed. Uniformly for $c'\ne0$,
$$
     \mathbb E_{de}\sum_{\ell\ni\theta_0}|D_\ell(\theta_0)|^2
                                                    \ll K^{-3/2}. \tag{16}
$$
Indeed, for the cell weight $|Y_{mn}(\theta_0)|^2\le A_T A_{S_{\theta_0}}$.
The change of weight costs at most $O(K)$ pointwise by (7)
and $\|q\|_2\ll K^2$. Thus (8) bounds the integral of the
square for either weight by $O(K^{5/2})$. Centering costs
at most a constant times this by (13). Apply Cauchy in each
bounded group in (14) to gain $J^{-2}$ after integration.

The diagonal in the square of (15) is therefore small. For a
fixed invertible partner, an $o(1)$ bound for
$$
 \mathbb E_{de}\!\!\sum_{\substack{\ell,\ell'\ni\theta_0\\\ell\ne\ell'}}
                D_\ell(\theta_0)D_{\ell'}(\theta_0)             \tag{17}
$$
would be equivalent to $\mathbb E_{de}|X_{de}(\theta_0)|^2=o(1)$,
by (2), (15) and (16). This would more than suffice for the
signed denominator average at that pair. Cauchy alone loses
up to $p+1$ against (16). The orthogonality in Section 5
applies after moving $\theta_0$ throughout the plane. It gives
no such cancellation at one specified point.

### 6.1. Small integer determinants at a prescribed row

One part of (17) admits an absolute estimate after taking
the signed rectangle sums. For $u=(m,n)$ put
$Z_u^\circ=J^{-2}Y_{mn}^\circ(\theta_0)$ and write
$\Delta(u,w)=m w_2-n w_1$ over the **integers**. In the
expansion of (17) we sum $Z_u^\circ Z_w^\circ$ over precisely
the pairs with $p\nmid\Delta(u,w)$. For $1\le H<p$,
$$
 \boxed{\displaystyle
 \mathbb E_{de}
 \sum_{\substack{u,w\in\mathcal B\\0<|\Delta(u,w)|\le H}}
 |Z_u^\circ Z_w^\circ|
 \ll H K^{-3/2}\log(2K)+H^{1/2}K^{-9/8}.}                    \tag{17a}
$$
In particular the entire range $0<|\Delta|\le K^{3/2-\delta}$
costs $o(1)$ for fixed $0<\delta<3/2$ with both matrices
prescribed, uniformly in the choice of primitive pairs.

To prove this, divide the vectors into dyadic shells
$\mathcal B_R$ with $R\le |u|<2R$ in Euclidean length,
$1\le R\ll K^2$. Put
$$
 b_R^2=\mathbb E_{de}\sum_{u\in\mathcal B_R}|Z_u^\circ|^2.
$$
The individual square estimate in the proof of (16), before
grouping, and the pointwise bound $|Z_u^\circ|\ll K^{-2}$
give
$$
 \sum_R b_R^2\ll K^{-3/2},\qquad
 b_R\ll\min(K^{-3/4},R K^{-2}).
$$
For $u$ of length in $[r,2r)$, a partner of length in
$[R,2R)$ with $|\Delta|\le H$ lies within angle
$O(H/(rR))$ of the line through $u$. Directions modulo $\pi$
in the second shell are separated by $\gg R^{-2}$. Indeed
distinct primitive vectors with positive first coordinate
have nonzero integer determinant. Hence there are at most
$O(1+H R/r)$ partners. The reverse degree bound is
$O(1+H r/R)$.

For $r\le R$ apply Cauchy over the incident pairs and the
denominators. The two degree bounds give a contribution
$$
 \ll b_r b_R\sqrt{(1+H R/r)(1+H r/R)}
 \ll b_r b_R\big(H+\sqrt{H R/r}\big).
$$
The $H$ term sums to $O(H\log(2K)\sum b_R^2)$ by Cauchy.
For the other term split the first sum at $r=K^{5/4}$,
$$
 \sum_r b_r/\sqrt r\ll K^{-13/8},\qquad
 \sum_R b_R\sqrt R\ll K^{1/4}.
$$
These are geometric sums on the dyadic scales. Their product
times $\sqrt H$ gives the second term of (17a). This step
accounts for a short vector having many longer neighbors.
The same estimate holds with $0<|\Delta|\le H$ replaced by
$$
       0<\min_{j\in\mathbb Z}|\Delta-jp|\le H,\qquad H\le p/2.
$$
Indeed $|\Delta|\ll K^4$ so there are only boundedly many
possible $j$. For $j\ne0$ we have $|\Delta|\ge p/2$ and both
vectors have length $\asymp K^2$. Given $u$ and one integer
determinant, all solutions $w$ differ by integer multiples of
$u$ by primitivity. There are $O(1)$ in the box. Both degrees
are therefore $O(H)$, costing only $O(H K^{-3/2})$ in total.

There is also a bound for an arbitrary set
$E\subset\mathbb F_p^\times$, with no spacing condition,
$$
 \mathbb E_{de}
 \sum_{\substack{u,w\in\mathcal B\\\Delta(u,w)\bmod p\in E}}
 |Z_u^\circ Z_w^\circ|
 \ll |E| K^{-9/8}.                                             \tag{17b}
$$
In the two shells $r\le R$ each residue lifts to $O(1)$
integer determinants. The same integer-line count bounds
the two degrees by $O(|E| R/r)$ and $O(|E|)$ respectively.
The contribution is $O(|E| b_r b_R\sqrt{R/r})$. Sum using
the same two geometric sums. Exchanging the vector lengths
uses $-E$ of the same size.

## 7. The original arithmetic lists

Here both second rows are drawn from the prime-coefficient
list, with no field average. Write $L_A=\log(2A)$. We give
the proof with the logarithmic saving. The number of primes
in each diagonal range is $O(A/L_A)$, by the elementary
bound from the product of primes in $(N,2N]$ dividing
$\binom{2N}{N}\le4^N$. There are $O(A^3/L_A^2)$ matrices
and at most $O(A^2/L_A)$ partners of any one matrix.

By Cauchy and (7), for either choice of $W$,
$$
               |Y_{mn}|\ll A_T+A_S+K.
$$
The last term costs $O(A^3 K/L_A^3)$ after summation since
$|\mathcal B|/J^2\ll A^{-2}$. To sum $A_T$, map
$$
             (T,m,n)\longmapsto(j,k)=(am,bm+cn).
$$
We have $1\le j\le 2CJ$, $|k|\le 8CJ$, and we can drop
$k=0$ and $j=k$ since $A_T=0$ there. The image weight is
$F(j,k)=\|C_{vj,vk}\|_2^2$. By (8) on this enlarged box
with the identity matrix,
$$
 \|F\|_{8/3}\ll K^{5/4}
 \quad\text{for the measure }\quad
 \mathbb E_{de} J^{-2}\sum_{j,k}.
$$
Indeed $F^{8/3}\ll K^{16/3} Z^{4}$ and the fourth moment of
$Z$ is $O(K^{-2})$.

Let $U(j)$ count primes $a$ in the first range dividing $j$,
and $V(j,k)$ primes $c$ in the second range dividing **both**
$j$ and $k$. The number of lifts of $(j,k)$ satisfies
$$
           N(j,k)\ll U(j)\big(A/L_A+A V(j,k)\big).             \tag{18}
$$
In fact, $a$ fixes $m=j/a$. If $c\nmid m$, then $bm=k\bmod c$
fixes $b$ in $[0,c)$, hence also $n$. If $c\mid m$ it must
divide both $j$ and $k$, and there are at most $c$ choices
of $b$.

The distinct prime ranges allow us to bound the multiplicities
in mean without any divisor-function loss. In the same box,
$$
 J^{-2}\sum_{j,k}U(j)^2\ll L_A^{-1},\qquad
 J^{-2}\sum_{j,k}U(j)^2 V(j,k)^2\ll (A L_A^2)^{-1}.            \tag{19}
$$
For the first sum each $[a_1,a_2]$ (least common multiple)
costs its reciprocal by counting its nonzero multiples in $j$.
The sum of these reciprocals is
$O(1/L_A+1/L_A^2)$ by separating the diagonal. In the second
sum $[c_1,c_2]$ is coprime to $[a_1,a_2]$ and divides both
coordinates. Its additional cost is its reciprocal squared,
whose sum is $O(1/(A L_A)+1/(A L_A)^2)$. This proves (19).

Since $U$ and $UV$ are nonnegative integers their $8/5$ powers
are bounded by their squares. Thus (18) and (19) give
$$
 \|N\|_{8/5}\ll A L_A^{-13/8}+A^{3/8} L_A^{-10/8}
                       \ll A L_A^{-13/8}.
$$
Hölder with $F$ now bounds the sum of $\int A_T\,d\nu$
over all $T$ by $O(A K^{5/4} L_A^{-13/8})$. Multiplication
by the partner count proves (5), using symmetry in $T,S$.

**Priority for independent equalities.** The same bound in
(5) holds after discarding all terms with an equality between
independent forms. We show that this removal costs at most
$$
               O(A^3 K)                                        \tag{20}
$$
in absolute contribution, absorbed in (5) since $A\le K^2$.
For $A\le K$ use Section 2's count of $O(K^{-2})$ per matrix
pair, hence $O(A^5/K^2)$ overall. That count for independent
equalities alone works even if the second forms are proportional.

For $A\ge K$, fix active scalars. An equality involving
different physical cells has at most $K^2$ choices for the
two cells combined, by injectivity of $L$. Two specified
distinct cells belong together to $O(K)$ rectangles. If the
equality is internal to one rectangle, the other rectangle
has $O(K^2)$ choices to share a cell with it. For an equality
across the rectangles, write the two cells as $z,w$. If the
first rectangle contains $w$ as well, the same count applies.
Otherwise choose that rectangle through $z$ in $O(K^2)$ ways,
then a cell of it and a rectangle containing that cell and
$w$ in $O(K)$ ways. In all cases there are $O(K^5)$ rectangle
pairs, giving $O(K)$ in $Y$ and $O(A^3 K)$ overall.

At the same physical cell the only possible independent
coincidence is $t=t'$, by the exclusions in $q$. Fix $T,m,n,c'$.
Then $b'm+c'n=bm+cn\bmod p$ allows at most one $b'$ in
$[0,c')$. There are $O(A)$ such partners and $|Y|\ll K^2$
even with absolute values inside the rectangle sum. The cost
is $O(A^3 A\, A^{-2} K^2)=O(A^2 K^2)$, proving (20).
In particular, for nonproportional second rows we may impose
the earlier priority rule on the exact-one class. This count
uses only field injectivity and does not extend the rational
grid-scaling argument to unbounded coefficients.

## 8. Finite checks and a prescribed pair

The [calculation](checks/shared_cells.py) uses the first prime
above $K^4$, $g=1$, positive primitive pairs up to
$\lfloor J/8\rfloor$ in each coordinate and
$$
          T=\begin{pmatrix}2&0\\0&5\end{pmatrix},\qquad
          S=\begin{pmatrix}2&0\\1&7\end{pmatrix}.
$$
These are in the [earlier eight-matrix list](FIXED_TRIANGLES.md#8-numerical-and-formal-checks).
The [archive](checks/shared_cells.csv) includes the factor 16
for one ordered pair. The first three signed sums average
over $d,e$ at these prescribed matrices. They count all
rectangle pairs, weight by shared cells, or require exactly
one common cell, respectively. All use the zero convention
in $q$ before giving priority to independent equalities.

| $K$ | Primitive pairs | Full cross term | Cell weight | Exactly one |
| --- | --- | --- | --- | --- |
| 5 | 7 | $-0.001867$ | $-0.000756$ | $-0.001910$ |
| 7 | 23 | $-0.000277$ | $0.000818$ | $-0.000486$ |
| 9 | 63 | $-0.000155$ | $-0.000218$ | $-0.0000757$ |
| 10 | 91 | $0.00007104$ | $0.00009782$ | $0.00002995$ |

For $K\le7$ the last five columns of the archive concern
the exact-one test. The complete partner mean and standard
deviation use $16\mathbb E_{de}X_{de}(\theta)$. The column
`rms_line_sd` takes the standard deviation over $\theta$
**before** averaging its square over $d,e$, then takes the
square root. The last two columns evaluate (16) and (17) at
the prescribed row $(1,7)$, multiplied by $16^2$.

| $K$ | Partner mean | Partner standard deviation | Line squares | Cross terms between lines |
| --- | --- | --- | --- | --- |
| 4 | $0.000176$ | $0.004946$ | $2.292\cdot10^{-4}$ | $-1.837\cdot10^{-5}$ |
| 5 | $-0.0000474$ | $0.001400$ | $6.982\cdot10^{-5}$ | $3.382\cdot10^{-5}$ |
| 6 | $-0.00000426$ | $0.000535$ | $5.920\cdot10^{-5}$ | $9.165\cdot10^{-9}$ |
| 7 | $0.00000720$ | $0.000338$ | $1.510\cdot10^{-5}$ | $5.845\cdot10^{-6}$ |

At $K=7$ the two overlap tests even give opposite signs. The
cross terms in the second table have both signs across this
small sample. Their size at larger $K$ remains undetermined.

The [tests](checks/test_shared_cells.py) compare the incidence
formula with sets of cells, the signed weights with direct
expansion, and the grouped variance and line means with full
enumeration. They also check the covariance exchange, the
determinant grouping and degree bounds on a box with both
signs of the second coordinate, the arithmetic lift count
and small rows of the archive.
[MixedSharedCells.lean](BitstringSieve/MixedSharedCells.lean)
verifies the incidence identities, covariance exchange, a
Frobenius inequality, pairwise independence, the variance
inequality for bounded groups, the affine line calculation
and inversion, and normalization and exponent identities.
The analytic inputs, moment bounds and asymptotic deductions
remain outside Lean. From this directory run

```text
python -B checks/shared_cells.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

For the fixed-list problem I would next study the bulk of
(17) for the displayed matrices. One concrete target is the
signed sum at determinants comparable to the maximum in
the box. These directions are separated in angle and have
bounded multiplicity per vector at a given determinant. The
missing step is cancellation over many different determinants.
A bound for this range would still leave the other ranges,
other terms in the [triangular square](FIXED_TRIANGLES.md)
and the prime-tuple problem open.
