# Two large roots of the same arithmetic matrix

The [previous criterion](ROW_ENERGY_TAIL.md#6-next-question)
asks about a product of two tail cubes at different roots of
the **same** matrix. There are two results here.

* The cube of the mean row energy has bounded arithmetic
  average. This gives a joint upper-tail estimate (5) and
  bounds the previous two-root statistic $P_2$ by
  $O(K^{7/4+5\epsilon/2})$ in expectation. The sufficient
  exponent $6/5-2\epsilon$ on $\Omega$ remains open.
* In the signed one-private-row problem we can keep track of
  **which pairs interact**. The resulting weighted two-root
  bound improves the unrestricted estimate for the signed sum
  from $O(K^{13/160})$ to $O(K^{11/420})$ in (18), using a
  tenth moment of one edge. Equations (14)–(16) and (19)
  restrict a possible obstruction to pairs of large
  roots with comparable energies and aligned correlations
  through other rows.

The signed exponent here is still positive. The
[shifted moment argument](ALIGNED_EDGES.md) proves the
selected estimate (20) for small fixed $\epsilon$ and
gives a power saving for the signed sum. Section 5 measures
joint tails and the effect of deleting the edge shared by
both roots for $5\le K\le10$.

## 1. Sample and pair statistics

Use the [arithmetic law and active vectors](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction).
Here $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$I=[K,2K)\cap\mathbb Z$. The coprime denominators
$d,e\in(K^2,2K^2]$ with $(de,1080p)=1$ are uniform.
Take a uniform sign $\sigma$ and $\tau$ uniform in
$(e/d)(\mathbb F_p^\times)^2$, with $\gamma=2\sigma g_0/(1080e^3)$.
For a primitive vector $b$ and role $j=t,r$ write
$$
 M(x,y)=f(\gamma s(b)\tau(y-\tau x))f(\gamma j(b)\tau(y-\tau x)),
 \quad G=MM^{\mathsf T}/K,\quad d_x=(G^2)_{xx}.
$$
The normalized rank-two Kloosterman trace gives $|M|\le4$.
Set the matrix to zero on grids with repeated or zero labels
$\tau(y-\tau x)$, retaining their probability. Define
$$
 \int Z=K^{-4}\mathbb E_\omega\sum_{b,j} Z_{bj}(\omega),
 \qquad \overline{w}=K^{-1}\sum_{x\in I} w_x .
$$
Both measures have bounded mass. Every pair of roots below
shares the same $\omega=(\gamma,\tau)$, vector and role.

For one matrix let
$$
 A=\overline d,\qquad H_4=\overline{d^4},\qquad
 B=K^{-1}\operatorname{tr}G^3,\qquad D=\sum_{x\ne y}G_{xy}^4.
$$
The variables $x,y$ in entries of $G$ both designate rows.
We use the [cycle and entry bounds](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate)
and the [sampled fourth moment](ROW_ENERGY_TAIL.md#1-two-positive-moments)
$$
 \int B+\int D+\int\overline{d^2}\ll1,\qquad
 \int B^2\ll K^{4/5},\qquad \int H_4\ll K^{3/4}.                \tag{1}
$$

## 2. A joint tail from a cube of the mean

### 2.1. Controlling the negative part before transfer

For $x\ne a$ put
$$
 z_{xa}=G_{xa}^2,\quad
 r_{xa}=z_{xa}-K^{-2}\sum_{c\in I} M(x,c)^2M(a,c)^2,\quad
 R_x=\sum_{a\ne x}r_{xa},\quad S=\overline R .
$$
Pointwise $0\le d_x-R_x\ll1$, so $S\ge-C$ and $A\le S+C$.
I obtain
$$
                         \boxed{\int A^3\ll1.}                   \tag{2}
$$
This is a cube taken **after averaging the roots**.

Use complete matrices with
$M(x,c)=f(u(x+\lambda c))f(v(x+\lambda c))$. Write
$\mathbb E_c$ for $p^{-3}$ times the sum over
$\lambda uv(u-v)\ne0$, without the grid test. We need
$$
             \mathbb E_c S^2\ll K^{-2},\qquad
              |\mathbb E_c S^3|\ll K^{-2}.                      \tag{3}
$$
Each $S$ sums ordered rectangles with unequal rows and
unequal columns, divided by $K^3$. For $m=2,3$ the expansion
has $2m$ row slots and $2m$ column slots. If there is no
physical cell of multiplicity one, every row label and every
column label must occur at least twice among their respective
slots. There are $O(K^{2m})$ such lists. Otherwise the
unnormalized complete sum costs $O(p^2)$ by the
[singleton argument](ROW_ENERGY_TAIL.md#21-complete-sums-and-sections)
using [Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18).
This suffices for $m=2$, giving
$O(K^{-6}(K^4+K^8p^{-1}))$.

For $m=3$ fix the six valid row slots. Off $O(K^5)$
exceptional column lists the complete sum costs $O(p^{3/2})$.
Indeed each of the six column positions is incident to two
distinct row labels. In the extension-field second moment
the two triples fail to give a singleton affine map in any
one position for at most $O(q^3)$ pairs of triples. In
transposed coordinates the unordered slope sets must agree,
and equality of shift pairs fixes the second direction up to
sign. For the other pairs the six square-root savings give in total
$O(q^6(q^3+q^6q^{-3}))=O(q^9)$ over all six column variables.
This is the same [fixed-section argument](PRIVATE_ROW.md#6-a-third-moment-with-one-row-fixed)
with the two incident labels allowed to differ from position
to position. Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter one to the 24 phases and twist 12 as
in the [cycle calculation](PRIVATE_ROW.md#22-completing-the-simple-six-cycle).
The weight-four locus has dimension at most five and
uniformly bounded degree. Thus the cubic estimate in (3)
costs
$$
          \ll K^{-9}(K^6+K^{11}p^{-1}+K^{12}p^{-3/2}).
$$
In particular, boundedness below now suffices to handle
the sign. Pointwise $S_+^3\le S^3+CS^2$ since $S\ge-C$.
By (3), $\mathbb E_c S_+^3\ll K^{-2}$. The
[short-denominator transfer](PRIVATE_ROW.md#23-returning-to-the-original-sample)
costs $O(K^2)$ on this nonnegative function. It gives (2)
using $A^3\ll 1+S_+^3$. The second moment in (3) is where
averaging the roots first matters.

### 2.2. Two distinct roots

For $t>0$ let $\rho(t)=K^{-1}\#\{x:d_x>t\}$ at the fixed
matrix. Then
$$
 \rho(t)\le\min(A/t,H_4/t^4),\qquad
 \int\rho(t)^2\le t^{-7/2}\int A^{3/2}H_4^{1/2}
                      \ll K^{3/8}t^{-7/2}.                     \tag{4}
$$
The first bound in (4) was used to powers $3/2$ and $1/2$.
The ordered, distinct pair tail with unequal cutoffs therefore
satisfies
$$
 \boxed{\int K^{-2}\sum_{x\ne y}
   \mathbf1_{d_x>s}\mathbf1_{d_y>t}
      \ll \frac{K^{3/8}}{(st)^{7/4}} .}                         \tag{5}
$$
Indeed including the diagonal gives $\int \rho(s)\rho(t)$
and Cauchy applies. For $s=t$ one may also take the minimum
with $O(1)$, $O(t^{-2})$ and $O(K^{3/4}t^{-4})$ from (1).
The same bounds apply to the positive tails of $R_x$.

For the previous $P_2$ let $T=K^{11/20+\epsilon}$.
The weights satisfy $0\le w_x\le d_x^3\mathbf1_{d_x\le T}$.
By Hölder over the roots,
$\overline w\le T^{5/4}\overline{d^{7/4}}
 \le T^{5/4} A^{3/4} H_4^{1/4}$. Hence
$$
 \mathbb E_\omega P_2\le\int(\overline w)^2
 \ll K^{3/8} T^{5/2}=K^{7/4+5\epsilon/2}.                      \tag{6}
$$
Using only the single-root fourth moment here gives
$O(K^{3/4}T^2)$. The gain in (6) still leaves a gap to
[the sufficient estimate on $\Omega$](ROW_ENERGY_TAIL.md#6-next-question).
The next argument uses the interaction of the two roots
before applying any unweighted tail bound.

## 3. Keeping the interaction between the roots

Write $W=G-\operatorname{diag}G$ and, for $x\ne y$, define
$$
 U_{xy}=(W^2)_{xy}=\sum_{a\ne x,y}G_{xa}G_{ay},
 \quad a_{xy}=\sum_{a\ne x,y}G_{xa}^2=d_x-G_{xx}^2-z_{xy}.
$$
Thus $U_{xy}$ measures agreement through the other rows.
The individual lengths $a_{xy},a_{yx}$ exclude the direct
edge. By Cauchy $|U_{xy}|^2\le a_{xy}a_{yx}\le d_xd_y$.
The quantity to estimate is
$$
 L=K^{-1}\sum_{x\ne y} z_{xy}|U_{xy}|^2,\qquad
 \boxed{\int L\ll K^{13/50}.}                                   \tag{7}
$$
This normalization uses $K^{-1}$ for the two indices together.

### 3.1. Return to the signed sum

For the [original sum $\mathcal T$](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction)
with one private row shared and the column triples disjoint,
I claim, for any sample event $E$,
$$
 |\mathcal T(E)|\ll K^{-1}
  +K^{-1/10}\left(1+\int\mathbf1_E L\right)^{1/2}.               \tag{8}
$$
Here $E$ need not involve any row statistics. This works
with the same arbitrary bounded anchor weights as before.

Use the [coloring and matrix reduction](PRIVATE_ROW.md#4-cancellation-across-the-common-row).
For clarity let $H=K^{-1}M[:,Y]M[:,Y]^{\mathsf T}$ with
$Y$ one random column color class. For each vector and role
the majorizing matrix is the compression of a constant times
$Q=K^{-1}G\circ H^2$, with $\circ$ denoting entrywise product.
We first show
$$
    K\,\mathbb E_{\rm colors}\|Q\|_F^2
                 \ll 1+\overline{d^2}+D/K+L.                    \tag{9}
$$
In fact write $H=G/6+J$ and $e_x=\sum_a J_{xa}^2$.
Each entry of $J$ is the mean of $K$ independent centered
bounded variables under the colors. Expanding the fourth
power gives $\mathbb E_{\rm colors}J_{xa}^4\ll K^{-2}$, so
$\mathbb E_{\rm colors} e_x^2\ll1$. By Cauchy, the squares
of the entries of $GJ,JG,J^2$ are at most
$d_xe_y,e_xd_y,e_xe_y$ respectively. It follows that
$$
 \mathbb E_{\rm colors}|(H^2)_{xy}|^2
          \ll |(G^2)_{xy}|^2+1+d_x+d_y.
$$
After multiplication by $G_{xy}^2$ and summation divided by
$K$, the last three terms cost $O(1+\overline{d^2})$.
The diagonal of the first costs $O(\overline{d^2})$ by
$G_{xx}\le16$. For the other entries use
$$
            (G^2)_{xy}=U_{xy}+(G_{xx}+G_{yy})G_{xy}.
$$
The direct term costs $O(D/K)$, proving (9).

To see the normalizations in (8), denote by $C,C'$ the two
colored second moment matrices of the private-row vectors.
The squared triangle inequality with the bounded vector mass,
the compression bound and (9) give
$$
 \mathbb E_{\omega,{\rm colors}}\mathbf1_E
           (\|C\|_F^2+\|C'\|_F^2)
      \ll K^{-1}\left(1+\int\mathbf1_E L\right)
$$
by (1). The squared common-row inner product integrated over
the two anchors equals $\operatorname{tr}(CC')$. Use
$2\operatorname{tr}(CC')\le\|C\|_F^2+\|C'\|_F^2$.
The other two rectangle sums contribute at most a constant
times $\mathcal B=1+K^{-4}\sum_{b,j}B_{bj}$ after Cauchy
over the anchors by [the separate rectangle bound](PRIVATE_ROW.md#32-the-two-remaining-rectangle-sums).
Now use Cauchy over samples and colors with
$\mathbb E\mathcal B^2\ll K^{4/5}$. Restoring cleanliness
costs $O(K^{-1})$ as in the
[original reduction](PRIVATE_ROW.md#31-restoring-cleanliness-costs-little).
This yields (8).

### 3.2. A five-factor inequality

Use the following elementary factorization for one pair,
writing $z=z_{xy}$ and $u=U_{xy}$. If $u^2\le\theta^2 ab$,
with $a,b,\theta\ge0$, then
$$
 (z u^2)^{10}\le
 \theta^{14}(z^2)^4 (u^2)^3 (z a^3)(z b^3)(a^4 b^4).           \tag{10}
$$
Indeed, remove $(u^2)^3$ and use the length bound seven
times. In the application $a=a_{xy}$ and $b=a_{yx}$.
One can always take $\theta=1$.

The sum of the second factor's base $u^2$ is bounded by
$$
 \sum_{x\ne y} U_{xy}^2\le\operatorname{tr} W^4
      \le16\operatorname{tr}G^4\le16(KB)^{4/3}.                \tag{11}
$$
For the middle inequality use the triangle inequality for the
Schatten 4-norm and $\sum_x G_{xx}^4\le\operatorname{tr} G^4$
by convexity in an eigenbasis. The last inequality follows
from the nonnegative eigenvalues of $G$. For the remaining
factors,
$$
 \sum_{x\ne y}z_{xy}^2=D,\qquad
 \sum_{x\ne y}z_{xy} a_{xy}^3\le\sum_x d_x^4=K H_4,\qquad
 \sum_{x\ne y} a_{xy}^4 a_{yx}^4\le K^2 H_4^2.
$$
The same bound $K H_4$ applies in the reverse orientation.
Use Hölder over ordered pairs with reciprocal exponents
$4/10,3/10,1/10,1/10,1/10$ in (10). For any set of pairs
on which the indicated angle bound holds, its portion
$L_{\rm set}$ satisfies
$$
 L_{\rm set}\ll
  \theta^{7/5} K^{-1}D^{2/5}(KB)^{2/5}(K H_4)^{2/5}
  =\theta^{7/5} K^{-1/5} D^{2/5}(B^2)^{1/5} H_4^{2/5}.         \tag{12}
$$
Hölder over matrices with exactly these last three powers
and (1) now give
$$
 \int L_{\rm set}\ll
   \theta^{7/5}K^{-1/5+(4/5)/5+(3/4)(2/5)}
    =\theta^{7/5}K^{13/50}.
$$
This proves (7) and, using (8),
$$
              \boxed{|\mathcal T(E)|\ll K^{3/100}.}             \tag{13}
$$
The gain over the previous bound comes from keeping
$|U_{xy}|$ in (10) long enough to use (11).

## 4. Which pairs can still matter

Fix $0<\epsilon<1/20$. Below $a=a_{xy}$, $b=a_{yx}$
and $u=U_{xy}$. Keep only pairs satisfying all of
$$
\begin{gathered}
 \max(d_x,d_y)\le K^{11/20+\epsilon},\\
 K^{-2/5-\epsilon}< z_{xy}< K^{-6/5+\epsilon} |u|^2,\\
 |u|> K^{-3/70-\epsilon}\sqrt{ab},\qquad
 \min(a,b)> K^{-1/5-\epsilon}\max(a,b).
\end{gathered}                                                    \tag{14}
$$
Call their portion of $L$ the sum $L_*$.
Then
$$
 \boxed{\int(L-L_*)\ll K^{1/5-3\epsilon/10}.}                   \tag{15}
$$
Here is the cost of each deletion.

* On the side $d_x\ge d_y$ we have $|u|^2\le d_x^2$.
  Summing $z_{xy}$ over $y$ costs at most $d_x$. The
  contribution with $d_x>K^{11/20+\epsilon}$ is at most
  $K^{-11/20-\epsilon}\int H_4\ll K^{1/5-\epsilon}$.
  Exchange the roots for the other side.
* For small $z$ use (11). By (1),
  $\int B^{4/3}\le(\int B)^{2/3}(\int B^2)^{1/3}\ll K^{4/15}$.
  Thus $\int K^{-1}\sum_{x\ne y}U_{xy}^2\ll K^{3/5}$,
  enough with the factor $K^{-2/5-\epsilon}$.
* When $z\ge K^{-6/5+\epsilon}|u|^2$ use
  $z|u|^2\le K^{6/5-\epsilon}z^2$ and $\int D\ll1$.
* For a small angle factor apply (12) with
  $\theta=K^{-3/70-\epsilon}$. The resulting exponent is
  $1/5-7\epsilon/5$.
* When $b\le t a$ use (10) with $\theta=1$ and
  $z b^3\le t^3 z a^3$. Both row factors can use the
  same bound $K H_4$. This gains $t^{3/10}$ in (12).
  With $t=K^{-1/5-\epsilon}$ the exponent becomes
  $1/5-3\epsilon/10$. Reverse the orientation as needed.

In particular (14) forces $|u|>K^{2/5-\epsilon}$ and hence
$\sqrt{ab}>K^{2/5-\epsilon}$. Both residual energies exceed
$K^{3/10-3\epsilon/2}$ by the ratio test. The self term
and the edge $z_{xy}$ are bounded, so both roots are large
even after deleting their common edge.

Take $E_*$ from the
[three-statistic reduction](PRIVATE_ROW.md#11-three-statistics-of-the-same-sample).
Its complement costs $O(K^{-1/20})$. Equations (8) and (15)
give the more focused criterion
$$
 \boxed{|\mathcal T(\mathrm{all})|
 \ll K^{-3\epsilon/20}
       +K^{-1/10}\left(\int\mathbf1_{E_*}L_*\right)^{1/2}.}      \tag{16}
$$
It would suffice to save any fixed power below $K^{1/5}$
in this last integral. The gap between $13/50$ and $1/5$
is $3/50$. These restrictions apply to a positive majorant
after averaging the anchor variables. They do not change
the shape weights.

### 4.1. A further gain from the tenth moment of one edge

The lower cutoff on $z$ in (14) suggests using a higher
entry moment to remove the opposite extreme too. Put
$D_{10}=\sum_{x\ne y}z_{xy}^5$. Then
$$
                          \int D_{10}\ll K^{-1}.                \tag{17}
$$
In fact, for fixed distinct roots $x,y$, expand $G_{xy}^{10}$
over ten column positions in the complete family of Section 2.
Without a singleton there are $O(K^5)$ choices. The ten
independent column sums in the extension-field second
moment give $O(q^{10}(q^3+q^6q^{-5}))=O(q^{13})$ by exactly
the two-label argument of Section 2.1. The repeated use of
the **same** pair of incident rows is allowed. The 40 phases
with Tate twist 20 give a weight-four locus of dimension at
most nine by the same stratification. Thus the complete
nonnegative moment is
$$
 \mathbb E_c G_{xy}^{10}
     \ll K^{-10}(K^5+K^9p^{-1}+K^{10}p^{-3/2})\ll K^{-5}.
$$
Transfer costs $O(K^2)$ and summing the ordered pairs
costs another $O(K^2)$, proving (17). Here the no-singleton
and exceptional terms have the same order.

There is a second factorization, using $u^2\le ab$ twelve times,
$$
 (z u^2)^{21}\le z^5(z^2)^8(u^2)^9 (a^4 b^4)^3 .
$$
Apply Hölder with reciprocal exponents $1/21,8/21,9/21,3/21$
over pairs. By (11),
$$
 L\ll K^{-1} D_{10}^{1/21}D^{8/21}
                  (KB)^{4/7}(K H_4)^{2/7}.
$$
The powers of $D_{10},D,B^2,H_4$ are $1/21,8/21,2/7,2/7$
and sum to one. Use (1), (17) and then (8) to obtain the
strongest unconditional bounds here,
$$
 \boxed{\int L\ll K^{53/210},\qquad
                  |\mathcal T(E)|\ll K^{11/420}.}               \tag{18}
$$
Indeed the first exponent is
$-1-1/21+4/7+2/7+(2/7)(4/5+3/4)$.

A further necessary condition for the remaining pairs is
$$
                         z_{xy}< K^{-17/60+\epsilon}.           \tag{19}
$$
For the complementary pairs the integral of the restricted
$D$ is at most $K^{3(17/60-\epsilon)}\int D_{10}
\ll K^{-3/20-3\epsilon}$. In (12) one may restrict its $D$
factor to these pairs. This costs $O(K^{1/5-6\epsilon/5})$
in the integral of $L$, so (15) and (16) still hold when
$L_*$ includes (19). Combining the two tests for the edge,
$$
        K^{-2/5-\epsilon}<G_{xy}^2<K^{-17/60+\epsilon}.
$$
In particular the direct edge here tends to zero, while
the inner product through **other** rows must grow.
The remaining exponent gap in the weighted estimate is now
$53/210-1/5=11/210$.

## 5. Arithmetic calculation

The [calculation](checks/two_root_tail.py) enumerates the
[previous inner box](ROW_ENERGY_TAIL.md#5-arithmetic-calculation)
with $1\le m,n\le\lfloor K^2/8\rfloor$, $(m,n)=1$,
$(s,t,r)=(2m,5n,m+7n)$, $g_0=1$, and all active vectors.
Directions are exhaustive and the grouped signs and
denominators retain their exact multiplicities. Traces and
sums are evaluated in double precision. As in the previous
tables, use a uniform mean over active vectors and both roles,
and keep the original probabilities of excluded grids.
Multiply these matrix averages by $2N/K^4$ to obtain $\int$,
where $N$ is the number of active vectors.

For $X=d$ or $R$, let $m$ be the probability $X_x>T$
at a uniform root and $q$ the probability both roots exceed
$T$ for a uniform **ordered distinct pair**. The comparison
$q/m^2$ uses two independent draws of everything in the
denominator. It is not conditional on the matrix or on grid
admissibility. In the first table columns are reported for
$T=8$ on $d$ and $T=2$ on $R$.

| $K$ | $p$ | $N$ | $q$ for $d$ | $q/m^2$ for $d$ | $q$ for $R$ | $q/m^2$ for $R$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 7 | 0.00572130 | 1.95 | 0.00124096 | 39.45 |
| 6 | 1297 | 11 | 0.00346539 | 1.90 | 0.00082736 | 34.09 |
| 7 | 2437 | 22 | 0.00236595 | 1.83 | 0.00049730 | 32.28 |
| 8 | 4099 | 41 | 0.00152644 | 1.79 | 0.00031656 | 31.90 |
| 9 | 6571 | 61 | 0.00099155 | 1.78 | 0.00020021 | 32.79 |
| 10 | 10009 | 89 | 0.00065067 | 1.78 | 0.00012798 | 34.07 |

### 5.1. Deleting the edge shared by both roots

Subtract $z_{xy}$ from both $d$ values, or $r_{xy}$ from
both $R$ values. Count the fraction of previously qualifying
pairs still above the same threshold. This deletes just
one common term, retaining the self term for $d$. For $R$
the removed term can be negative, so some new pairs can also
enter. The retention columns below only count the intersection.

The column headed $L$ uses (7) with its own normalization
$K^{-1}$ for the two roots together. The final two columns
are shares of the total $L$ from the indicated joint tail
**before** deletion.

| $K$ | $d>8$ retained | $R>2$ retained | Mean $A^3$ | Mean $L$ | $L$ share for $d>8$ | $L$ share for $R>2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 41.05% | 6.07% | 37.678 | 0.65362 | 32.09% | 17.48% |
| 6 | 42.49% | 5.18% | 27.126 | 0.61035 | 24.34% | 15.59% |
| 7 | 44.19% | 4.94% | 22.045 | 0.55149 | 17.77% | 11.03% |
| 8 | 44.86% | 4.94% | 18.599 | 0.49561 | 12.38% | 8.05% |
| 9 | 45.68% | 4.69% | 16.364 | 0.44900 | 8.70% | 5.83% |
| 10 | 46.05% | 4.50% | 14.844 | 0.40917 | 6.06% | 4.16% |

At $K=10$, the marginal probability $R_x>2$ is about
$0.001938$. The original joint probability is about
$0.000128$. After the deletion, including new entrants, it
is about $0.00000637$. This explains a substantial part of
the observed clustering at that cutoff. Asymptotically
$r_{xy}$ is bounded on every grid, and the residual energies
in (14) grow. The fixed thresholds serve as diagnostics
only. Also, [the rare event is empty](ROW_ENERGY_TAIL.md#52-centered-rectangles-and-concentration)
for this box at all six sizes.

### 5.2. Archive and verification

In the [archive](checks/two_root_tail.csv), `mass` and `cubic`
are the single-root probability and truncated third moment.
The `pair` columns use the joint test and the product of
the two cubes. The `removed` columns use the new values and
the new test, including new entrants. The `retained` columns
use the original values and the intersection of the tests.
The two mean columns cube the matrix mean or its positive
part without a threshold. The last three columns use
$K^{-1}\sum_{x\ne y}z_{xy}$ times the corresponding squared
inner product inside the sum. The `weighted` column uses
$(G^2)_{xy}$, `mediated` uses $U_{xy}$, and `retained_mediated`
uses $U_{xy}$ on the intersection. The other pair columns
divide the pair sum by $K(K-1)$, so multiply by $(K-1)/K$
when comparing to a $K^{-2}$ normalization.

Run from the Lean directory. The first script writes CSV
to standard output and accepts an optional smaller maximum $K$.

```text
python -B checks/two_root_tail.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_two_root_tail.py) compare the
calculation with direct ordered enumeration, check the
length bounds and both factorizations, regenerate the first size,
and compare the single-root columns at every size and
threshold against the [one-root archive](checks/row_energy_tail.csv).

[MixedTwoRootTail.lean](BitstringSieve/MixedTwoRootTail.lean)
checks finite steps for the positive cube, ordered pairs,
edge removal, inner products, weighted squares, both
factorizations, unequal lengths and exponents. The trace
estimates, spectral argument, arithmetic averages and
asymptotic deductions are outside Lean.

## 6. Next question

The sharpest test from this calculation is (16) with
(19) included. I would estimate the fourth powers of the
**direct** Gram entries on pairs selected by the inner
product through all the other rows. Precisely, let
$D_*=\sum_{(x,y)\text{ satisfying (14), (19)}} G_{xy}^4$.
In the second factorization one can use just this restricted
$D$ factor. Keeping all other moments unchanged gives
$$
          \int\mathbf1_{E_*} L_*\ll K^{53/210}
              \left(\int\mathbf1_{E_*} D_*\right)^{8/21}.
$$
Consequently an estimate
$$
                \boxed{\int\mathbf1_{E_*}D_*\ll K^{-11/80-\delta}}
                      \qquad(\delta>0)                          \tag{20}
$$
would suffice by (16), since $(8/21)(11/80)=11/210$.
The [continuation](ALIGNED_EDGES.md#1-statement) proves (20)
for $0<\epsilon<1/72$ by controlling every pair above the
lower cutoff on $G_{xy}^2$. It also gives a direct estimate
for the unrestricted signed sum.
