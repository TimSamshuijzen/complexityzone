# Two independent directions with unrestricted short scales

Consider the [off-diagonal second moment](DIRECTION_CYCLES.md#8-the-full-family-and-the-diagonal-of-a-second-moment)
for the signed partial triples at gap two. An individual sample
has both a direction and a short denominator scale. Previously
one could discard $K^{7/6-\epsilon}$ **samples** per sample
in both orders. A single direction can already carry order
$K^2$ scales.

Here one can discard **all scales** on each of
$K^{7/12-\epsilon}$ partner **directions** per direction
in both orders. The estimate takes absolute values before
either scale average. In particular it removes the whole
equal-direction contribution and all returns to the same
triple of ratios modulo sign, at the original arithmetic weights.
There is no independence hypothesis on the three signs.

The proof uses two moment estimates of different kinds.

* After averaging the scales at a fixed direction, the sum of
  anchored squares, using joint probability masses, is $O(1)$.
  The fourth moment of a single rectangle average with two
  complete scalars gives this bound.
* Summing this quantity over the directions costs $O(K^{41/12})$,
  improving $O(K^{35/9})$. The extra input is a first absolute
  moment of the anchored weights. Interpolating with the known
  third moment also improves the old parallel-cell estimate
  to $O(K^{-19/36+o(1)})$.

Section 5 gives the precise remaining correlation and a bound
for most character twists of it. Section 6 separates cancellation
within each relative direction from cancellation across them
in the finite examples. These analytic arguments are for review.
The sum over the remaining relative directions is open.

## 1. The probability law and the estimate

Use the [anchored weights](COMMON_HEIGHTS.md#1-statement) with
fixed rational forms $s,t,r$, pairwise linearly independent,
$K$ large and $p\asymp K^4$ prime, $p\equiv1\bmod 6$.
Write $G=\mathbb F_p^\times$, $C_\tau=\tau G^2$ for the square
class of $\tau\in G$, and $I=[K,2K)\cap\mathbb Z$.
A primitive vector $b$ is in the original box of height
$O(K^2)$, from any prescribed subset. An anchor $i=(b,z)$
has $z=(x,y)\in I^2$. There are $O(K^6)$ anchors.

The coprime denominators $d,e$ are uniform in $(K^2,2K^2]$
with $(de,1080p)=1$. Independently choose a uniform sign
$\sigma$, and given $d,e$ take $\tau$ uniform in $(e/d)G^2$.
The trace scale is $\gamma=2\sigma g_0/(1080e^3)$ with the
original fixed positive $g_0$. Write $\pi_{\gamma,\tau}$ for
the resulting **joint** mass, merging coincident samples.
The class is determined by $\tau$. By the
[scale multiplicity count](DIRECTION_CYCLES.md#8-the-full-family-and-the-diagonal-of-a-second-moment),
$$
 \pi_{\gamma,\tau}\ll K^{-6},\qquad
 \sum_\gamma\pi_{\gamma,\tau}\ll K^{-4},\qquad
 \sum_{\gamma,\tau}\pi_{\gamma,\tau}=1.                    \tag{1}
$$
In the second inequality one can simply condition on the
denominators and use the coset size. We never divide by the
probability of a single direction.

At $\omega=(\gamma,\tau)$ the weight $a_i(\omega)$ is $K^{-4}$
times the sum of the 16-trace products over two ordered
rectangles sharing just $z$. The scalar $s(b)$ is used on both,
$t(b)$ on the first and $r(b)$ on the second. Use the
[15 distinct slots convention](CUBIC_LINES.md#11-the-two-copies-of-a-shape),
so the $s$ slot at $z$ is intentionally doubled. Only active
vectors and clean shapes contribute. Use zero for inadmissible
grids, where $L_\tau(v,w)=\tau(w-\tau v)$ takes a zero or
repeats a value on $I^2$.

For a nonparallel block $B=(i,i')$, $xy'-x'y\ne0$, set
$$
 M_B(\tau)=\frac{y'-x'\tau}{y-x\tau},\qquad c_B=s(b')/s(b).
$$
Omit inactive vectors. Write $h$ for the even indicator of the
reduced rational height band $(K,\lfloor\sqrt p/2\rfloor]$.
For a nontrivial cube root $\zeta$ set
$F(g)=(h(\zeta g)+h(\zeta^2g)-2h(g))/3$, extended by zero at
zero and infinity. Define
$$
 \begin{aligned}
 f_B(\tau)&=F(c_B M_B(\tau))-
       \mathbb E_{v\in C_\tau}F(c_B M_B(v)),\\
 Y_B(\omega)&=a_i(\omega)a_{i'}(\omega)f_B(\tau),\\
 \mathcal S&=K^{-4}\sum_B\big(\mathbb E_\omega Y_B(\omega)\big)^2 .
 \end{aligned}                                              \tag{2}
$$
The mean in $f_B$ includes inadmissible directions. Only the
amplitudes have the grid mask. The estimates below on restricted
pairs also work for any uniformly bounded test in place of $f_B$.

**Direction estimate.** For each block choose any relation
$\mathcal R_B\subset G\times G$ with at most
$L$ entries per row and per column. For two independent samples,
$$
 \boxed{ K^{-4}\sum_B\mathbb E_{\omega,\omega'}
        \mathbf1_{(\tau,\tau')\in\mathcal R_B}
        |Y_B(\omega)Y_B(\omega')|
           \ll L K^{-7/12}.}                                  \tag{3}
$$
Thus the lists can depend on both vectors and both cells.
Taking fewer scale pairs only decreases the left side.
If the lists themselves vary with the two scales, the bound
requires that their union still have the indicated direction
degrees. The [old sample estimate](DIRECTION_CYCLES.md#8-the-full-family-and-the-diagonal-of-a-second-moment)
remains useful on relations with small degree in the full samples.

## 2. Interpolating at the anchors

Write $a_i^*$ for the product of the two single rectangle
averages through $z$, with the activity and admissibility
masks, before removing extra overlaps and internal collisions.
For scalars $a,b_0$ use
$$
 B_z(\tau;a,b_0)=K^{-2}\sum_{R\ni z}
       \prod_{v\in R} f(a L_\tau(v)) f(b_0 L_\tau(v)),
 \qquad f(u)=p^{-1/2}\sum_{m\ne0} e_p(m+u/m).
$$
Each rectangle is nondegenerate. In $a_i^*$ take
$(a,b_0)=\gamma(s(b),t(b))$ and $\gamma(s(b),r(b))$.
The [overlap and collision bounds](COMMON_HEIGHTS.md#4-using-the-short-denominator)
and the [third moment](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging)
give
$$
 \mathbb E\sum_i |a_i-a_i^*|^2\ll K^2,\qquad
 \mathbb E\sum_i|a_i|^3\ll K^{17/6}.                         \tag{4}
$$
In particular the first estimate in (4) is for the sum over
all anchors and includes averaging the direction.

### 2.1. A first absolute moment

For each fixed $z$ and either scalar pair the masked rectangle
average satisfies
$$
      \sum_b \mathbb E\,|\mathbf1_{\rm active,adm} B_z|^2
                         \ll K^2.                             \tag{5}
$$
Fix $d,e,\sigma$. The ratio of the two forms belongs to the
set $\{u/v:u,v\in I\}$ for only $O(K^2)$ active vectors.
Indeed each ratio fixes a projective vector direction, and
[primitive lifts are bounded](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
For these vectors boundedness suffices.

On the other vectors the two forms give disjoint sets of
quadratic slot polynomials in $\tau$, by the coefficients
of $\tau^2$. Within each form the polynomial determines the
cell. In the square of $B_z$, two different rectangles give a
singleton polynomial at a cell of their symmetric difference.
The [quadratic trace estimate](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
therefore gives $O(K^{-2})$ for each such normalized direction
average. The $O(K^2)$ equal rectangles cost $O(K^{-2})$ after
the $K^{-4}$ normalization. Thus each ordinary vector costs
$O(K^{-2})$ in total, proving (5). This uses a single
rectangle square with eight traces per rectangle.

Taking the half sum of the two squares bounds $|a_i^*|$.
Consequently
$$
        \mathbb E\sum_b |a^*_{bz}|\ll K^2,\qquad
        \mathbb E\sum_i |a_i|\ll K^4.                          \tag{6}
$$
For the second bound sum over $z$ and pay at most
$O((K^6 K^2)^{1/2})$ for the error by (4).
Cauchy applied to $|a_i|^{1/2}$ and $|a_i|^{3/2}$ in the
same counting and probability measure gives
$$
 \boxed{\mathbb E\sum_i |a_i|^2
     \le \big(\mathbb E\sum_i |a_i|\big)^{1/2}
          \big(\mathbb E\sum_i |a_i|^3\big)^{1/2}
     \ll K^{41/12}.}                                          \tag{7}
$$

### 2.2. The earlier losses in the reduction

For $Z_U=\{(x,y)\in I^2:U\le\gcd(x,y)<2U\}$ the
[restricted sixth moment and transfer](PARTIAL_TRIPLES.md#31-reduction-to-a-restricted-sixth-moment)
give
$$
 \frac U{K^6}\mathbb E\sum_{z\in Z_U,b}|a^*_{bz}|^3
                       \ll K^{-3-1/18+o(1)} .
$$
The first moment in this measure is $O(K^{-2})$ by (6) and
$|Z_U|\ll K^2/U$. Interpolating as above gives the exponent
$-5/2-1/36$ for the second moment. Adding back (4),
$$
 \mathbb E\sum_{z\in Z_U,b}|a_{bz}|^2
          \ll K^{4-19/36+o(1)}/U+K^2 .
$$
Every cell has $O(U)$ parallel partners. The gcds of partners
are comparable since both cells lie in $I^2$. Using
$2|a_i a_{i'}|\le |a_i|^2+|a_{i'}|^2$, the parallel cost is
$$
 K^{-8} K^4\sum_{U\ {\rm dyadic}}
       U\,O\big(K^{4-19/36+o(1)}/U+K^2\big)
           \ll K^{-19/36+o(1)}.                               \tag{8}
$$
For the nonparallel direction mean the
[scalar ratio argument](PARTIAL_TRIPLES.md#21-pairing-with-the-actual-scalar-forms)
costs $O(K^{-4+o(1)}\mathbb E\sum_i|a_i|^2)$, now
$O(K^{-7/12+o(1)})$. The same substitution improves the cost
of any one direction frequency there, and bounds the
[small nonzero determinants](PARTIAL_TRIPLES.md#22-small-nonzero-determinants)
up to $R$ by $O(RK^{-7/12})$.

In the notation of the [signed orbit sum](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging),
Cauchy over the $O(K^{12})$ remaining blocks now gives
$$
       |\Delta(F)|\ll K^{-19/36+o(1)}+\sqrt{\mathcal S}.         \tag{9}
$$
Indeed, the covariance term is $K^{-8}\sum_B\mathbb E Y_B$.
If one wants to avoid the restricted sixth moment, (7)
and the direction estimate (3) still hold. The original
parallel error also suffices to reduce the question to
$\mathcal S$.

## 3. Averaging the scales at a fixed direction

For $\tau\in G$ define the nonnegative energy
$$
           H_\tau=\sum_\gamma\pi_{\gamma,\tau}
                                    \sum_i |a_i(\gamma,\tau)|^2 .
$$
We will use
$$
      \boxed{\max_\tau H_\tau\ll1,\qquad
                   \sum_\tau H_\tau\ll K^{41/12}.}             \tag{10}
$$
The second assertion is (7). For the first take an admissible
direction, since the other energies are zero.

### 3.1. A fixed grid with two complete scalars

For every $z$ one has
$$
              \frac1{p^2}\sum_{a,b_0\in\mathbb F_p}
                     B_z(\tau;a,b_0)^4\ll K^{-4}.              \tag{11}
$$
There is no exclusion on the two auxiliary scalars in (11).
Write $P_R(a)=\prod_{v\in R} f(a L_\tau(v))$. The left side
equals
$$
    K^{-8}\sum_{R_1,\ldots,R_4\ni z}
       \left(p^{-1}\sum_a\prod_{\nu=1}^4 P_{R_\nu}(a)\right)^2 .
$$
The two complete scalar sums are identical and real. A rectangle
through $z$ is determined by its opposite corner. If no such
corner occurs just once, there are at most two distinct
rectangles and $O(K^4)$ tuples. Use boundedness for these.

Otherwise the singleton corner cannot be an adjacent cell or
the anchor of another rectangle. Its grid label is nonzero and
different from all the others by admissibility. In the complete
scalar sum the map $a\mapsto L_\tau(v)a$ therefore occurs
exactly once. Apply
[Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18)
with rank two, 16 factors and zero additive twist. This bounds
the unnormalized sum by $O(\sqrt p)$. Any difference of
conventions at zero costs $O(1)$. The square costs $O(1/p)$
after normalization. The total is $O(K^{-4}+p^{-1})$ as claimed.

### 3.2. Returning to the original scales

For either pair of forms, say $(s,t)$, the map
$$
               (\gamma,b)\longmapsto
                     (\gamma s(b),\gamma t(b))
$$
on the active vectors has bounded fibres. The ratio determines
the field direction of $b$, which has boundedly many primitive
lifts, and each lift then determines the scale. This is a count
on **merged** samples. Using (1) and (11), for each $z$,
$$
 \sum_\gamma\pi_{\gamma,\tau}\sum_{b\ {\rm active}}
      B_z(\tau;\gamma s(b),\gamma t(b))^4
       \ll K^{-6}p^2 K^{-4}\ll K^{-2}.
$$
The same holds for $(s,r)$. By $2u^2v^2\le u^4+v^4$ the
contribution of $a_i^*$ to $H_\tau$ is $O(K^2 K^{-2})=O(1)$.

For the errors we need estimates at this particular direction,
so (4) alone would not suffice.

* At each anchor at most $O(K^3)$ pairs of rectangles have
  an extra overlap, by equality of a private row or a private
  column. The normalized error is $O(K^{-1})$ per anchor.
  Its squared cost at fixed $\gamma,\tau$ is $O(K^4)$ over
  all $O(K^6)$ anchors.
* For every shape, equality of slots of different forms
  determines a projective vector direction by independence
  and nonvanishing of the grid labels. Equalities of distinct
  cells within one form are impossible. Thus the
  [internal collision count](CUBIC_LINES.md#51-collisions-within-one-copy)
  costs $O(K^{-4} K^6)=O(K^2)$ even in total absolute error.
  Boundedness gives this bound also for the sum of squares.

Multiply these two estimates by the direction mass $O(K^{-4})$
and use the square of a sum inequality. This proves (10).

## 4. All scales on a direction relation

Use two arrays on $G$ for each block,
$$
 Z_B(\tau)=\sum_\gamma\pi_{\gamma,\tau}Y_B(\gamma,\tau),
 \qquad
 U_B(\tau)=\sum_\gamma\pi_{\gamma,\tau}|Y_B(\gamma,\tau)|.
$$
The absolute value in the second array precedes the scale
average. For fixed $\tau$ put
$h_i(\tau)=\sum_\gamma\pi_{\gamma,\tau}|a_i(\gamma,\tau)|^2$.
Weighted Cauchy gives
$$
    U_B(\tau)^2\ll h_i(\tau)h_{i'}(\tau),\qquad
    \sum_B U_B(\tau)^2\ll H_\tau^2 .
$$
Extending the last sum to all anchor pairs is harmless here.
In particular
$$
    K^{-4}\sum_{B,\tau} U_B(\tau)^2
       \ll K^{-4}\max_\tau H_\tau\sum_\tau H_\tau
       \ll K^{-7/12}.                                         \tag{12}
$$
For each block separately use
$$
 \sum_{(\tau,\tau')\in\mathcal R_B}U_B(\tau)U_B(\tau')
   \le \frac12\sum_{(\tau,\tau')\in\mathcal R_B}
               (U_B(\tau)^2+U_B(\tau')^2)
   \le L\sum_\tau U_B(\tau)^2.
$$
After summing in $B$, independence of the samples identifies
the left side, with the normalization $K^{-4}$, with the
quantity in (3). This proves the direction estimate.

One can also discard all zeros of any one bounded-degree
polynomial in $(\tau,\tau')$ which has no horizontal or vertical
component, even when its coefficients depend on $B$.
Every section has boundedly many zeros. A more specific
application uses the actual first-input ratios.

### 4.1. Lists chosen using the cells alone

There is a strengthening when the relation may depend on $z,z'$
and is common to the vector pairs for those cells. In this
case (3) needs **only the row bound**. All directions can
point to the same list of partners.

Indeed let $H_z(\tau)=\sum_b h_{(b,z)}(\tau)$. Section 3 gives
$\max_{z,\tau}H_z(\tau)\ll K^{-2}$ even after the two errors.
At a fixed cell the extra-overlap squares cost
$O(K^4 K^{-2})$ per scale, and the internal collision error
costs $O(K^{-4} K^4)=O(1)$ in absolute mass since only $O(K^4)$
shapes use that anchor. Multiply by the direction mass as
before. Hence for fixed $z,z',\tau,\tau'$,
$$
 \begin{aligned}
 \sum_{b,b'}U_B(\tau)U_B(\tau')
   &\ll \sqrt{H_z(\tau)H_{z'}(\tau)H_z(\tau')H_{z'}(\tau')}\\
   &\ll K^{-2}\sqrt{H_z(\tau)H_{z'}(\tau)} .
 \end{aligned}
$$
The first line uses Cauchy over the vector pairs. Sum over
the at most $L$ choices of $\tau'$ and use
$(\sum_z\sqrt{H_z(\tau)})^2\le K^2 H_\tau$. This gives
$O(L\sum_\tau H_\tau)$ before normalization, proving the claim.
Reversal also permits a column bound alone.

In particular, for each cell pair one may discard any $L$
exceptional directions on **either** side, including their
pairings with all other directions. This costs $O(LK^{-7/12})$
in the second moment. With cell-dependent coefficients any
nonzero polynomial of bounded degree in the two directions
is therefore allowed, including its vertical and horizontal
components. Remove the bounded set of identically zero rows,
then apply the one-sided estimate to the other rows.

Before squaring one can delete still larger sets in the
original covariance. For each fixed $z,z',\tau$,
$$
  \sum_{b,b'} U_B(\tau)
     \ll K^4 \sqrt{H_z(\tau)H_{z'}(\tau)}\ll K^2
$$
by $U_B(\tau)\ll\sqrt{h_i(\tau)h_{i'}(\tau)}$ and Cauchy.
Deleting $L$ directions per ordered cell pair in
$K^{-8}\sum_B\mathbb E Y_B$ therefore costs $O(LK^{-2})$.
This permits $K^{2-\epsilon}$ directions if the deletion is
made before applying (9) with the second moment of the
remaining sums. The centering constants in (2) stay fixed.
This larger cutoff is a bound for the original covariance
and does not bound the change in $\mathcal S$ itself.

## 5. The remaining correlation by relative direction

For each block let
$g_B(\tau)=c_B M_B(\tau)$. This permutes the projective line.
Reindex $Z_B,U_B$ by $g=g_B(\tau)$ and call the resulting
arrays $z_B(g),u_B(g)$. Set missing values to zero. The zero
and pole of $M_B$ give inadmissible grids, and $\tau=0,\infty$
carry no mass. Consequently the whole sum is represented on
$G$ with no remainder. Define the signed contribution and its
absolute bound at relative direction $\rho\in G$ by
$$
 \begin{aligned}
 D(\rho)&=K^{-4}\sum_B\sum_{g\in G}z_B(g)z_B(\rho g),\\
 A(\rho)&=K^{-4}\sum_B\sum_{g\in G}u_B(g)u_B(\rho g).
 \end{aligned}                                                \tag{13}
$$
Here $A$ is an absolute bound for this second moment, distinct
from the folded first-input correlation of the earlier notes.
These are counting sums, since the joint probabilities are
already inside the arrays. Then
$$
 \begin{aligned}
 \mathcal S&=\sum_{\rho\in G} D(\rho),&
 D(\rho^{-1})&=D(\rho),\\
 |D(\rho)|&\le A(\rho)\le A(1)\ll K^{-7/12}.                  \tag{14}
 \end{aligned}
$$
The first identity is the bijection $(g,g')\leftrightarrow
(g,g'/g)$, the second is reversal, and the bound follows
from Cauchy and (12).

A prescribed $\rho$ gives
$\tau'=M_B^{-1}(\rho M_B(\tau))$, independent of $c_B$.
In particular $\rho=1$ allows **all** scale pairs on equal
directions. The six-element subgroup
$H=\{\pm1,\pm\zeta,\pm\zeta^2\}$ allows every return to the
same triple modulo sign. Equation (3) also removes the lags
$$
          \rho\in H\{a/b:1\le a,b\le V\},
               \qquad V\le K^{7/24-\epsilon},
$$
at cost $O(V^2 K^{-7/12})$. Each block can use different
lists of the same size, with no restriction on the scale
ratio. For comparison, (15) of the
[previous note](DIRECTION_CYCLES.md#8-the-full-family-and-the-diagonal-of-a-second-moment)
applied with $O(K^2)$ possible scales at each prescribed
direction only gives $O(K^{5/6})$ for one such lag.

### 5.1. Character twists after grouping into triples

There is a useful exact test of the remaining cancellation.
Write $Q=G/H$, $k=|Q|=(p-1)/6$ and for $\chi\in\widehat Q$
define
$$
  \mathcal S_\chi=K^{-4}\sum_B
       \left|\sum_{g\in G} z_B(g)\chi(gH)\right|^2
       =\sum_{\rho\in G}D(\rho)\chi(\rho H).
$$
Expand the square and conjugate the first factor to obtain
the identity. Thus these transforms are nonnegative and
$\mathcal S_1=\mathcal S$. Character orthogonality and (14)
give the **unconditional average over twists**
$$
  0\le \frac1k\sum_{\chi\in\widehat Q}\mathcal S_\chi
       =\sum_{\rho\in H}D(\rho)
       =K^{-4}\sum_B\sum_{q\in Q}\left(\sum_{g\in q}z_B(g)\right)^2
       \ll K^{-7/12}.                                         \tag{15}
$$
For any fixed $0<\delta<7/12$, all but an $O(K^{-\delta})$
fraction of these twists have $\mathcal S_\chi\le
K^{-7/12+\delta}$. This includes composite $k$ in the
averaging statement. There is no selection of the principal
character in that bound.

In fact the exact signed off-diagonal problem after removing
$H$ is
$$
 \boxed{\displaystyle
 \sum_{\rho\notin H}D(\rho)=
  \mathcal S_1-\frac1k\sum_{\chi\in\widehat Q}\mathcal S_\chi
                      \ \stackrel{?}{=}\ o(1).}                \tag{16}
$$
The subtraction is the full contribution within triples.
Equation (15) makes (16) equivalent to $\mathcal S=o(1)$,
which would suffice for $\Delta(F)=o(1)$ by (9). The reverse
implication from the decay of $\Delta(F)$ to (16) is not
established. Absolute summation of the bound in (14) over
the whole group costs $O(K^{41/12})$. The twist average
alone permits a large principal value.

## 6. What cancels in the samples

The [calculation](checks/direction_lags.py) records all
[6,024 relative directions](checks/direction_lags.csv) in
the three runs. It keeps both field signs separate. For fixed
$\tau$ the [second moment code](checks/direction_moment.py)
builds the anchored matrix with rows indexed by scale.
The weighted Gram matrix times the centered test entrywise
gives $Z_B(\tau)$. Taking absolute values of its inputs and
of the test before multiplication gives $U_B(\tau)$.

Store each entry at the discrete logarithm of $M_B(\tau)$.
The constant factor $c_B$ cancels in the relative direction,
while remaining in the test. The omitted logarithms have zero
weight. Summing the squared moduli of the row transforms and
inverting the Fourier transform gives (13) for all lags at
once. The code stores one order of each block, since reversing
the block inverts the ratio and the centered test is unchanged
under inversion. Real autocorrelations are symmetric, so the
factor two restores both orders.

The $K=5,6$ runs use the full previous inner-box samples of
7 and 11 active vectors. They recover the
[earlier second moments](checks/direction_moment.csv), including the
split by equal and different directions. At $K=8$ the lag
arrays for the full vector sample would be large. Here the
run uses only $b=b'=(1,1)$, all cells and all original scales
and directions. This row tests the prime quotient $k=683$
on a restricted sample. The other quotient sizes are 105 and
216. The entries below use $10^{-12}$ units for $K=5,6$
and $10^{-15}$ units for the restricted $K=8$ run, with no
factor of 256.

### 6.1. Independent samples

| $K$ | Same sample | Only direction equal | Only scale equal | Both different | $\mathcal S$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1475.503533 | −0.117837 | 2.730536 | 27.801968 | 1505.918200 |
| 6 | 372.570723 | −0.036098 | 0.404742 | 1.683940 | 374.623307 |
| 8, one vector | 257.775535 | 0.145146 | −0.283703 | −3.277916 | 254.359062 |

Here equal scale means equality of the field value $\gamma$,
after merging all denominator pairs that give the same sample.
The program prints the total, exact diagonal and sum at equal
scale. The latter is obtained by summing separately at each
scale before squaring. Subtract the exact diagonal from that
sum and from $D(1)$ to obtain the two middle columns. The
last disjoint part follows by subtraction from the total.

### 6.2. Outside the six signed cube roots

Each column in the following table sums over $\rho\notin H$.
The middle column measures what remains after cancellation
inside each relative direction and before cancellation across
directions.

| $K$ | $\sum A(\rho)$ | $\sum |D(\rho)|$ | $\sum D(\rho)$ |
| ---: | ---: | ---: | ---: |
| 5 | 6462.767951 | 373.533119 | 28.197023 |
| 6 | 9154.523975 | 68.742069 | 2.144934 |
| 8, one vector | 47112.460525 | 363.427890 | −1.106888 |

At $K=6$, for example, the equal-direction sum is
$372.534625$. The five other elements of $H$ contribute
$-0.056252$ together. This gives a twist mean of $372.478373$
in (15), compared with $374.623307$ for the principal twist.
The small difference in (16) comes from sizable opposing
contributions. These examples do not establish an asymptotic
rate.

### 6.3. Reproduction and formal scope

The [tests](checks/test_direction_lags.py) check the fixed-grid
fourth-power expansion, weighted moment inequalities, explicit
enumeration of independent samples against the transform,
rational heights modulo $H$, inversion, positivity and the
earlier second moments. They regenerate the full $K=5$ lag
table. To reproduce the three runs, test suite and Lean build
from this directory use

```text
python -B checks/direction_lags.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[MixedDirectionLags.lean](BitstringSieve/MixedDirectionLags.lean)
checks weighted Cauchy, the first-to-third moment interpolation,
the fourth-power inequality, scale and direction energy bounds,
the block-dependent relation inequality, multiplier inversion,
lag summation, reversal and domination, and the exponents.
The earlier [phase square identity](BitstringSieve/MixedPartialTriples.lean)
gives the finite orthogonality calculation of (15) on the quotient
when supplied with the character orthogonality hypothesis.
The analytic inputs, counts, asymptotics and the estimates for
these specific trace products are outside Lean.

## 7. Next question

Equation (16) singles out the principal character among the
twists of the **relative direction**. An equivalent way to
study this excess is to form the vector
$V(q)=(\sum_{g\in q}z_B(g))_B$ for each $q\in Q$. Its
squared lengths sum to $O(K^{4-7/12})$ by (15). The missing
bound is
$$
           \sum_{q\ne q'} \langle V(q),V(q')\rangle=o(K^4).
$$
A useful next step would be a signed estimate for these
inner products when $q'/q$ ranges over the classes whose
smallest rational representative has height comparable to
$\sqrt p$. Equation (3) already handles the shortest ratios,
but the large set here needs cancellation. Both samples use
the same two physical anchors, even as the scale and the
direction vary independently.

The [large-height calculation](LARGE_HEIGHT.md) obtains a
signed estimate valid on any set of lags after grouping the
vectors by first scalar. The remaining term requires a large
inner product in at least one of the two groups.
