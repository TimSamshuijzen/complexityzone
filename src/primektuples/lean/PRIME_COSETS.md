# Covariance on the nonzero cosets

The [phase-zero calculation](PHASE_ZERO.md#9-the-next-fixed-pairing)
leaves a covariance between two lists indexed by the same cosets. One
list adds Kloosterman correlations. The other counts short reduced
fractions. I get a uniform bound on the contribution of any sparse
selection of cosets, including the ones with the largest observed
products. I also get an obstruction to controlling the whole sum by
size estimates alone.

* With $L$ ratios per coset, the **absolute** trace mass of every
  coset is at most
  $K^{o(1)}(K^{-19/9}L+K^{-13/9}L^{2/3})$. At $L\asymp K^2$
  this saves $K^{1/9-o(1)}$. The arbitrary-set estimate used
  previously gave a growing upper bound here.
* The large-order **between-order** terms are negligible in total
  already above $K^{17/9+\epsilon}$, improving the cutoff
  $K^{34/15+\epsilon}$. This also works for composite orders.
* For **fixed** $L$, any $K^{64/33-\epsilon}$ nonzero cosets
  contribute $o(1)$ in absolute value to the prime-order covariance.
  For growing $L$ the two ranges in Section 4 apply.
* For bounded $L$, a short interval and its translates can produce
  a covariance bounded away from zero, even with zero principal
  energy. For $L=3$ the single interval $[1,J]$ works. This
  comparison uses the actual height band. Its trace vector is
  synthetic.

All bounds on the original trace mass use the earlier analytic
rectangle estimates, with fixed rational forms. They are arguments
for review. The full within-order estimate at the prescribed pairing
remains open.

## 1. Normalization

Use the [same samples and folded autocorrelation](PHASE_ZERO.md#1-centering-the-actual-lists).
Here $p\asymp K^4$ is prime, $G=\mathbb F_p^\times$,
$\Gamma=G/\{\pm1\}$, $n=|\Gamma|$, $J=\lfloor\sqrt p/2\rfloor$.
The height $\mathfrak h$ is the least maximum of the absolute
numerator and positive denominator of a signed representative.
Put
$$
 A([a])=C(a)+C(-a),\qquad S=\{g\in\Gamma: K<\mathfrak h(g)\le J\}.
$$
Write $E_\chi=\widehat A(\chi)\ge0$ and
$B_\chi=\widehat{\mathbf1_S}(\chi)$ with unnormalized transforms.
Both input functions are invariant under inversion.

Let $k>1$ divide $n$, $H$ be the subgroup of order $L=n/k$, and
$\ell:\Gamma\to\mathbb Z/k$ a surjection with kernel $H$. Define
$$
 A_t=\sum_{\ell(g)=t}A(g),\qquad S_t=\#\{g\in S:\ell(g)=t\}.
$$
Bars will always average over $t\ne0$. At **prime** $k$, the exact
order class consists of all the nonprincipal characters of the
quotient. Write $e_k,b_k$ for their energy and band means. Then
$$
 \boxed{R_k=\frac1n\sum_{\operatorname{ord}\chi=k}
          (E_\chi-e_k)(B_\chi-b_k)
       =\frac1L\sum_{t\ne0}(A_t-\bar A)(S_t-\bar S).}            \tag{1}
$$
Indeed, extending the centered nonzero lists by zero at $t=0$
gives Fourier transforms that vanish at zero and elsewhere equal
$E_\chi-(A_0-\bar A)$ and $B_\chi-(S_0-\bar S)$. The subtracted
terms are $e_k,b_k$ by orthogonality. Parseval proves (1).
The kernel is absent even when its contribution to $A$ is large.

## 2. Short ratios in a subgroup

Here is the arithmetic estimate used in the proof. Work in $G$,
before folding. For any nonempty set $\Omega\subset G$ of size $M$
put
$$
 W(\Omega)=\sum_{a,b\in\Omega}\frac1{\mathfrak h(a/b)}.
$$
I claim
$$
 W(\Omega)\ll K^{o(1)}(M+M^{7/4}/K).
                                                               \tag{2}
$$
In particular for the inverse image $\widetilde H$ of $H$ in $G$,
each quotient occurs exactly $2L$ times. Thus
$$
 \sum_{h\in\widetilde H}\frac1{\mathfrak h(h)}
       \ll K^{o(1)} D(L),\qquad D(L)=1+L^{3/4}/K.               \tag{3}
$$

To see this, first count the integer solutions of
$x\equiv g y\bmod p$ with $0<|x|,|y|\le V$ and $p\nmid xy$.
Their number is
$$
              \ll V^2/p+V/\mathfrak h(g).                     \tag{4}
$$
The lattice has determinant $p$ and a shortest nonzero vector
in the maximum norm has length $\mathfrak h(g)$, since the
[pigeonhole bound](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input)
gives a vector of length $O(\sqrt p)<p$ for large $p$.
Write this length as $d$. Determinants with a shortest vector
are multiples of $p$ of size $O(Vd)$. On each resulting parallel
line the points are spaced by at least $d$ in maximum norm.
For $V\ge d$ this gives $O((1+Vd/p)V/d)$ points. For $V<d$
there are none.

Let $N(U)$ count the ordered pairs in $\Omega^2$ of ratio height
at most $U$. Join these pairs, loops included. The sum of
squared degrees counts paths of length two and is at least
$N(U)^2/M$. For fixed endpoints $a,b$ and intermediate vertex
$c$, take one reduced representative of height at most $U$ for
each of $a/c,c/b$. Multiply the numerators and multiply the
denominators **without reducing**. The resulting two integers
have size at most $U^2$ and ratio $a/b$ modulo $p$. Each pair of
products comes from at most $K^{o(1)}$ choices by
[divisor counting](DENOMINATOR_TWISTS.md#2-two-uniform-means),
since the two factors for the first fraction determine $c$.
We need only $U\ll\sqrt p$. Applying (4) gives
$$
 \frac{N(U)^2}{M}
       \ll K^{o(1)}(M^2 U^4/p+U^2 W(\Omega)).
$$
For a subgroup one can also just count pairs of short elements
by their quotient. The path version works for every set.

Use also $N(U)\le M^2$. Dividing by $U$ after taking square
roots gives
$$
 \frac{N(U)}{U}\ll K^{o(1)}
   \left(\sqrt{M W(\Omega)}
      +\min\left(\frac{M^2}{U},\frac{M^{3/2}U}{\sqrt p}\right)\right)
 \ll K^{o(1)}(\sqrt{M W(\Omega)}+M^{7/4}/K).
$$
Sum dyadically, bounding each shell of $W$ by twice the left side.
Absorb the square root with $2xy\le x^2+y^2$ after adjusting the
constant. This proves (2). In the subgroup case the gain over
bounding a sum of reciprocal heights by $O(\sqrt L)$ is important
near $L=K^2$.

## 3. Count the inputs after passing to cosets

Use the [common-cell indices and weights](COMMON_HEIGHTS.md#1-statement).
An index $i$ consists of an active primitive vector $b_i$ of
height $O(K^2)$ and a cell $z_i=(x_i,y_i)$ in $[K,2K)^2$.
Write $a_i$ for its clean normalized two-rectangle sum, called
$A_i$ in that note, and $\xi_i$ for its first common input.
In particular
$$
 v_\xi=K^{-4}\sum_{i:\xi_i=\xi}a_i,\qquad
 C(g)=\mathbb E\sum_{\xi\in G}v_\xi v_{g\xi},\qquad
 \mathbb E\sum_i |a_i|^3\ll K^{17/6}.                         \tag{5}
$$
The last estimate is the [anchored sixth moment consequence](COMMON_HEIGHTS.md#4-using-the-short-denominator).
The denominators, sign, direction $\tau$ and zero convention on
inadmissible grids are unchanged.

Let $n_t$ count indices with $\ell([\xi_i])=t$ on admissible
grids, zero otherwise. The key fourth moment is
$$
 \boxed{\mathbb E\sum_t n_t^4
      \ll K^{o(1)}(K^{12} L^3+K^{14} L^2).}                    \tag{6}
$$
Here and below the sum over all $t$ includes the kernel.

### 3.1. A majorant and its variance

Apart from a common unit, which only permutes the cosets, the
input is $l(y-\tau x)$. Clearing the fixed denominator of the
first scalar form gives $0<|l|\le C_1K^2$, with $O(K^2)$ vector
lifts per $l$. Enlarge to this whole signed interval $X$ with
constant mass $K^2$. Denote the resulting coset counts by $f_t$.
Up to a constant and a permutation these dominate $n_t$.
For this auxiliary count allow every $\tau$, omitting zero
projections. On nonzero $w$ set
$$
 D_\tau(w)=K^2\#\{(x,y,l,h):h l(y-\tau x)=w,\ h\in\widetilde H,
                   \ l\in X,\ (x,y)\in [K,2K)^2\cap\mathbb Z^2\}.
$$
This takes the value $f_t$ at each of the $2L$ units in class
$t$, since $h$ is uniquely determined when the classes agree.
For the variance include $w=0$ too, with its actual count by
the same formula, and let $m$ be the mean over the field.
Then $m\ll K^2 L$, independently of $\tau$.

Give the plane point $hl(x,y)$ mass $K^2$ per representation,
adding equal masses to get $\mu(P)$. Two different points can
have the same projection in at most one direction. Hence the
[projection variance](COMMON_HEIGHTS.md#51-the-variance)
averaged over all directions is at most $\sum_P\mu(P)^2$.
For fixed denominators the allowed directions form a coset of
the squares. Restricting this nonnegative average costs a bounded
factor, as does subsequently dropping inadmissible grids.

Group the cells into primitive rays of height $d\le 2K$.
Different rays have nonzero determinant of size below $p$.
Write a cell as $jz_0$ with $j\ll K/d$. Then $u=jl$ has
size $O(U)$ for $U=K^3/d$ and $K^{o(1)}$ representations.
Equal points on the ray need $u/u'=h'/h$ modulo $p$.
By (3) and (4) there are at most
$$
       K^{o(1)} L (L U^2/p+U D(L))
$$
choices on that ray before squaring the mass. Sum over $O(d)$
rays at height $d$ and restore the factor $K^4$. This gives
$\sum_P\mu(P)^2\ll K^{o(1)}(K^6 L^2+K^8 L D(L))$.
Divide by $2L$ on the nonzero projections. Since
$L/K^2\ll D(L)$ for $L\le n\ll K^4$, we obtain
$$
       \mathbb E\sum_t(f_t-m)^2\ll K^{8+o(1)}D(L).             \tag{7}
$$
The centering here uses the majorant. It requires no lower bound
on the size of the original vector subset.

### 3.2. Two bounds for the largest count

On admissible grids the specified input bound gives
$f_t\ll K^{3+o(1)}L$. For this enlarged list, scale
$y-\tau x$ to $D x+E y$ with coefficients of size $O(K^2)$.
For a single prescribed unit, $l(D x+E y)$ has size $O(K^5)$
and belongs to one nonzero residue. There are $O(K)$ lifts,
$K^{o(1)}$ divisor pairs per lift and at most one cell per
second factor by injectivity. Restore mass $K^2$ and sum over
the $2L$ units.

The other bound uses the product structure. Write $X_t,Y_t$
for the counts in class $t$ of the scalar interval $X$ and
the grid projection $Y=\{y-\tau x\}$, respectively. Then
$$
 f_t=K^2\sum_j X_jY_{t-j},\quad
 \sum_j X_j^2\ll K^{2+o(1)}D(L),\quad
 \sum_j Y_j^2\ll K^{2+o(1)}L^{1/2}.
$$
The first squared norm counts ratios in $\widetilde H$ by
(3) and (4), with $V=C_1K^2$. The second counts grid ratios
in the same subgroup. Cauchy bounds this by
$(2L E_\times(Y))^{1/2}$, where $E_\times$ is the sum of
squares of the ratio counts. On admissible grids $Y$ is a
proper rank-two arithmetic progression of size $K^2$ excluding
zero. [Alsetri and Shao, Theorem 1.2](https://arxiv.org/pdf/2509.07765#page=3)
gives $E_\times(Y)\ll K^{4+o(1)}$.

Consequently
$$
 \max_t |f_t-m|^2
  \ll K^{o(1)}\min(K^6 L^2,\ K^8 L^{1/2}D(L))                 \tag{8}
$$
on the admissible event. Both bounds also cover $m^2\ll K^4 L^2$,
using $L^{3/4}\ll K^3$ for the second.

Multiply (7) by (8). When $L\le K^{4/3}$ use the first bound
and $D(L)\le2$. When $L>K^{4/3}$ use the second bound and
$D(L)\le 2L^{3/4}/K$. Both give $K^{14+o(1)}L^2$ for the
sum of fourth powers of deviations on admissible grids in
expectation. The mean contributes at most
$k m^4\ll K^{12}L^3$. This proves (6).

### 3.3. Apply the weights

Let $V_t=K^{-4}\sum_{i:\ell([\xi_i])=t}|a_i|$.
For a prescribed coset $r$, summing over all actual ratios in
that coset, including the two signs before folding, gives
$$
 \begin{aligned}
 \sum_{\ell(g)=r}|A(g)|
 &\le\mathbb E\sum_t V_t V_{t+r}
 \le\mathbb E\sum_t V_t^2\\
 &\le K^{-8}\left(\mathbb E\sum_t n_t^4\right)^{1/3}
              \left(\mathbb E\sum_i |a_i|^3\right)^{2/3}.
 \end{aligned}
$$
In the last line first use Hölder inside each fibre, then over
the fibres and the sampling measure together. By (5) and (6),
$$
 \boxed{\max_r\sum_{\ell(g)=r}|A(g)|\ll K^{o(1)} F(L),\qquad
   F(L)=K^{-19/9}L+K^{-13/9}L^{2/3}.}                         \tag{9}
$$
The same upper bound permits the maximizing coset to vary with
the sample if the absolute values are taken at the $a_i$ level.
No signed cancellation between cosets has been used.

## 4. What this removes at phase zero

### 4.1. The order means

For **every** divisor $k>1$ let $e_k,b_k$ denote the means on
the exact order class, and $e,b$ the means on all nonprincipal
characters. By positivity and orthogonality,
$$
 0\le \varphi(k)e_k\le\sum_{\chi^k=1}E_\chi
       =k A_0\ll K^{o(1)}k F(n/k).
$$
Here $A_0$ is the kernel mass in Section 1. In particular
$$
      e_k\ll K^{o(1)}(K^{17/9}k^{-1}+K^{11/9}k^{-2/3}).         \tag{10}
$$
As in the [between-order calculation](PHASE_ZERO.md#52-which-parts-of-the-order-means-can-matter),
$k/\varphi(k)\le K^{o(1)}$, $|\varphi(k)b_k|\le n\tau(k)$,
$|b|=O(1)$ and $e\ll K^{-13/9+o(1)}$. Thus for $1\le T\le n$
$$
 \frac1n\sum_{\substack{k\mid n\\ k>T}}
       \varphi(k)|(e_k-e)(b_k-b)|
 \ll K^{o(1)}\left(K^{17/9}/T+K^{11/9}/T^{2/3}+K^{-13/9}\right).
$$
At $T=K^{17/9+\epsilon}$ the second power is already
$K^{-1/27-2\epsilon/3}$. This estimate discards the between-order
part across the whole range at once.

### 4.2. Any selected nonzero cosets

For prime $k$ choose any $\mathcal T\subset(\mathbb Z/k)\setminus\{0\}$
of size $q\ge1$. From $0\le S_t\le L$ and (9),
$$
 \frac1L\sum_{t\in\mathcal T}|(A_t-\bar A)(S_t-\bar S)|
        \ll K^{o(1)} q F(L).                                  \tag{11}
$$
This works even if the set is selected from the products themselves.
For example at $L\asymp K^2$ any $K^{1/9-\epsilon}$ such cosets
cost $o(1)$. At $k\ge K^{17/9+\epsilon}$ one may always remove
$K^{\min(\epsilon,1/27)-\eta}$ cosets for $0<\eta<\min(\epsilon,1/27)$.
The exponent follows directly from (10)'s right side. Summation
over the $K^{o(1)}$ divisors preserves a fixed power saving.

There is a second estimate when $L$ is small. Put $M=qL$.
Then the left side of (11) also satisfies
$$
 \boxed{\quad\ll K^{o(1)}G(M),\qquad
 G(M)=K^{-19/9}M+K^{-13/9}M^{2/3}+K^{-16/9}M^{11/12}.\quad}    \tag{12}
$$
In particular **either** of the following is sufficient for $o(1)$,
with arbitrary fixed $\epsilon>0$.
$$
 q\le K^{-\epsilon}\min(K^{19/9}/L,\ K^{13/9}/L^{2/3})
       \qquad\text{or}\qquad
 qL\le K^{64/33-\epsilon}.
$$

Here is the proof of (12). For any prescribed set $\Omega\subset G$
of size $M$, repeat the plane projection with multipliers in $\Omega$
instead of $\widetilde H$. On a primitive ray the collision count
before restoring the mass is at most
$K^{o(1)}(M^2 U^2/p+U W(\Omega))$ by (4). The variance over all
field values is thus
$$
          \ll K^{o(1)}(K^6 M^2 + K^8 W(\Omega)).
$$
The same estimate holds for the inverse set. The
[degree argument](COMMON_HEIGHTS.md#54-arbitrary-prescribed-sets)
now gives
$$
 \sum_{a\in\Omega}|C(a)|
  \ll K^{o(1)}\left(K^{-19/9}M+
                    K^{-13/9}(M W(\Omega))^{1/3}\right).
$$
In detail, for rows and columns the mean costs $K^{-19/9}M$
using $\mathbb E\sum_i |a_i|^2\ll K^{35/9}$ and mean degree
$O(K^2M)$. The expected cubic deviation summed over indices
is at most the variance bound times $K^{6+o(1)}M$, from input
multiplicity $K^{3+o(1)}$ and maximum deviation $K^{3+o(1)}M$.
Use $2|a_i a_{i'}|\le a_i^2+a_{i'}^2$ and Hölder as in Section 3.3.
The $K^6 M^2$ term reproduces the mean cost. Substitute (2).
For the union of $q$ selected cosets the two signs replace $M$
by $2M$, harmless in (12). For the centering term note that
$q|\bar A|$ is at most the sum of the $q$ largest $|A_t|$
outside the kernel. Apply the same estimate to their union.
The choices here use the final averaged list. The set in this
variance argument must be fixed during the direction average.

### 4.3. A comparison over affine reindexings

One can control the entire covariance under an averaging operation
at each prescribed prime. Extend the two centered lists from (1)
by zero at $t=0$, calling them $x,y$. For $a\in\mathbb F_k^\times$,
$b'\in\mathbb F_k$ put
$$
           R_k(a,b')=L^{-1}\sum_t x_t y_{at+b'} .
$$
For uniform $(a,b')$ its mean is zero and
$$
 \mathbb E_{a,b'} R_k(a,b')^2
       =\frac{\|x\|_2^2\|y\|_2^2}{L^2(k-1)}
       \ll K^{o(1)} F(L) \qquad(k>D_*).                       \tag{13}
$$
For the equality, different inputs have uniformly distributed
distinct images. For the bound, $\|y\|_2^2\le(k-1)L^2$ and
$$
 \|x\|_2^2
 =\frac1k\sum_{\operatorname{ord}\chi=k}(E_\chi-e_k)^2
 \le e_k\max_{\operatorname{ord}\chi=k} E_\chi .
$$
Use (10) and the [large-order energy bound](PHASE_ZERO.md#3-large-character-order-and-the-orbit-argument)
above its fixed threshold $D_*$. This comparison gives a power
saving above $K^{17/9+\epsilon}$ without varying $p$. Translation
of the puncture is allowed here. The argument does not give the
same result when $b'=0$ is prescribed, in particular at $(1,0)$.

## 5. A test that survives centering

Can size bounds, positivity and a small principal energy force
the missing cancellation? Consider an interval $[1,X]$, $X\le J$,
as a subset of $\Gamma$, and let $f_X$ be its indicator. With
$u$ uniform in $\Gamma$ take the real vector
$$
     v_{X,u}(g)=\frac{f_X(g)-f_X(ug)}{\sqrt{2n}} .
$$
This is a comparison vector on the folded group. Its sum is zero
for every $u$. Put $m_X(g)=\#\{a,b\le X:[a/b]=g\}$ for positive
indices. Direct expansion gives
$$
 A^X(g)=\mathbb E_u\sum_z v_{X,u}(z)v_{X,u}(gz)
        =m_X(g)/n-X^2/n^2.
$$
Its energies are zero at the principal character and
$|\sum_{j\le X}\chi(j)|^2/n$ elsewhere. In particular they are
nonnegative and have mean at most $X/n\ll K^{-2}$. In fact the
[same Burgess estimate](PHASE_ZERO.md#51-a-sparse-set-and-the-energy-variance)
as before bounds **every** nonprincipal energy by
$X p^{3/8+o(1)}/n\ll K^{-1/2+o(1)}$. Thus even the largest
energy tends to zero. The vector satisfies
$\|v_{X,u}\|_{3/2}^2\ll X^{4/3}/n\ll K^{-4/3}$.

These correlations obey strong absolute estimates too. Distinct
positive reduced fractions up to $J$ stay distinct up to sign, so
$m_X(g)=\lfloor X/\mathfrak h(g)\rfloor$. There are $O(d)$
fractions of height $d\le X$. Thus $\sum_g m_X(g)^2\ll X^2\log(2X)$
for $X\ge1$, and the absolute mass of $A^X$ on any $M$ ratios
is $\ll K^{o(1)}K^{-2}\sqrt M$ by Cauchy. This fits both (9) and
(12). These properties still allow persistent covariance.

Write $R_k^X$ for (1) with $A^X$, taking $R_k^0=0$.
The constant disappears, leaving the exact formula
$$
 R_k^X=\frac1{nL}\sum_{\substack{1\le a,b\le X\\[a/b]\notin H}}
                       (S_{\ell([a/b])}-\bar S),\qquad
                 |R_k^X|\le X^2/n.                             \tag{14}
$$

### 5.1. A single interval for three elements per coset

At $X=J$, all pairs of reduced height above $K$ land in a
coset of occupancy at least one. At most $O(JK)$ pairs have
height at most $K$, by summing $O(d)\lfloor J/d\rfloor$.
At most $LJ$ pairs lie in the kernel. For fixed $L$ this gives
$$
 R_k^J\ge \frac{J^2}{nL}(1-\bar S)-o(1).
$$
Indeed, a low pair outside the kernel costs at most one unit
relative to $1-\bar S$, and each omitted pair costs $O_L(1)$.
For the density, sum $\mu(d)\lfloor J/d\rfloor^2$
to obtain $J^2/\zeta(2)+O(J\log(2J))$. Since $J^2/n\to1/2$
and the smaller square and kernel cost $O(K^2+L)$ distinct
elements, $\bar S\to 3L/\pi^2$. Hence for $L=3$
$$
                   R_k^J\ge (1-9/\pi^2)/6-o(1)>0
$$
for sufficiently large admissible parameters. This conclusion
is conditional only on having such parameters, with no assertion
of infinitely many primes $p=6k+1$ with $k$ prime.

### 5.2. Every fixed coset size

Möbius inversion of the **comparison vectors' correlations**
reproduces the variance of the actual band exactly:
$$
 \boxed{
 \sum_{d\le J}\mu(d)
    (R_k^{\lfloor J/d\rfloor}-R_k^{\lfloor K/d\rfloor})
 =\frac1{nL}\sum_{t\ne0}(S_t-\bar S)^2
 =\frac1{n^2}\sum_{\operatorname{ord}\chi=k}(B_\chi-b_k)^2 .}   \tag{15}
$$
The first equality follows from (14) by selecting coprime
pairs. The second follows from the same punctured Parseval
calculation as (1).

Put $\theta=\bar S-\lfloor\bar S\rfloor$. Integer occupancies
give the explicit lower bound
$$
            \frac{k-1}{nL}\,\theta(1-\theta)                   \tag{16}
$$
for (15), by averaging the nonnegative product
$(S_t-\lfloor\bar S\rfloor)(S_t-\lfloor\bar S\rfloor-1)$.
For fixed $L$ the limit of (16) is positive, since
$3L/\pi^2=L/(2\zeta(2))$ is nonintegral by the
[irrationality of $\zeta(2)$](https://www.numdam.org/article/AST_1987__147-148__271_0.pdf#page=13).

The small cutoffs in (15) have total absolute cost $O(K^2/n)$
by (14). The tail $d>D$ of the large cutoffs costs $O(1/D)$.
Thus for each fixed $L$ there are constants $D_L,c_L>0$ such
that for all sufficiently large parameters in question
$$
             \max_{1\le d\le D_L}|R_k^{\lfloor J/d\rfloor}|
                     \ge c_L.
$$
This gives a finite list of short-interval tests with at least
one large covariance. The winning divisor may depend on $p$.
It rules out deducing a uniform saving from the size properties
listed above alone. The comparison vectors have no rectangle
trace structure, so this is no lower bound for the actual $R_k$.

## 6. What the kernel shifts contribute

Here is a second way to see the actual pairing. For $h\in H$ set
$$
 Q(h)=\sum_{g\notin H}
       \left(A(g)-\frac{\bar A}{L}\right)
       \left(\mathbf1_S(hg)-\frac{\bar S}{L}\right).
$$
Averaging over the shifts makes the second factor constant on each
coset. By (1) and inversion symmetry,
$$
        R_k=\frac1L\sum_{h\in H}Q(h),\qquad Q(h)=Q(h^{-1}).
$$
The difference from the identity shift has a useful cancellation.
With $s(g)=\mathbf1_S(g)$, put
$$
 \begin{aligned}
 \Delta_k&=R_k-Q(1)\\
    &=\sum_{t\ne0}\ \sum_{\ell(g)=t} A(g)(S_t/L-s(g))\\
    &=-\frac1L\sum_{t\ne0}
       \sum_{\{g,g'\}\subset\ell^{-1}(t),\ g\ne g'}
         (A(g)-A(g'))(s(g)-s(g')).                            \tag{17}
 \end{aligned}
$$
The last sum counts each unordered pair once. Expanding it gives
the preceding line. In particular full and empty cosets vanish
**separately** in $\Delta_k$. In the original $R_k$ both still
contribute. The sparse bounds (11) and (12) also hold for the
sum of absolute coset contributions to (17), by the same union
bound without any centering cost.

### 6.1. A cube root of unity

Suppose $n=3k$ with $k>3$ prime. Choose a nonidentity cube root
$\zeta$ in $G$. Then $H=\{1,[\zeta],[\zeta^2]\}$ in $\Gamma$ and
$$
     R_k=(Q(1)+2Q([\zeta]))/3 .
$$
No kernel element lies in the band. The identity has height one.
For a signed fraction representing $[\zeta]$ choose the sign so
$u/v=\zeta$ in the field. The positive integer
$u^2+uv+v^2$ is divisible by $p$, so
$\mathfrak h(\zeta)\ge\sqrt{p/3}>J$. The inverse has the same
height.

It follows that in the second line of (17) one can include $H$.
Averaging the band over $H$ retains the characters trivial on $H$,
of orders $1,k$. Subtracting the original band gives the exact
**uncentered** identity
$$
 \boxed{\Delta_k=-\frac1n
       \sum_{\operatorname{ord}\chi\in\{3,3k\}} E_\chi B_\chi .} \tag{18}
$$
Thus the difference detected by partial triples is the negative
of the combined contribution of two other orders. Estimating
$\Delta_k$ alone would still leave $Q(1)$ in (1).

## 7. Numerical and formal checks

The [calculation](checks/prime_cosets.py) uses the
[existing correlation archive](checks/mobius_correlations.csv),
retaining its factor 256 for squared trace quantities. Here
are the two largest prime orders from the
[summary](checks/prime_cosets_summary.csv). The last five
columns are in units of $10^{-9}$. Absolute mass is the sum
of absolute values **after** grouping and centering as in (1).

| $K$ | $k$ | $L$ | $Q(1)/L$ | Other shifts divided by $L$, summed | $R_k$ | Absolute mass | $\Delta_k$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 241 | 5 | −2.325081 | −4.674517 | −6.999598 | 165.659481 | 4.625808 |
| 8 | 683 | 3 | 0.252271 | 2.912497 | 3.164768 | 99.572256 | 2.407956 |

For example, at $p=4099$ the nonidentity shifts have least
positive representatives up to sign $2017,2018$, both of height
63. Each contributes $1.456248$ after division by three. The
[occupancy split](checks/prime_cosets_occupancy.csv) in the same
units is

| Band elements | Cosets | Contribution to $R_{683}$ | Contribution to $\Delta_{683}$ |
| ---: | ---: | ---: | ---: |
| 0 | 234 | 2.517285 | 0 |
| 1 | 314 | 0.550634 | −3.287503 |
| 2 | 112 | −4.754693 | 5.695459 |
| 3 | 22 | 4.851541 | 0 |

Independently, the raw order 3 and order 2049 contributions in
the [character table](checks/phase_zero_orders.csv) are
$-130.462976$ and $128.055021$. Their negative sum recovers
$2.407956$ before rounding, as required by (18).
The small residual includes cancellation across a bounded and
a large order.

The [interval tests](checks/prime_cosets_intervals.csv) use the
normalization of (14), without any trace rescaling. At order 683
the top interval gives $0.077998$, the weighted sum (15) is
$0.069152$, and the integer lower bound (16) is $0.011238$.
At order 241 the corresponding values are $0.038520$, $0.038172$
and $0.008960$. These are checks of different vectors on the same
band. They cannot establish a decay rate for the trace covariance.

The [tests](checks/test_prime_cosets.py) check the removal of the
kernel, generator changes, explicit multiplication in the field,
the pair formula (17), the complement of the order projection
(18), the interval multiplicities, the zero-principal construction
and the stored tables. The calculation itself also compares (1)
and (15) with the direct character sums at every prime order.

[MixedPrimeCosets.lean](BitstringSieve/MixedPrimeCosets.lean)
checks finite steps including the short-pair count given a fibre
estimate, the balancing and absorption inequalities, the
variance-to-fourth-moment step, the shift and centering identities,
integer variance, reproduction of the centered square, the
interval lower-bound step, the quadratic norm inequality and
exponent arithmetic. The lattice and trace estimates, the
asymptotic deductions and the full covariance argument are
outside Lean. From this directory run

```text
python -B checks/prime_cosets.py
python -B checks/prime_cosets.py occupancy
python -B checks/prime_cosets.py intervals
python -B checks/prime_cosets.py shifts
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. Next fixed correlation

For $L=3$ each partial triple has one element whose band
membership differs from both its partners. If that element
is $g$, its contribution to (17) is
$$
 \frac{1-2s(g)}3
       \big(2A(g)-A([\zeta]g)-A([\zeta^2]g)\big).
$$
The next target is cancellation of these signed second
differences over the partial triples. The two partner ratios
satisfy $1+\zeta+\zeta^2=0$ in the field. This relation offers
a way to keep all three common inputs in a single trace
calculation. A proof must distinguish the actual Kloosterman
weights from the interval examples of Section 5. The remaining
within-order covariance, the principal energy and the
prime-tuple conjecture are open.

The [partial-triple calculation](PARTIAL_TRIPLES.md) takes
up these second differences. It bounds the entire contribution
of parallel common cells and separates the direction means on
the nonparallel pairs. The remaining covariance uses the same
short denominator and the original square class.
