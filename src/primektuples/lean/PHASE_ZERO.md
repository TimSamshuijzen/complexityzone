# Character alignment at phase zero

The [Möbius-weighted squares](MOBIUS_SQUARES.md#8-what-is-missing-at-phase-zero)
leave a signed correlation at the original phase. I
separate the contribution forced by orthogonality from
the covariance of the two nonprincipal lists. In the
sample at $K=8$ the raw nonprincipal sum is about
$-2.306\cdot 10^{-6}$, while the covariance term after
centering is $+3.291\cdot 10^{-10}$. They answer
different questions.

The main analytic step uses a property of the actual
Kloosterman trace products. For characters of sufficiently
large order, the energy of the twisted sum is
$O(K^{o(1)})$ uniformly. A large exceptional complete
sum would force its whole Galois orbit to use up a
bounded amount of squared mass over finite extensions.
The orbit argument applies when the two common cells
have different rational directions. Parallel directions
are rare enough to count separately.

Here are consequences at phase zero for the fixed rational
matrices, with details and qualifications below.

* Any choice of at most $K^{1/2-\epsilon}$ characters
  above the fixed order threshold has total absolute
  contribution $o(1)$. The threshold is independent of
  $K$. Its numerical value is not calculated here.
* For all orders above $K^{34/15+\epsilon}$ the
  contribution of the **order means** is $o(1)$ in
  total. Almost all the characters by count are in
  these orders. The covariance within those orders
  remains to be bounded.
* For almost all primes in dyadic intervals we can
  remove **any** $K^{4/3-\epsilon}$ nonprincipal
  characters, including those of bounded order. This
  result does not single out the first prime above
  $K^4$.

The full alignment and the principal energy remain
open. These are analytic arguments for review. The
Lean proofs and numerical checks are described in Section 8.

## 1. Centering the actual lists

Keep the notation and hypotheses of the
[common-cell calculation](COMMON_HEIGHTS.md#1-statement)
and [dilate squares](MOBIUS_SQUARES.md#1-the-square-at-each-divisor).
In particular $p\asymp K^4$ is prime,
$G=\mathbb F_p^\times$, $\Gamma=G/\{\pm1\}$, $n=(p-1)/2$,
$J=\lfloor\sqrt p/2\rfloor$. The primitive vectors are
in any prescribed subset of the previous box of height
$O(K^2)$. The scalar forms $s,t,r$ are pairwise independent
fixed rational linear forms with $r=\alpha s+\beta t$,
$\alpha\beta\ne0$. All averages retain the signs,
denominator weights and zero convention for inadmissible
grids. Let
$$
 C(a)=\mathbb E\sum_{\xi\in G}v_\xi v_{a\xi},\qquad
 A([a])=C(a)+C(-a),
$$
where $v_\xi$ groups the clean weights by their first
common input, including the normalization $K^{-8}$ over
vectors and shapes. Set
$$
 S=\{[a]\in\Gamma: K<\mathfrak h(a)\le J\},\qquad
 \delta=|S|/n.
$$
Here $S$ denotes the band **in the quotient**. Its
density is unchanged. For $\chi\in\widehat\Gamma$ define
$$
 \begin{aligned}
 E_\chi&=\sum_{g\in\Gamma} A(g)\overline{\chi(g)}
       =\mathbb E\left|\sum_\xi v_\xi\chi(\xi)\right|^2,\\
 B_\chi&=\sum_{g\in S}\overline{\chi(g)}
       =\sum_{d\le J}\mu(d)
           \left(\left|\sum_{u\le J/d}\chi(u)\right|^2
                 -\left|\sum_{u\le K/d}\chi(u)\right|^2\right).
 \end{aligned}                                                 \tag{1}
$$
The second equality for $B_\chi$ uses the unique
positive reduced fraction up to sign, since $2J^2<p$.
Both lists are real and unchanged by conjugating the
character. Odd characters disappear in passing to
$\Gamma$. Write $0$ for the principal index, so
$E_0=\mathbb E Z_c^2$ and $B_0=n\delta$.

The band excludes the identity. Thus $\sum_\chi B_\chi=0$.
With $e,b$ the means of $E_\chi,B_\chi$ over $\chi\ne0$,
$$
 e=\frac{nA(1)-E_0}{n-1},\qquad b=-\frac{n\delta}{n-1}.
$$
Fourier inversion gives the exact split
$$
 \boxed{\begin{aligned}
 P(0)&=\frac1n\sum_\chi E_\chi B_\chi
       =\delta E_0-\delta e+R,\\
 R&=\frac1n\sum_{\chi\ne0}(E_\chi-e)(B_\chi-b).
 \end{aligned}}                                                \tag{2}
$$
In particular the nonprincipal sum has a forced term
$-\delta e$ even for a flat nonprincipal energy list.
Since all $E_\chi\ge0$, the
[fixed set bound](COMMON_HEIGHTS.md#54-arbitrary-prescribed-sets)
for $a=\pm1$ gives $0\le e\ll K^{-13/9+o(1)}$.
Consequently $R=o(1)$ is equivalent to smallness of
the original nonprincipal contribution. This does not
by itself imply $E_0=o(1)$.

## 2. Completing the twisted energy

We prove the following estimates for a constant $D_*$.
$$
 \boxed{ E_\chi\ll K^{4/5}\quad\text{for all }\chi,\qquad
         E_\chi\ll K^{o(1)}\quad\text{if }
                         \operatorname{ord}(\chi)>D_*.}        \tag{3}
$$
The second result will in fact have at most a logarithmic
loss. We make the use of earlier analytic input explicit.

A shape $X=(x,X_1,X_2,y,Y_1,Y_2)$ determines ordered
rectangles $R_X,Q_X$ sharing the cell $(x,y)$.
The row and column triples have distinct entries in
$I=[K,2K)\cap\mathbb Z$. Set
$$
 \begin{aligned}
 \ell_\lambda(i,j)&=i+\lambda j,\qquad
 H_R(s)=\prod_{z\in R} f(s\ell_\lambda(z)),\\
 F_X(\lambda,s,t)&=H_{R_X}(s)H_{R_X}(t)H_{Q_X}(s)H_{Q_X}(r),
       \qquad r=\alpha s+\beta t,\\
 Y_\chi(\lambda,s,t)&=K^{-4}\sum_X
           \chi(x+\lambda y) F_X(\lambda,s,t).
 \end{aligned}
$$
Here $f$ is the normalized rank-two Kloosterman trace.
Require $\lambda str(s-t)(s-r)\ne0$, zeroing terms
otherwise. Extend characters by zero at zero. We may
optionally impose in $Y_\chi$ the condition that
$\ell_\lambda$ takes seven distinct nonzero values on
$R_X\cup Q_X$. This condition is automatic in the original
admissible sample. Section 3 uses it. Section 4 omits it.

For the transfer first drop the restriction to clean
products on admissible grids. Its cost in amplitude is
$O(K^{-2})$ even with character factors, by the
[internal collision estimate](CUBIC_LINES.md#51-collisions-within-one-copy).
Take $\lambda=-1/\tau$ and the scalar pair
$-\gamma\tau^2(s(b_i),t(b_i))$ from a primitive vector.
The common input is now the first scalar times
$x+\lambda y$. The first scalar contributes a unit phase
outside the shape sum for that vector. By Cauchy over
the $O(K^4)$ vectors in the $K^{-4}$ vector average,
then the [short-denominator multiplicity](COMMON_HEIGHTS.md#4-using-the-short-denominator),
$$
 E_\chi\ll K^{-4}
       +K^2\,\mathbb E_{\lambda,s,t\in\mathbb F_p}|Y_\chi|^2.   \tag{4}
$$
Indeed the ratio of the two scalars gives the vector
direction with boundedly many primitive lifts, the first
scalar then fixes the cube of the short denominator up
to the prescribed sign, and the other denominator has
$O(K^2)$ choices. This loses the factor $K^2$ against
uniform mass. Inadmissible samples can be omitted from
the nonnegative average before extending it.

### 2.1. Scalar sums in a fixed direction

Over an extension of size $Q=p^m$ use the lifted additive
character, lifted multiplicative characters by the norm,
and normalization $Q^{-1/2}$ in $f$. For fixed $\lambda$
let
$$
       D_Q(\lambda)=\sum_{s,t} F_X(\lambda,s,t)
                                      F_{X'}(\lambda,s,t).
$$
Suppose each shape has seven distinct nonzero labels.
If the two ordered pairs of rectangle **label sets**
differ then
$$
                         |D_Q(\lambda)|\le C_0 Q.              \tag{5}
$$
This is the [complete scalar argument](CONSTANT_DIRECTION.md#41-complete-scalar-cancellation-for-two-shapes)
with equality tested on the labels. To see the precise
condition, the two products in $t,r$ have odd-multiplicity
label sets given by the two symmetric differences. The
product in $s$ has their symmetric difference. If either
original difference is nonempty, at least two of these
three sets are nonempty. An odd multiplicity precludes
a geometrically constant factor in the tensor product
by the independent $\mathrm{SL}_2$ groups. This also
covers multiplicity three. The rest of the argument,
including the parity of the local Fourier blocks, applies
unchanged. All three products have even length and
any two scalar variables are independent. In particular
(5) holds uniformly over extensions. We use this
previous geometric estimate as input.

## 3. Large character order and the orbit argument

For two shapes let $U$ be the set of nonzero directions
where their two internal seven-label tests hold and the
two ordered pairs of label sets differ. It is an open
condition of bounded complexity. Suppose first that
$xy'-x'y\ne0$ in the field. Define
$$
 g(\lambda)=\frac{x+\lambda y}{x'+\lambda y'},\qquad
 T_\chi(m)=\sum_{\lambda\in U(\mathbb F_Q)}
                  (\chi\circ N_{Q/p})(g(\lambda))D_Q(\lambda).
$$
The map $g$ is injective there, and the lifts of the
base-field characters are distinct since the norm is
surjective. By Parseval on the extension field units,
$$
       \sum_{\chi\in\widehat G}|T_\chi(m)|^2
         \le (Q-1)\sum_{\lambda\in U(\mathbb F_Q)}|D_Q(\lambda)|^2
         \le C_0^2 Q^4 .                                      \tag{6}
$$
We can use all base-field characters in this argument.

### 3.1. A bounded number of exceptional twists

For each $\chi$ the sequence has a representation
$$
                  T_\chi(m)=\sum_j c_j\theta_j^m
$$
with distinct nonzero algebraic bases after combining
equal terms, nonzero integer $c_j$, and
$\sum_j |c_j|\le C_1$ uniformly. The bases are Weil
numbers of integral weights, so for each $j$ all its
complex conjugates have the same modulus $p^{w_j/2}$
for an integer $w_j$. Here and below conjugates of
algebraic numbers include all embeddings.

For specificity expand the 32 individual Kloosterman
phases. On the smooth open in the 32 nonzero summation
variables and $\lambda,s,t$, use the Artin–Schreier
sheaf of the sum of phases times the Kummer sheaf of
$g$. Both have finite order, so the sheaf before
normalization is a summand of the pushforward of the
constant sheaf on a finite étale cover. The normalization
is the Tate twist 16. The trace formula gives the power sums
with signs from compactly supported cohomology. The
integral weights follow from Deligne's mixedness theorem,
as in the [trace formula and weight discussion](https://people.math.ethz.ch/~kowalske/ik-ant-exp-sums.pdf#page=39)
and the [integral-weight argument of Fouvry, Kowalski, Michel and Sawin](https://arxiv.org/pdf/2511.09459v4#page=15).
For uniformity use [quantitative sheaf theory, Proposition 7.1](https://arxiv.org/pdf/2101.00635#page=52)
and the [bounds for rational phases and Kummer twists in Section 7.3](https://arxiv.org/pdf/2101.00635#page=54).
The number of variables, degrees, open conditions and
number of factors are bounded. The complexity bound is
independent of the order of the Kummer character.

No surviving base can have modulus larger than $p^2$.
Indeed after division by the largest modulus to the
power $m$, the Cesàro mean of the squared modulus of
the sequence tends to the sum of the $c_j^2$ for the
largest bases in modulus. This follows by expanding the
square. Distinct unit phases have cross terms with
vanishing geometric mean and smaller bases decay.
A larger modulus would contradict (6). Applying the
same calculation after division by $p^{2m}$ gives
$$
     \lim_{L\to\infty}\frac1L\sum_{m=1}^L
           \frac{|T_\chi(m)|^2}{p^{4m}}
             =\sum_{j:|\theta_j|=p^2} c_j^2 .                  \tag{7}
$$
Each nonempty right side is at least one. Summing
(7) for this fixed prime and applying (6) shows that
at most $C_0^2$ characters have a surviving weight-four
base.

If $\chi$ has order $d$, every $\chi^a$ with $(a,d)=1$
is its Galois conjugate under an automorphism fixing
the $p$-th roots of unity, since $d\mid p-1$. Apply
this automorphism to the expanded sums for **every**
$m$. It fixes the additive phases and the rational
factor $Q^{-16}$. It carries the power sum to that for
$\chi^a$, preserving the moduli of the bases. Distinct
bases remain distinct, and the representation with
distinct nonzero bases is unique by Vandermonde.
Thus a surviving weight-four base forces
$\varphi(d)\le C_0^2$. Choose $D_*$ so that all such
orders are at most $D_*$. For larger orders integral
weights give the uniform bound
$$
                   |T_\chi(1)|\le C_1 p^{3/2}.                 \tag{8}
$$
A bound on the number of large coefficients over the
base field alone would not justify this step. The
extension averages detect the top weight even when
different phases cancel at $m=1$.

### 3.2. The two omitted configurations

Use the optional internal test of Section 2 in the
complete moment. There are two contributions besides
(8).

1. Parallel anchors $xy'=x'y$ satisfy the same equality
   over the integers for large $K$, since the coordinates
   are $O(K)$. There are $O(K^2\log(2K))$ such ordered
   cell pairs by counting primitive positive rays of
   height $h$ with $O(K/h)$ multiples per ray. Including
   the eight other coordinates gives $O(K^{10}\log(2K))$
   shape pairs. On $U$ use (5) and sum over $\lambda$.
2. Where both ordered rectangle label sets agree, use
   $O(p^2)$ for the scalar sum. For each $\lambda,X$
   the anchor label is the unique common value of the
   two sets. If $\ell_\lambda$ is injective on the grid
   there is just one possible anchor. On the other
   directions there are at most $K$ choices since the
   first coordinate fixes the second. There are only
   $O(K^2)$ noninjective directions, from ratios of
   coordinate differences. Once the anchor is chosen,
   assigning the adjacent labels determines the four
   remaining coordinates up to bounded choice. Thus the
   number of triples $\lambda,X,X'$ in this case is at
   most $O(K^6(p+K^3))=O(K^6p)$. We needed internal
   distinctness only within each of the two shapes.

Consequently for orders above $D_*$ the complete moment
is at most
$$
     \frac{O(K^{-8})}{p^3}
       \big(K^{12}p^{3/2}+K^{10}\log(2K)p^2+K^6p^3\big)
                       \ll K^{-2}\log(2K).
$$
Together with (4) this proves the second assertion of (3).

## 4. A bound including the principal character

For the bounded orders we need a weaker result. Here
is why the [earlier complete moment](EVEN_RATIOS.md#6-the-complete-moment)
applies with the common-cell twist. Omit the optional
internal seven-label test in Section 2 for this argument.
Let $T(X,X')$ be the complete sum over $\lambda,s,t$
with the two shape factors and the two anchor characters,
one conjugated.

* For distinct shapes $|T(X,X')|\ll p^2$. Outside
  $O(1)$ directions, all different physical cells in
  the two shapes have distinct nonzero labels. The
  rectangle label sets then determine the shape, so
  (5) applies. On the omitted directions bound the
  scalar sum trivially. For identical shapes use $O(p^3)$.
* The [fixed-column exchange](EVEN_RATIOS.md#41-six-free-variables-suffice)
  over every extension still gives
  $\sum_{\mathbf x}|T(\mathbf x,\mathbf y)|^2\ll Q^9$
  for fixed valid column triples $\mathbf y$. The two
  private row averages are unchanged. In the common
  row the extra factor is the Kummer twist by the ratio
  of the two affine anchor labels for the two edges.
  Extension by zero costs only boundedly many points.
  Wherever the old proof finds a singleton, the product
  of independent $\mathrm{SL}_2$ factors still has no
  invariant after a rank-one twist. Indeed it has no
  rank-one constituent in the presence of the singleton.
  The conductor stays bounded by the fixed number of
  factors and tame Kummer ramification. The exceptional
  counts of edge pairs in that proof are unchanged.
* The global bound is $O(Q^{15})$ with the valid-column
  mask. Transposition changes $(\lambda,s,t)$ to
  $(1/\lambda,\lambda s,\lambda t)$ and the two anchor
  phases pick up cancelling factors. This gives the
  opposite uniform section bound as well. Separate
  scalings of all rows and all columns preserve the
  complete sum by the same reindexing as before, since
  the ratio of anchor labels is preserved after
  reindexing.

Thus [stratification and the homogeneous exceptional-set count](EVEN_RATIOS.md#4-an-exceptional-set-with-uniform-sections)
give $O(K^{54/5})$ exceptional shape pairs at the
$p^{3/2}$ threshold. The two Kummer factors have weight
zero and uniformly bounded complexity as in Section 3.
We get
$$
 \mathbb E_{\lambda,s,t}|Y_\chi|^2
    \ll \frac{K^{-8}}{p^3}
       (K^{12}p^{3/2}+K^{54/5}p^2+K^6p^3)
       \ll K^{-6/5}.
$$
Equation (4) proves the first assertion of (3).
In particular the argument does not assume cancellation
on the two cubic lines.

## 5. Consequences at the prescribed phase

### 5.1. A sparse set and the energy variance

For $\chi\ne0$, the [Burgess bound with parameter two](https://people.kth.se/~kurlberg/expsum/burgess.pdf#page=1)
gives $|\sum_{u\le X}\chi(u)|\ll X^{1/2}p^{3/16+o(1)}$.
On squaring and summing the harmonic series over $d$
in (1),
$$
                 |B_\chi|\ll J p^{3/8+o(1)}
                       \ll K^{7/2+o(1)} .
$$
For any $M$ indices of order above $D_*$, chosen even
after seeing both lists, we therefore have
$$
  \boxed{\frac1n\sum_{\chi\ {\rm selected}}|E_\chi B_\chi|
                   \ll M K^{-1/2+o(1)}.}                      \tag{9}
$$
This holds also for the centered products in (2), since
$e\ll K^{-13/9+o(1)}$ and $b=O(1)$. Equation (9) makes
no claim about the bounded orders.

We also get a stronger bound on the variation across the
whole list. Fold $v$ by adding the two signs into a
function $v^+$ on $\Gamma$. The
[cubic envelope calculation](MOBIUS_SQUARES.md#2-multiplicity-and-the-cubic-norm-of-the-correlation)
before convolution gives
$\mathbb E\|v^+\|_{3/2}^2\ll K^{-7/9+o(1)}$ in counting
measure. Folding costs only a constant by the triangle
inequality. For the unnormalized Fourier transform,
$\|\widehat {v^+}\|_3\le n^{1/3}\|v^+\|_{3/2}$
by interpolation between the $(1,\infty)$ and $(2,2)$
bounds. Hence
$$
 \|E\|_{3/2}
   \le \mathbb E\|\widehat {v^+}\|_3^2
   \ll K^{17/9+o(1)},\qquad
 \sum_\chi E_\chi^{3/2}\ll K^{17/6+o(1)} .
$$
Use the second bound of (3) on the large orders and
the first on the $O(1)$ remaining characters. Their
squared contribution $O(K^{8/5})$ fits the bound.
Thus
$$
 \boxed{\sum_\chi E_\chi^2\ll K^{17/6+o(1)},\qquad
        \left(\frac1n\sum_{\chi\ne0}(E_\chi-e)^2\right)^{1/2}
                        \ll K^{-7/12+o(1)}.}                  \tag{10}
$$
Equivalently $\sum_{g\in\Gamma}|A(g)|^2\ll K^{-7/6+o(1)}$
by Parseval. The same proof of (3) works for odd
characters as well, so the corresponding bound for
the unfolded $C$ follows by using all characters of $G$
in this argument.

Let $\rho$ be the ordinary Pearson correlation of the
two nonprincipal lists, set to zero if either list is
constant. Since $\sum_\chi B_\chi^2=n|S|$, (10) gives
$$
                   |R|\ll K^{17/12+o(1)} |\rho|.               \tag{11}
$$
In particular $|\rho|\le K^{-17/12-\epsilon}$ would
suffice for $R=o(1)$. This is a sufficient condition,
not a demonstrated asymptotic for $\rho$. For comparison,
if one uniformly permutes all $n-1$ nonprincipal entries
of one centered list, the mean square of the resulting
correlation is at most $1/(n-2)$. This follows by sampling
without replacement, since the pairwise covariance is
minus the population variance divided by $n-2$.
Section 8 uses a more restrictive comparison that
preserves the character orders and conjugate pairs.

### 5.2. Which parts of the order means can matter

For $k>1$ dividing $n$, let $I_k$ be the characters of
exact order $k$, and let $e_k,b_k$ be their two means.
Then
$$
 \begin{aligned}
 R&=R_{\rm between}+R_{\rm within},\\
 R_{\rm between}
     &=\frac1n\sum_k\varphi(k)(e_k-e)(b_k-b),\\
 R_{\rm within}
     &=\frac1n\sum_k\sum_{\chi\in I_k}(E_\chi-e_k)(B_\chi-b_k).
 \end{aligned}                                                 \tag{12}
$$
The mixed terms vanish by centering within $I_k$.
There is an absolute saving for the between-order part
at all sufficiently large $k$ collectively.

Indeed let $\Gamma^k$ be the subgroup of $k$-th powers.
Orthogonality and positivity give
$$
 0\le \varphi(k)e_k\le\sum_{\chi^k=1}E_\chi
                =k\sum_{g\in\Gamma^k} A(g).
$$
Apply the [arbitrary ratio-set bound](COMMON_HEIGHTS.md#54-arbitrary-prescribed-sets)
to the lift of this subgroup, of size $2n/k$. Since
$k/\varphi(k)\ll K^{o(1)}$, this gives
$$
              e_k\ll K^{17/9+o(1)}(k^{-1}+k^{-5/6}).            \tag{13}
$$
On the other side,
$\sum_{\chi^l=1} B_\chi=l|S\cap\Gamma^l|\le n$.
Möbius inversion on divisors of $k$ therefore gives
$|\varphi(k)b_k|\le n\,\tau(k)$ with $\tau(k)$ the
number of divisors. This step keeps the signs of the
short sums. Since there are only $K^{o(1)}$ divisors
of $n$ we obtain, for $1\le T\le n$,
$$
 \boxed{\frac1n\sum_{\substack{k\mid n\\ k>T}}
        \varphi(k)|(e_k-e)(b_k-b)|
      \ll K^{o(1)}
          (K^{17/9}T^{-5/6}+K^{-13/9}).}                      \tag{14}
$$
In particular $T=K^{34/15+\epsilon}$ suffices. There
are only $O(T K^{o(1)})$ characters of order at most
$T$. At the other end, by (9) the range
$D_*<k\le K^{1/2-\epsilon}$ can be discarded even in
absolute centered products, and also in the two parts
of (12) separately by the same bounds on both means
in each class. For (14) the remaining within-order
products still have to be estimated.

## 6. A stronger sparse estimate for almost all primes

The following result varies the prime and keeps phase
zero. For $p\in[P,2P]$ with $P$ large, it holds for
all but $o(P/\log P)$ primes, uniformly for the allowed
$K\asymp P^{1/4}$. It gives no guarantee along a
prescribed sparse sequence of primes.

We first show that for almost all these primes,
$$
                  \sum_{\chi\ne0}|B_\chi|^4\ll K^{12+o(1)}.    \tag{15}
$$
Here and in this section one can discard at most
$P\exp(-c\log P/\sqrt{\log\log P})$ primes for a
sufficiently small fixed $c>0$, using the usual
elementary divisor bound. We give the large-sieve
details to track the dependence on the two cutoffs.

For $1\le L\le 2\sqrt P$, write
$D_\chi(X)=\sum_{u\le X}\chi(u)$ and take all
nonprincipal characters modulo the primes in this
interval, including the odd ones for an upper bound.
Then
$$
        \sum_{p,\chi}\max_{X\le L}|D_\chi(X)|^8
                              \ll P^{2+o(1)}L^4.              \tag{16}
$$
For a single integer interval $I\subset [1,L]$, expand
the fourth power of the sum before taking the square
of its modulus. The coefficients count ordered products
of four elements of $I$, supported up to $L^4\ll P^2$,
with sum of squares at most $P^{o(1)}|I|^4$ by divisor
counting. The multiplicative large sieve costs
$O(P^2\log(2P))$ times that sum of squares.

For completeness, this last inequality follows by
expressing nonprincipal characters through their Gauss
sums of modulus $\sqrt p$ and summing squares using
character orthogonality. For coefficients $a_m$ the
result is bounded by the sum of
$|\sum_m a_m\exp(2\pi i m x)|^2$ over reduced fractions
$x=h/p$, $1\le h<p$. Their circular spacing is at least
$1/(4P^2)$. In the dual Gram matrix the geometric sum
at two points is bounded by the smaller of the length
and a constant times inverse distance, with the length
on the diagonal. Each absolute row sum is
$O(P^2\log(2P))$ by spacing, giving the desired bound.
Finally split each prefix into dyadic intervals, with
zeros added to the next power of two. Hölder loses
only logarithmic factors, and the sum of fourth powers
of interval lengths per level is $O(L^4)$. This proves
(16).

In (1), a term at $d$ has both cutoffs at most
$L_d=\lfloor 2\sqrt P/d\rfloor$. By (16) and Minkowski
in the fourth norm over primes and characters, even
maximizing over the allowed $K$ within each prime,
$$
 \left(\sum_{p,\chi\ne0}\max_K |B_\chi|^4\right)^{1/4}
       \ll P^{1/2+o(1)} \sum_{d\le 2\sqrt P} L_d
       \ll P^{1+o(1)}.
$$
Only valid bands with $K<J$ are considered. The
$P^{o(1)}$ losses here can be taken to be
$\exp(O(\log P/\log\log P))$ by the
[divisor estimate](DENOMINATOR_TWISTS.md#2-two-uniform-means).
Markov's inequality at
$P^3\exp(\log P/\sqrt{\log\log P})$ for the inner
fourth-power sum gives (15).

For each prime satisfying (15), the boundedly many
nonprincipal orders up to $D_*$ cost
$O(K^{4/5}K^3/n)=O(K^{-1/5+o(1)})$ with the $o(1)$
in (15) understood. The large orders use (3) and
Hölder on any selected set $\mathcal J$ of $M$
nonprincipal characters. Thus
$$
 \boxed{\frac1n\sum_{\chi\in\mathcal J}|E_\chi B_\chi|
      \ll K^{o(1)}(K^{-1/5}+M^{3/4}K^{-1}).}                  \tag{17}
$$
The same result holds for the centered products.
This proves the assertion for $M\le K^{4/3-\epsilon}$,
including orders for which the Galois argument alone
gives no saving.

## 7. A comparison preserving character orders

There is a way to quantify the size of the within-order
term without discarding the structure of the two lists.
Keep each order separate. For $k>2$ the characters in
$I_k$ come in $r_k=\varphi(k)/2$ conjugate pairs with
identical entries. Uniformly permute the energy entries
in pairs within each order, independently across orders.
The order means, the principal term and $R_{\rm between}$
are unchanged.

The permuted within-order term has mean zero and variance
$$
 V_{\rm perm}
 =\frac{1}{n^2}\sum_{k:r_k>1}
 \frac{\left(\sum_{I_k}(E_\chi-e_k)^2\right)
       \left(\sum_{I_k}(B_\chi-b_k)^2\right)}{r_k-1}.           \tag{18}
$$
The singleton of order two, if present, contributes zero.
To verify (18), take one entry per conjugate pair and
subtract the means. Sampling without replacement gives
the variance of the dot product as the product of the
two squared norms divided by $r_k-1$. Doubling the dot
product accounts for using both entries in each of the
two norm sums in (18).

For the primes of Section 6 this comparison itself has
a power saving,
$$
                      V_{\rm perm}^{1/2}\ll K^{-1/5+o(1)}.
$$
Indeed, the bounded orders contribute $O(K^{-1/5+o(1)})$
even pointwise under these permutations by (3) and (15).
At a large order of size $m=\varphi(k)$ with $r_k>1$,
the first squared norm in (18) is at most
$K^{o(1)}\min(m,K^{17/6})$ by (3) and (10).
The second is $\ll m^{1/2}K^{6+o(1)}$ by (15).
Since $r_k-1\gg m$, this gives a variance contribution
$$
          \ll K^{-2+o(1)}\min(m^{1/2},K^{17/6}m^{-1/2})
          \ll K^{-7/12+o(1)}.
$$
Summing over the divisors of $n$ gives a large-order
root mean square of $O(K^{-7/24+o(1)})$.
This comparison makes no assumption that the actual
pairing is random. The arithmetic pairing is the one
fixed by (1).

## 8. Numerical and formal checks

The [calculation](checks/phase_zero.py) uses the
[existing autocorrelations](checks/mobius_correlations.csv)
with the same factor 256 in squared quantities.
It computes $E_\chi$ by a Fourier transform of the
folded $C$, and $B_\chi$ both from the height indicator
and from the individual Möbius sums. The
[summary](checks/phase_zero_summary.csv) gives the
following split. Entries other than $K$ and $\rho$
are in units of $10^{-6}$.

| $K$ | Principal $\delta E_0$ | Forced $-\delta e$ | Alignment $R$ | Sum $P(0)$ | $\rho$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 20.619488 | −25.177026 | −8.949391 | −13.506928 | −0.180154 |
| 5 | 11.976407 | −13.079915 | 1.658190 | 0.554682 | 0.109905 |
| 6 | 6.798507 | −6.816313 | −0.152661 | −0.170468 | −0.045161 |
| 7 | 3.635642 | −3.627911 | −0.009279 | −0.001549 | −0.007265 |
| 8 | 2.299730 | −2.306178 | 0.000329 | −0.006119 | 0.000614 |

In particular the small band total at $K=8$ comes
mainly from the principal energy being close to the
nonprincipal mean. For $K=7$ the centered term largely
cancels the difference. These five samples cannot
establish a decay rate.

The [order table](checks/phase_zero_orders.csv) gives
an additional check on the small correlation at $K=8$.
Here $n=2049=3\cdot683$. In units of $10^{-9}$,

| Order | Characters | Between orders | Within order | Permuted RMS within order |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | −0.633795 | 0 | 0 |
| 683 | 682 | −0.285259 | 3.164768 | 9.653241 |
| 2049 | 1364 | −0.166593 | −1.749988 | 13.684427 |
| All nonprincipal | 2048 | −1.085647 | 1.414779 | 16.746600 |

The two largest orders have opposite signs within their
classes. Their sum is further reduced by the differences
between order means. The $0.329132\cdot10^{-9}$ residual
is therefore more informative when shown with both
splits. The permutation column gives a scale of
comparison, with no inference about statistical
significance.

The [divisor table](checks/phase_zero_divisors.csv)
instead splits each term in (1) before summing over $d$.
For an individual divisor the identity need not have
weight zero, so its mean contribution is computed as
$e$ times the sum of its nonprincipal weights divided
by $n$. Summing this column recovers $-\delta e$.
For instance at $K=8$ the first three centered terms
including the Möbius signs, in units of $10^{-9}$, are
$7.227588,-5.371361,-2.081012$. All divisors are used
in this representation.

The [tests](checks/test_phase_zero.py) compare direct
characters with the transforms, check invariance under
a generator change, recover the subgroup projections,
verify (18) by literal permutations, check the constant
and point-mass examples and reconstruct the divisor
and order tables. The optional character output gives
the individual indices and products for independent
checks.

[MixedPhaseZero.lean](BitstringSieve/MixedPhaseZero.lean)
proves the complex power-sum limit used in (7) for
distinct normalized bases of modulus at most one.
It uses powers starting at zero, which gives the same
limit by changing one endpoint on a bounded sequence.
It also checks the anchor injection, shape coordinate
recovery, centering identity, geometric-sum bound,
limiting orbit budget, fourth-power inequality and
exponent arithmetic. The trace and Galois inputs, grid
counts, character-sum estimates and the new asymptotic
conclusions remain outside Lean. From this directory run

```text
python -B checks/phase_zero.py
python -B checks/phase_zero.py orders
python -B checks/phase_zero.py divisors
python -B checks/phase_zero.py characters
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 9. The next fixed pairing

The most direct remaining question for the large orders
is the within-order sum in (12). There is an exact
formula exposing the role of the arithmetic indexing.
For an order $k$, choose a character $\psi$ of that
order. Write $c_k(t)=\sum_{a\bmod k,\ (a,k)=1}e^{2\pi i at/k}$
and choose $\ell(g)$ modulo $k$ so that
$\psi(g)=e^{2\pi i\ell(g)/k}$. Then
$$
 \begin{aligned}
 \sum_{\chi\in I_k}(E_\chi-e_k)(B_\chi-b_k)
  =\sum_{g\in\Gamma}\sum_{h\in S} A(g)
     \left(c_k(\ell(g)-\ell(h))
         -\frac{c_k(\ell(g))c_k(\ell(h))}{\varphi(k)}\right).
 \end{aligned}
$$
This follows by expanding the two transforms with
opposite signs, using their reality, and subtracting
the product of the class sums divided by $\varphi(k)$.
The identity input $g=1$ contributes zero separately
at every order. The remaining kernel tests how the
trace correlation varies among the cosets selected by
the band. A natural first case is a large prime order,
where $c_k(t)=k\mathbf1_{k\mid t}-1$. In that case put
$A_t=\sum_{\ell(g)=t}A(g)$ and
$S_t=\#\{h\in S:\ell(h)=t\}$. With averages over the
$k-1$ nonzero classes only, the last display reduces to
$$
                     k\sum_{t\ne0}(A_t-\bar A)(S_t-\bar S).
$$
This drops the **entire kernel of $\psi$**, including
every ratio in it, without any error. The remaining
classes all have the same size in the ambient group.
Their arithmetic occupancy in the height band varies.

For example, the order $683$ part at $K=8$ has three
elements per coset. The following table uses units of
$10^{-9}$ for its last two columns. For each occupancy
$r$, the last column sums
$(683/2049)(A_t-\bar A)(r-\bar S)$ over the indicated
classes. It uses $\bar A\simeq-0.034152$ in these units
and $\bar S=604/682$.

| Band elements $r$ in a coset | Nonzero classes | Mean of $A_t$ | Within-order contribution |
| ---: | ---: | ---: | ---: |
| 0 | 234 | −0.070593 | 2.517285 |
| 1 | 314 | 0.011847 | 0.550634 |
| 2 | 112 | −0.148439 | −4.754693 |
| 3 | 22 | 0.278742 | 4.851541 |

Thus the 22 full cosets almost cancel the contribution
from the 112 cosets containing two band elements. These
numbers can be recovered directly from the
[correlation archive](checks/mobius_correlations.csv)
by grouping powers of a primitive root according to their
exponent modulo $683$. The order-kernel test verifies
the formula against (12) for every prime order in the
sample and checks the full Ramanujan expression for
composite orders.

The original phase requires the actual pairing. Even a
proof of $R=o(1)$ would still require an independent
bound on $P(0)$ to deduce $E_0=o(1)$ from (2), since
$\delta$ is bounded below. The two cubic lines, the
full mixed-character estimate and the prime-tuple
conjecture remain open.

The [coset calculation](PRIME_COSETS.md) continues with the
prime-order pairing above. It improves the cutoff in (14),
bounds arbitrary sparse selections of cosets, and separates
the two nonidentity shifts at order $683$ from the identity.
An interval example tests which size estimates can still
allow a large covariance.
