# Two scalars on one denominator line

Consider the [last question about product matrices](PRODUCT_MATRICES.md).
How much of a scalar sum squared comes from *different* scalars
$j,k$ when the denominators are fixed? The answer depends on where
one puts the gap average.

* **At gap two**, pairs of reduced height at most $L$ contribute
  $O(K^{-1/2}L^{5/4})$ in absolute value at the diagonal scale.
  For instance, one can partition almost all the sample into
  growing groups on which the separate squares have the diagonal
  asymptotic in aggregate.
* **Averaging the gap**, the entire off-diagonal is
  $O(\sqrt{\log K}/K)$ at that scale. This holds even on each
  denominator line with normalization $1/J$, and even for each
  multiplicative Fourier coefficient in the gap. It gives the
  diagonal asymptotic on the coset of gaps $2a^m$ whenever
  $\gcd(m,p-1)=o(K/\sqrt{\log K})$.
* **Even one rectangle** has an asymptotically diagonal scalar
  mean square over all gaps, for arbitrary complex coefficients.
  The saving here is smaller and uses a bilinear estimate.

The second result uses a rank-58 correlation sheaf for the
constant gap character and rank 128 for the other characters.
The key is to tell when two rectangles can give the same sheaf.
The proof of the second result is independent of the bilinear
estimate used for the third.

**The unrestricted signed sum at $h=2$ remains open.** Taking
an absolute value after averaging the gap does not bound the
average of the absolute value. Even a solution at $h=2$ would
leave correlations between different denominator lines and the
prime-tuple conjecture open.

## 1. Normalization and statements

Take $p\asymp K^4$ prime, $J=K^2$, $I=[K,2K)\cap\mathbb Z$.
Use the ordered pairs
$$
 \mathcal P=\{(d,e):J<d,e\le2J,\ (d,e)=(de,1080p)=1\},\qquad
 \mathcal J_{de}=\{1\le j\le J:(j,pde)=1\}.
$$
Write $N=\sum_{\mathcal P}|\mathcal J_{de}|\asymp K^6$.
All the asymptotic claims are for sufficiently large $K$. Write
$$
 f(a)=p^{-1/2}\sum_{b\in\mathbb F_p^\times}e_p(b+a/b),\qquad
 \ell(x,y)=\frac{dy-ex}{1080(de)^2},\qquad
 s_j=\frac{hj}{1080(de)^2}(-e,d)
$$
over $\mathbb F_p$, with $h\ne0$. Let $R$ be the rectangle
with rows $x<X$ and columns $y<Y$ in $I$. Use its four values
$$
 \mathbf c=(\ell(x,y),\ell(X,Y),\ell(x,Y),\ell(X,y)),\qquad
 H_{\mathbf c}(u)=\prod_{i=1}^4 f(c_i u).
$$
These are real products. Write $w=4/K^4$ and
$W=w\binom K2^2=(1-1/K)^2$. On one denominator line set
$$
 D_h(j,k)=w\sum_R H_{\mathbf c}(hj)H_{\mathbf c}(hk)
          =D(s_j,s_k).
$$
This is the kernel with repeated rows and columns **removed**.
Define
$$
 \begin{aligned}
 M_h&=\frac1N\sum_{\mathcal P} w\sum_R
          \left|\sum_{j\in\mathcal J_{de}} H_{\mathbf c}(hj)\right|^2
       = A_h+U_h,\\
 A_h&=\frac1N\sum_{\mathcal P}\sum_{j\in\mathcal J_{de}} D_h(j,j),\qquad
 U_h=\frac1N\sum_{\mathcal P}
       \sum_{\substack{j,k\in\mathcal J_{de}\\j\ne k}}D_h(j,k).
 \end{aligned}                                                    \tag{1}
$$
Off-diagonal pairs are ordered. By
[the diagonal calculation, equation (13)](PRODUCT_MATRICES.md),
$N^{-1}\sum_{\mathcal P,j}|D_h(j,j)-1|\ll K^{-3/8}$ uniformly
in $h$. Thus the question is $U_2=o(1)$. Compared with the last
paragraph of that study we have multiplied both sides by $J$.

**Theorem 1 (fixed gap).** Put $q(j,k)=\max(j,k)/\gcd(j,k)$,
using positive integers before reduction modulo $p$. Uniformly for
$1\le L\le J$ and every $h\ne0$,
$$
 \boxed{\displaystyle
 \frac1N\sum_{\mathcal P}\sum_{\substack{j,k\in\mathcal J_{de}\\
                  1<q(j,k)\le L}} |D_h(j,k)|
             \ll K^{-1/2}L^{5/4}.}                               \tag{2}
$$

Let $\mathbb E_h$ be the uniform mean on $\mathbb F_p^\times$,
and $\chi$ any multiplicative character, including the trivial one.
Use $j,k\in[1,J]$ in the following line estimates, with optional
zero weights outside $\mathcal J_{de}$.

**Theorem 2 (one denominator line).** Fix $(d,e)\in\mathcal P$.
For any complex $b_j$ independent of $h$ and $R$,
$$
 \begin{aligned}
 \sum_{j\ne k}|\mathbb E_h\chi(h)D_h(j,k)|
       &\ll J\,K^{-1}\sqrt{\log K},\\
 \sum_{j\ne k}|b_j b_k|\,|\mathbb E_h\chi(h)D_h(j,k)|
       &\ll_\epsilon K^{-1+\epsilon}\sum_j|b_j|^2,\\
 \mathbb E_h\chi(h)D_h(j,j)&=\mathbf1_{\chi=1} W+O(p^{-1/2}).
 \end{aligned}                                                    \tag{3}
$$
In particular $\mathbb E_h\chi(h)U_h\ll K^{-1}\sqrt{\log K}$,
since $J|\mathcal P|/N\ll1$. For any $g\ne0$, integer $m\ge1$
and $c=\gcd(m,p-1)$,
$$
 \boxed{\displaystyle
 \mathbb E_{a\ne0} M_{g a^m}
      = W+O\big(c K^{-1}\sqrt{\log K}\big).}                      \tag{4}
$$
Indeed the density of this coset relative to uniform measure is
$\sum_{\chi^c=1}\chi(h/g)$. There are $c$ terms. For $g=2$ the
coset contains the target gap, but shrinking it to that point
costs $p-1$.

**Theorem 3 (one rectangle).** Fix $(d,e)\in\mathcal P$ and $R$. Uniformly
in the complex coefficients,
$$
 \left|\mathbb E_h\chi(h)
       \left|\sum_{j=1}^J b_j H_{\mathbf c}(hj)\right|^2
       -\mathbf1_{\chi=1}\sum_j |b_j|^2\right|
       \ll_\epsilon p^{-1/224+\epsilon}\sum_j |b_j|^2.            \tag{5}
$$
Here $b_j$ may depend on the rectangle. No rectangle averaging is
needed. This is a signed estimate.

## 2. Small reduced ratios at a fixed gap

Fix a reduced fraction $k/j=a/b$ of height $m=\max(a,b)>1$.
There are at most $J/m$ possible multiples on each line. Thus at
most $O(K^6/m)$ pairs occur. On these pairs $s_k=(a/b)s_j$,
and $a/b\ne1$ in the field since $J<p$. Each first vector
occurs $O(1)$ times by the
[direction count](GAP_AVERAGES.md#3-the-overlaps-of-two-gap-samples)
and uniqueness of $k$ for a given $j$ and rational ratio.

Apply [the complete pair moment, Theorem 1](PRODUCT_MATRICES.md#1-the-energy-and-the-relation-between-the-two-samples)
to the two-dimensional graph $t=(a/b)s$. It gives
$\sum_s|D(s,(a/b)s)|^4\ll K^4$. By Hölder the cost of the
fraction after division by $N$ is at most
$$
 \ll K^{-6}(K^6/m)^{3/4}K=K^{-1/2}m^{-3/4}.
$$
Sum over at most $2m$ fractions of each height to get (2).
It does no harm if two fractions reduce to the same field ratio.

### Squares of growing groups

For each line partition $\mathcal J_{de}$ into groups $B$ such
that every pair in a group has $q(j,k)\le L$. Take arbitrary
$|b_{dej}|\le1$, common to the rectangles. Expand and use (2)
and the mean absolute diagonal bound in Section 1 to obtain
$$
 \frac1N\sum_{\mathcal P} w\sum_R \sum_B
       \left|\sum_{j\in B} b_{dej} H_{\mathbf c}(hj)\right|^2
  = \frac1N\sum_{\mathcal P,j}|b_{dej}|^2+
       O(K^{-3/8}+K^{-1/2}L^{5/4}).                              \tag{6}
$$
This holds with $h$ fixed, even for weights chosen using $h$.
At $L=\lfloor K^{1/3}\rfloor$ the error is $O(K^{-1/12})$.

Here is a partition for this $L$ in which almost all triples
lie in groups of exactly $B_0$ entries, for any integer
$B_0\to\infty$ with $B_0=K^{o(1)}$. Consider primes
$B_0^2\le a\le L$ and let $S$ be the sum of their reciprocals.
By the prime harmonic sum estimate $S\to\infty$. For uniform
$1\le j\le J$, let $Z$ count those primes dividing $j$. Replacing
each divisibility probability by $1/a$ or $1/(aa')$ incurs
error at most $1/J$ per term. Thus
$\mathbb E(Z-S)^2\le S+O(L^2/J)$, leaving $O(J/S)$ integers
with no such divisor.

For each remaining $j$ choose one such $a$. Group allowed
entries on a line by $j/a$, so the reduced heights in a group
are at most $L$. Cut each group into pieces of $B_0$, keeping
the remainder as singletons. There are at most $J/B_0^2$
possible quotients and hence at most $J/B_0$ remainders counted
with their entries. With the exceptional $j$ also singletons,
the proportion of singleton triples is $O(1/B_0+1/S)=o(1)$.
Equation (6) controls the sum of the separate squares. It leaves
the cross terms between groups untouched.

## 3. Replace two scalars by one field ratio

Use
$$
 C_{\mathbf c,\chi}(r)=\frac1p\sum_{u\ne0}
               \chi(u)H_{\mathbf c}(u)H_{\mathbf c}(u/r).
$$
Changing variables $u=hk$ gives the exact identity
$$
 \mathbb E_h\chi(h)D_h(j,k)
   =\frac p{p-1}\overline{\chi(k)}\,w\sum_R C_{\mathbf c,\chi}(k/j).
                                                                    \tag{7}
$$
The denominator $p$ in $C$ is convenient for the trace formula.

**Ratio lemma.** For the corner tuples above there are middle
extension sheaves $F_{\mathbf c,\chi}$, pure of weight zero on
their lisse opens, geometrically irreducible, with bounded
conductor and non-solvable geometric monodromy. Write $T$ for
their trace functions. Uniformly for $r\ne0$,
$$
 C_{\mathbf c,\chi}(r)=
       \mathbf1_{\chi=1}\mathbf1_{r=1}
       -p^{-1/2} T_{\mathbf c,\chi}(r)+O(p^{-1}).                \tag{8}
$$
Their ranks are 58 for $\chi=1$ and 128 otherwise. For fixed
$\chi$, two such sheaves can be geometrically isomorphic only
if the unordered sets of four corners are proportional in
$\overline{\mathbb F}_p^\times$. Sections 5 to 7 prove the lemma.

### 3.1 Count the proportional rectangles

For fixed $d,e$ the $K^2$ grid values of $\ell$ are distinct
and nonzero. After clearing the common denominator, a zero or
a collision gives an integer equality since the numerators
and differences are $O(K^3)<p$. Coprimality then forces $d$
to divide a row index or a row difference, which rules out
a zero or a nontrivial collision. Also
$$
 c_1+c_2=c_3+c_4\ne0,
$$
since $d$ cannot divide $x+X<4K$. In particular the sum of
all four corners is nonzero. A scalar preserving their set must
be 1.

Fix $R$ and one corner. Its image in a proportional set can be
any one of at most $K^2$ grid values. Once this value is fixed
the scalar is determined, and injectivity recovers the other
three grid positions if they exist. Thus at most $K^2$ rectangles
can match $R$, including $R$ itself.

For $\mathcal T_\chi(r)=w\sum_R T_{\mathbf c,\chi}(r)$ we get
$$
 \frac1p\sum_{r\ne0}|\mathcal T_\chi(r)|^2
       \ll w^2(K^4 K^2+K^8p^{-1/2})\ll K^{-2}.                \tag{9}
$$
Indeed the normalized complete correlation costs $O(1)$ on
the possible matches. For the other pairs it costs $O(p^{-1/2})$
by [Deligne's estimate in Fouvry, Kowalski and Michel, Theorem 4.1](https://people.math.ethz.ch/~kowalski/trace-functions-pisa.pdf#page=13).
Removing zero costs $O(1/p)$.

### 3.2 Weighted ratio counts

Let $a_j=|b_j|$ and
$m_r=\sum_{k/j=r}a_ja_k$, with ratios in the field. Then
$$
 \sum_{r\ne0}m_r^2
    =\sum_{z\ne0}\left(\sum_{jk\equiv z\bmod p}a_j a_k\right)^2
    \ll_\epsilon K^\epsilon\left(\sum_j a_j^2\right)^2.          \tag{10}
$$
The identity exchanges two indices in $k j'=k'j$.
Each product class has $O(1)$ positive integer lifts up to
$J^2\ll p$, each with $O_\epsilon(K^\epsilon)$ divisors.
Apply Cauchy in each class. For $a_j=1$ one has the sharper
$O(J^2\log J)$. First separate the bounded number of lifts by
Cauchy. Equal integer products have the same energy as equal
rational ratios, at most $\sum_{m\le J}2m(J/m)^2$.

Now (7) and (8) give the diagonal assertion of (3) and bound
the weighted off-diagonal by
$$
 \ll p^{-1/2}\Big(\sum_r m_r^2\Big)^{1/2}
             \Big(\sum_r|\mathcal T_\chi(r)|^2\Big)^{1/2}
         +\frac Jp\sum_j a_j^2.
$$
This proves (3) by (9) and (10), after rescaling $\epsilon$.

## 4. A single rectangle

Keep $R$ fixed. Expand the square in (5) with $u=hk$ as in
(7). The point mass of (8) gives the main term up to the factor
$p/(p-1)$, and the $O(p^{-1})$ remainder costs at most
$O(J/p)\|b\|_2^2$. The trace term, including $j=k$, is a
bilinear form in $j^{-1}$ and $k$ with weights $b_j$ and
$\overline{b_k\chi(k)}$, divided by $\sqrt p$ up to $p/(p-1)$.

Take $M=J$ and the arbitrary set of inverses of $1,\ldots,J$.
Split $k$ into dyadic intervals $[D,2D)$, padding the last
with zeros. Use [Fouvry, Kowalski, Michel and Sawin,
Theorem 1.3(2), preprint version 4](https://arxiv.org/pdf/2511.09459v4#page=5)
with $c=1$ and $l=14$. For $10p^{3/28}\le D\le J$ the upper
length condition $D\le p^{1/2+3/56}$ holds for large $p$.
The bound for a block divided by $\sqrt p\|b\|_2^2$ is
$$
 \ll_\epsilon p^\epsilon
 \left(\frac{MD}{p}\right)^{1/2}
 \left(\frac1M+\left(\frac{p^{7/8}}{MD}\right)^{1/14}\right)^{1/2}
 \ll_\epsilon p^{-1/224+\epsilon}.
$$
Here $M\asymp\sqrt p$ and $MD\ll p$. Smaller blocks cost
$O(\sqrt{MD/p})$ by the pointwise trace bound and Cauchy.
Absorb the dyadic logarithm into $\epsilon$. This proves (5)
subject to the ratio lemma. The cited input requires ordinary
geometric monodromy of the trace sheaf, which we check in Section 7.

## 5. The group for multiplicative convolution

Work over $\overline{\mathbb Q}_\ell$ for an auxiliary prime
$\ell\ne p$ with a fixed complex realization. All group
comparisons below are geometric unless marked arithmetic.
Use the weight-zero rank-two Kloosterman sheaf with trace
$-f$ and determinant one. Put
$$
 Q_{\mathbf c}=\bigotimes_{i=1}^4 [\times c_i]^*\mathrm{Kl}_2,
 \qquad P_{\mathbf c}= Q_{\mathbf c}(1/2)[1].
$$
The four signs cancel in the trace of $Q_{\mathbf c}$.
By [independence of distinct Kloosterman translates](https://arxiv.org/pdf/1405.2293#page=17)
the ordinary connected geometric group on the direct sum of
the four rank-two factors is $\mathrm{SL}_2^4$. Thus $Q$ is
geometrically irreducible and self-dual. Applying the same
independence to the union of two sets of factors shows that
the two tensor products can be geometrically isomorphic only
for identical sets. In particular $P$ has no nonidentity
multiplicative translation symmetry by Section 3.1.

At zero the four [unipotent blocks of size two](https://arxiv.org/pdf/1609.09628#page=9)
tensor to blocks
of lengths $5,3,3,3,1,1$ by the $\mathrm{SL}_2$ tensor rule.
At infinity, after the tame quadratic pullback, the phases are
$$
             2(\pm\sqrt{c_1}\pm\sqrt{c_2}
                \pm\sqrt{c_3}\pm\sqrt{c_4})z
$$
up to tame factors by [Fu and Wan, Theorem 2.1](https://arxiv.org/pdf/0812.4994#page=9).
None vanish. Indeed for any choices of roots $a,b,c,d_0$ we
have $a^2+b^2=c^2+d_0^2$. If $a+b+c+d_0=0$, substitution gives
$2(a+c)(a+d_0)=0$, contradicting distinctness of the squares.
Thus all 16 slopes are $1/2$ before pullback. The Swan conductor
at infinity is 8.

Use [Katz, *Convolution and Equidistribution*, Chapters 2 and 3](https://web.math.princeton.edu/~nmk/mellin324book.pdf#page=21).
The perverse sheaf $P$ is pure of weight zero, irreducible
and non-Kummer. In the Tannakian category with multiplicative
middle convolution as tensor product, its dimension is the
Euler characteristic, here 8 by Grothendieck–Ogg–Shafarevich.
The tensor unit is $\delta_1$ and the dual is inversion pullback
of Verdier duality. Denote this dual by $P^\vee$. The geometric
identity component acts irreducibly by
[Katz, Corollary 8.3](https://web.math.princeton.edu/~nmk/mellin324book.pdf#page=48)
and the absence of translation symmetries.

### 5.1 The eight weights force the derived group

At the trivial character [Katz, Theorem 16.1 and the proof of
Corollary 16.2](https://web.math.princeton.edu/~nmk/mellin324book.pdf#page=80)
give the arithmetic group a cocharacter with weights
$$
                    -5,-3,-3,-3,-1,-1,0,0.                    \tag{11}
$$
There is one negative weight per unipotent block at zero,
none positive from infinity, and the remaining weights are zero.
Indeed every monomial relation among the semisimple Frobenius
eigenvalues gives a zero sum of their weights by absolute values.
The cocharacter therefore lies in the closure of the powers of
the semisimple part.

Let $S$ be the derived group of the connected geometric group.
It is semisimple and acts irreducibly, since the center acts
by scalars. The arithmetic group normalizes $S$. A connected
torus acts by inner automorphisms on $S$ since the outer
automorphism group is finite. By Schur's lemma the torus of
(11) therefore lies in the product of $S$ with the scalars.
We can read its weights on a maximal torus there, allowing a
common finite reparametrization to lift through a central isogeny.

* Self-duality on $S$ would make (11) symmetric up to a common
  shift. The multiplicities of the two extremes differ.
* More than one simple factor of $S$ would give a tensor
  decomposition of dimensions $2$ and $4$, combining factors
  if needed. After adding 5 the weights would consist of two
  translates of the same four-element multiset with support
  of their union $\{0,2,4,5\}$. Translation distance zero is
  impossible since the lowest multiplicity is one. A positive
  distance $d$ must have both $d$ and $5-d$ in the support,
  so $d=5$. This cannot account for the weight 2.
* The only non-self-dual irreducible representation of a
  simple Lie algebra in dimension 8, up to duality, is the
  standard one of $\mathfrak{sl}_8$. To see this, opposition
  on highest weights leaves only types $A$, $D_{2n+1}$ of
  rank at least 5 and $E_6$. The last two have smallest
  nonzero Weyl orbits at least 10 and 27 respectively.
  For $\mathfrak{sl}_n$ the fundamental dimensions are
  $\binom ni$. For $n\ge4$ the smallest nonfundamental
  dimension is $n(n+1)/2$ by the Weyl dimension formula.
  For $n=3$ the only dimension 8 is the adjoint, and
  $\mathfrak{sl}_2$ has only self-dual irreducibles.

Consequently $S=\mathrm{SL}_8$. This is a statement about
the convolution category. The ordinary rank of $Q$ is 16.

## 6. Which rectangles can share a simple factor?

For a Kummer character $\xi$ write
$P_{\mathbf c,\xi}=P_{\mathbf c}\otimes\mathcal L_\xi$
using ordinary sheaf tensor product. Such twisting is a tensor
autoequivalence for convolution since $\mathcal L_\xi$ is
multiplicative. Thus every one of these objects has connected
derived group $\mathrm{SL}_8$.

For a finite collection of these objects take the joint geometric
group. It is reductive since the direct sum is semisimple.
Its connected derived Lie algebra projects onto each
$\mathfrak{sl}_8$. It is a sum of simple ideals. Exactly one
ideal acts on each eight-dimensional space, since the nonzero
images are commuting ideals of $\mathfrak{sl}_8$. Call that
ideal the one attached to the space.

**Claim.** If the same ideal acts on $P_{\mathbf c,\xi}$ and
$P_{\mathbf c',\xi'}$, then $\xi=\xi'$ and the two corner sets
are proportional.

Indeed write the objects as $A,B$. On the connected derived
group, $B$ is either $A$ or $A^\vee$ up to isomorphism by
the dimension-eight classification. Denote the corresponding
choice by $A'$. The intertwining line inside
$(A')^\vee *_{\rm mid}B$ is preserved by the whole geometric
group by normality. In the convolution category this gives
$$
                       B\simeq A' *_{\rm mid} L                 \tag{12}
$$
for an invertible object $L$ of dimension one. To justify using
weights below, the line is the unique trivial summand on the
connected derived group, of multiplicity one. Frobenius preserves
it as well, so $L$ is a summand of a pure convolution over a
finite field. Equivalently one can pass to a finite extension
and descend the unique geometric projector.

For a pure object $V$ let $P_{V,\eta}(X)$ encode the unipotent
blocks after twisting by $\mathcal L_{\eta}^{-1}$, with a term
$X^{-a}$ for a block of length $a$ at zero, $X^a$ for one at
infinity and constant coefficient chosen to give the Tannakian
dimension at $X=1$. These Laurent polynomials multiply under
middle convolution by [Rojas-León, Proposition 6.1](https://arxiv.org/pdf/1106.1398#page=23).
The proposition applies to pure objects with no Kummer subobjects
or quotients. We use characters over every finite extension.
A punctual object of dimension one gives the polynomial 1.

For $A$ the polynomial is
$$
 P_{A,\eta}(X)=
 \begin{cases}
 P_0(X)=2+2X^{-1}+3X^{-3}+X^{-5}, &\eta=\xi,\\
 8,&\eta\ne\xi .
 \end{cases}                                                     \tag{13}
$$
Duality inverts $X$, preserving the exceptional character
since inversion and ordinary duality both invert Kummer
characters. For $L$ the polynomial is a monomial of coefficient
one by invertibility, applying multiplicativity to its dual.
Equation (12) forces $\xi'=\xi$ by the location of the
non-monomial. It rules out the dual choice since $P_0(X)$
and $P_0(X^{-1})$ have different multiplicities at the two
extremes after any shift. Thus $P_{L,\eta}=1$ for every $\eta$.

A nonpunctual $L$ would now have no tame part at either end.
Indeed any tame character in local monodromy is detected after
a finite extension by quasi-unipotence. The two positive Swan
conductors would give Euler characteristic at least 2 by
Grothendieck–Ogg–Shafarevich, impossible. Hence $L$ is a point
mass and (12) is a multiplicative translation up to a constant
twist. Untwisting the common Kummer character and using the
independence in Section 5 proves the claim.

### 6.1 The convolution which evaluates the ratio

Put
$$
     V_{\mathbf c,\chi}=P_{\mathbf c,\chi}*_{\rm mid}P_{\mathbf c}^\vee .
$$
For $\chi=1$ the endomorphism representation is the unit plus
the irreducible adjoint representation of dimension 63. The
unit here is the arithmetic unit by evaluation and coevaluation.
For $\chi\ne1$ the claim gives two different simple ideals,
so the tensor product is irreducible of dimension 64. In both
cases the non-unit summand has dimension greater than one,
so it is nonpunctual. By purity and geometric semisimplicity of
middle convolution we can write
$$
 V_{\mathbf c,\chi}=\mathbf1_{\chi=1}\delta_1
                 \ \oplus\ F_{\mathbf c,\chi}(1/2)[1]           \tag{14}
$$
with $F$ a geometrically irreducible middle extension, generically
pure of weight zero. Here the indicator in a direct sum means
zero or one copy.

Isomorphic $F$'s must have the same set of acting simple ideals
in the joint group. The adjoint uses exactly the ideal of
$P_{\mathbf c}$. The tensor product for $\chi\ne1$ uses the
two ideals attached to characters $1,\chi$, which cannot be
exchanged between these character classes by the claim.
In either case isomorphism at a fixed $\chi$ forces proportional
corner sets.

## 7. Ordinary ranks and the trace at every ratio

The dimension in (14) is an Euler characteristic. We need the
ordinary rank and a uniform comparison with the complete sum.

### 7.1 Lower bounds from tame inertia

At character 1 and $\chi=1$, the polynomial for the non-unit
summand is
$$
 \begin{aligned}
 P_0(X)P_0(X^{-1})-1
    &=17+\sum_{a=1}^5 n_a(X^a+X^{-a}),\\
 (n_1,n_2,n_3,n_4,n_5)&=(4,9,6,2,2).
 \end{aligned}
$$
At **each** end these blocks occupy
$4+2\cdot9+3\cdot6+4\cdot2+5\cdot2=58$ dimensions.
For $\chi\ne1$ the polynomial at character 1 is
$8P_0(X^{-1})$. At infinity the unipotent blocks occupy
$8(2+3\cdot3+5)=128$ dimensions.

### 7.2 Matching upper bounds and the boundary term

Let $V_!$ be the same convolution with compact supports.
By the [middle convolution construction](https://web.math.princeton.edu/~nmk/mellin324book.pdf#page=22)
and [the negligible cone of the comparison map](https://arxiv.org/pdf/1106.1398#page=3),
there is an exact sequence of perverse sheaves
$$
             0\longrightarrow L[1]\longrightarrow V_!
              \longrightarrow V_{\mathbf c,\chi}\longrightarrow0
                                                                    \tag{15}
$$
where $L$ is lisse on **all** of $\mathbb G_m$, geometrically
a successive extension of tame rank-one sheaves. Here $L$ is
the kernel sheaf for (15), unrelated to the line in (12).

For generic $r$ the compactly supported fibre comes from
$$
 \mathcal B_r(u)=\mathcal L_\chi(u)\otimes Q_{\mathbf c}(u)
                                      \otimes Q_{\mathbf c}(u/r)
$$
with total shift and twist $[2]\,(1)$. Indeed $Q$ is self-dual,
and the convolution variable in the inverted second factor is
$r/u$. Generically all 256 slopes at infinity are $1/2$. After
quadratic pullback the possible cancellations are between
nonzero signed sums from Section 5, one scaled by $1/\sqrt r$,
which excludes just finitely many $r$. There is no global
invariant or coinvariant generically, and zero is tame. Thus
$H_c^1(\mathbb G_m,\mathcal B_r)$ has dimension 128 and is the
only nonzero compactly supported cohomology group.

At zero there are no invariants if $\chi\ne1$. For $\chi=1$
the dimension of invariants is $\binom84=70$. Indeed the tensor
of eight standard $\mathrm{SL}_2$ representations contains only
even highest weights. Each irreducible contributes one invariant
under a regular unipotent and one vector of weight zero, so it
suffices to count weight-zero vectors.

On a dense open, the boundary invariants embed into $H_c^1$
by the exact sequence for extension by zero versus middle
extension on $\mathbb P^1$. There are no invariants at infinity.
The invariant space at zero has weights at most zero before
the twist, hence at most $-2$ after $(1)$. It maps to zero
in the pure weight $-1$ generic local system $F(1/2)$ of
(14). These weight statements follow from the local weight
bound for middle extensions, also used in
[Katz's proof of Theorem 16.1](https://web.math.princeton.edu/~nmk/mellin324book.pdf#page=80).
Consequently the ranks of $F$ are at most $128-70=58$ and
$128$ respectively. Both match Section 7.1. On that open $L$
is exactly the boundary contribution for $\chi=1$ and zero
otherwise.

The trace of $L$ is therefore $O(p^{-1})$ at **every** rational
point. For clarity, its geometric rank-one constituents have
finite order because Frobenius permutes their finite multiset
and acts on tame characters by a power of $p$. After a finite
field extension and a power cover of $\mathbb G_m$, the
geometric action is unipotent. Filter by geometric invariants
and repeat on the quotient. The graded pieces are constant
geometrically, so their weights on the dense open propagate
everywhere. Weights can be checked after this cover by taking
powers of Frobenius. The rank is bounded by 70.

Finally the trace of $V_!$ is $C_{\mathbf c,\chi}(r)$ by the
trace formula with $[2]\,(1)$. Additivity in (15) gives exactly
$$
 C_{\mathbf c,\chi}(r)=\mathbf1_{\chi=1,\ r=1}
       -p^{-1/2}T_{\mathbf c,\chi}(r)-\operatorname{tr}L(r).
$$
This avoids extending a generic-stalk formula by assumption
at the exceptional ratios.

### 7.3 Conductor and non-solvability

Grothendieck–Ogg–Shafarevich expresses the dimension 63 or
64 as the sum of Swan conductors and the rank drops inside
$\mathbb G_m$, including the two end Swan conductors in the
sum. Together with the rank bound this gives bounded conductor
for the middle extension to $\mathbb A^1$. This also bounds its
complexity on the affine line, since the rank and compact Betti
numbers are bounded. In both cases the
unipotent blocks of length 5 at infinity give a nonidentity
unipotent in ordinary geometric monodromy. An irreducible
solvable algebraic group in characteristic zero has trivial
unipotent radical by normality and irreducibility, so its
identity component is a torus. It cannot contain such an
element, whose powers have connected unipotent closure.
This proves the remaining part of the ratio lemma.

## 8. Checks and the outstanding estimate

The [calculation](checks/scalar_ratios.py) forms a matrix of
rectangle products on each denominator line. For $h=2$ it
takes a Gram matrix in the two scalar indices. For all gaps
it orders field elements by powers of a generator, then uses
circular correlation to sum over scalars and to compute the
mean at each ratio. These are finite calculations in double
precision. The [archived values](checks/scalar_ratios.csv)
use the first prime above $K^4$ and the normalization (1).

| $K$ | $A_2$ | $U_2$ | $\mathbb E_h U_h$ | $\sqrt{\mathbb E_h U_h^2}$ |
| --- | --- | --- | --- | --- |
| 3 | 0.395755 | −0.058757 | 0.001906 | 0.067821 |
| 4 | 0.547180 | −0.035747 | −0.003482 | 0.026335 |
| 5 | 0.648305 | 0.007320 | 0.000265 | 0.014099 |
| 6 | 0.683894 | 0.001063 | 0.000482 | 0.006844 |
| 7 | 0.729694 | −0.001401 | 0.000156 | 0.004156 |
| 8 | 0.766294 | −0.000967 | — | — |
| 9 | 0.790227 | −0.000996 | — | — |
| 10 | 0.811401 | −0.000529 | — | — |

The dashes mark sizes where only the fixed gap was computed.
At $K=10$ the signed sum from $1<q(j,k)\le3$ is $0.0000572$
and the corresponding absolute sum is $0.031073$. The larger
ratios change the sign. Small examples do not give a decay rate.

The [tests](checks/test_scalar_ratios.py) check direct enumeration
of all gaps at $K=3$, the earlier grouped squares, ratio counts
when different rational lifts coincide, the character and coset
identities, the weight polynomial and the numerical archive.
[MixedScalarRatios.lean](BitstringSieve/MixedScalarRatios.lean)
checks finite steps including the grouped off-diagonal identity,
change of gap variable, equality of ratio and product energies,
the product fibre bound, the signed root obstruction, weight
arithmetic and rank counts. The geometric arguments and the
analytic estimates are outside Lean. From this directory run

```text
python -B checks/scalar_ratios.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

### The next question

Write $\widehat U(\chi)=\mathbb E_h\chi(h)U_h$. Fourier inversion
and Parseval give
$$
 U_2=\sum_\chi\overline{\chi(2)}\widehat U(\chi),\qquad
 \mathbb E_h|U_h|^2=\sum_\chi|\widehat U(\chi)|^2.
$$
Theorem 2 controls each coefficient but there are $p-1\asymp K^4$
of them. Can one show that the **sum of their squares is $o(1)$**?
That would settle the signed estimate for almost all gaps.
The character comparison in Section 6 separates simple factors
before the short scalar sums. To use it here one must save after
summing over the characters with those short sums still present.
The fixed gap additionally requires control of the phases in the
first identity.

The [gap character second moment](GAP_CHARACTER_MOMENT.md)
takes up this question. It gives a proof for review of the
mean-square estimate, including a version with the square
taken separately on each denominator line.
