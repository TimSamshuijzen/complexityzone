# Monodromy of the quartic family and covariance on short blocks

The [level-translation reduction](LEVEL_TRANSLATES.md#6-the-remaining-correlation-within-blocks)
leaves a covariance of fluctuations of two sums on each block.
This note studies the actual point counts in the first sum.
For each rectangle the geometric monodromy group is **the full
orthogonal group in dimension six**. Different translates can be separated
even when their singular levels overlap. This gives a square-root
estimate for the mixed differences on a single edge and a limit
law for the covariance on short blocks.

There is a size restriction in passing from individual terms to
the two sums. Section 2 gives the range and compares it with the
original gap-two problem. **The signed estimate for the full
sample and the prime-tuple conjecture remain open.**

## 1. Statements

Work over a finite field of size $q$ and characteristic $p>3$.
Use the additive character $\psi(x)=e_p(\operatorname{Tr}(x))$,
compatible under extension. Let $\mathbf c=(a,b,c,d)$ have four
distinct nonzero entries with $a+b=c+d$. In the rectangle these
are the corners in diagonal order. Write
$$
 \begin{aligned}
 f(t)&=q^{-1/2}\sum_{x\ne0}\psi(x+t/x),&
 H_{\mathbf c}(t)&=\prod_{i=1}^4 f(c_it),\\
 P_{\mathbf c}(r)&=\#\{X\in(\mathbb F_q^\times)^4\mid
            \textstyle\sum_i X_i=1,\ \sum_i c_i/X_i=r\},&
 \tau_{\mathbf c}(r)&=\frac{P_{\mathbf c}(r)-(q^2-4q+11)}q
                 \quad(r\ne0).
 \end{aligned}
$$
The critical polynomial is monic of degree eight,
$$
 D_{\mathbf c}(T)=
 \prod_{\epsilon\in\{\pm1\}^4/\{\pm1\}}
 \left(T-\left(\sum_i\epsilon_i\sqrt{c_i}\right)^2\right).
$$
Take roots in the algebraic closure. Changing their signs just
permutes the factors, so $D$ is defined over the base field.
A regular level has $rD_{\mathbf c}(r)\ne0$. Let $\phi_{\mathbf c}$
equal $\tau_{\mathbf c}$ there and zero elsewhere. Use $\mathbb E$
for the uniform mean over a field variable.

**Theorem 1 (geometry).** The rank-six orthogonal local system
$V_{\mathbf c}$ of [Section 3](#3-the-quartic-family) has geometric
monodromy $\mathrm O_6$. At regular levels its trace is
$\tau_{\mathbf c}(r)$ and its determinant is the quadratic character
$\chi_q(D_{\mathbf c}(r))$. It is tame everywhere. The connected
geometric monodromy for distinct translates, together with distinct
affine Kloosterman factors, is the product of their groups
$\mathrm{SO}_6$ and $\mathrm{SL}_2$.
Here and below the labels are

* for $\phi_{\mathbf c}(r+s)$, the **unordered** set of four entries
  together with the shift $s$,
* for $f(\lambda(r+b))$, the pair $(\lambda,b)$ with $\lambda\ne0$.

More general affine substitutions on quartics reduce to these
since $\phi_{\mathbf c}(\lambda(r+s))=\phi_{\mathbf c/\lambda}(r+s)$.

**Theorem 2 (complete moments).** Take a product of $L$ factors
of these two kinds. If each label appears at most four times,
its mean is the product of the following entries, one per label,
up to $O_L(q^{-1/2})$.

| Multiplicity | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: |
| Quartic | 0 | 1 | 0 | 3 |
| Kloosterman | 0 | 1 | 0 | 2 |

For arbitrary fixed $L$ a label occurring an odd number of times
still gives $O_L(q^{-1/2})$, regardless of all other multiplicities.
The constants are uniform in the field and the labels.
Section 7 explains where determinant relations can enter at
higher orders. With a factor $\psi(\xi r)$, $\xi\ne0$, the
mean is $O_L(q^{-1/2})$ for **every** multiplicity pattern.

For example, set $A(r)=\phi_{\mathbf c}(r+s)-\phi_{\mathbf c}(r)$
and $B(r)=f(\lambda(r+s))-f(\lambda r)$, with $s,\lambda\ne0$.
Then, in the order displayed,
$$
 \boxed{\mathbb E_r(AB,A^2,B^2,A^4,B^4,A^2B^2)
      =(0,2,2,12,10,4)+O(q^{-1/2}).}                         \tag{1}
$$
For the fourth powers, the two pure terms contribute twice
the fourth moment and the term with two copies of each endpoint
contributes six. Each of the four terms in $AB$ already has
square-root cancellation. This includes coincident endpoints.

## 2. Covariance on a translated block

Take real coefficients on distinct corner sets and on distinct
nonzero slopes, with $\sum a_{\mathbf c}^2=\sum b_\lambda^2=1$.
Write
$$
 U(r)=\sum a_{\mathbf c}\phi_{\mathbf c}(r),\qquad
 Z(r)=\sum b_\lambda f(\lambda r),\qquad
 L_1=\|a\|_1\|b\|_1 .
$$
Let $I$ be **any** set of $H$ distinct field elements. For a
uniform starting level $u$ put
$$
 C(u)=\mathbb E_{i\in I}U(u+i)Z(u+i)
       -\mathbb E_{i\in I}U(u+i)\,\mathbb E_{j\in I}Z(u+j).
$$

**Corollary 3.** Uniformly in the block and the coefficients,
$$
 \boxed{\mathbb E_u C=O(L_1/\sqrt q),\qquad
 \mathbb E_u C^2=\frac{H-1}{H^2}+O(L_1^2/\sqrt q).}              \tag{2}
$$
Indeed, the matrix $K_{ij}=\mathbf1_{i=j}/H-1/H^2$ writes $C$
as $\sum K_{ij} U(u+i)Z(u+j)$. Its absolute entries sum to
$2(1-1/H)$ and its squared entries sum to $(H-1)/H^2$.
Put $X_{ij}(u)=U(u+i)Z(u+j)$. Theorem 2 gives
$$
 \mathbb E_u X_{ij}(u)X_{kl}(u)
     =\mathbf1_{i=k}\mathbf1_{j=l}+O(L_1^2/\sqrt q).
$$
The two diagonal coefficient sums
are exactly the two unit squared norms. Summing with weights
$K_{ij}K_{kl}$ proves (2). In particular $H=2$ recovers
$\mathbb E A^2B^2$ in (1), since the covariance equals $AB/4$.
For support sizes $R,T$ the second moment is asymptotic to
$(H-1)/H^2$ when $H\ge2$ and $HRT=o(\sqrt q)$.

**Corollary 4 (limit law).** If $H\to\infty$ and
$H L_1=q^{o(1)}$, then $\sqrt H\, C(u)$ tends in distribution
to a standard real Gaussian as $q\to\infty$.

First consider $H^{-1/2}\sum_i U(u+i)Z(u+i)$. In its $k$th
moment the total error from individual trace estimates is
$O_k(H^{k/2}L_1^k/\sqrt q)=o(1)$. A shift used an odd number
of times forces an odd label at that shift. For even $k$,
the terms with $k/2$ distinct shifts are pair partitions.
Each contributes one after summing the matching coefficients,
with a factor $(H)_{k/2}/H^{k/2}\to1$ for the distinct choices,
where $(H)_j$ is a falling factorial. The remaining even
patterns have $O_k(H^{k/2-1})$ choices. Their main terms per
choice are bounded in terms of $k$ alone. Indeed all occurrences
of each label can be paired within the shift, each pairing
costs at most one by the squared norms, and invariant dimensions
are bounded by $6^{2k}$. Thus the moments converge to the
Gaussian ones, which determine the law. Finally
$\mathbb E_u|\mathbb E_i U(u+i)|^2=H^{-1}+O(\|a\|_1^2/\sqrt q)$
and likewise for $Z$. By Cauchy the subtracted product of means
times $\sqrt H$ tends to zero in $L^1$, proving the claim.

### Sampling disjoint blocks

In the prime field take any arithmetic ordering of nonzero
step $d_0$ and split it into $M_0=\lfloor p/H\rfloor$ complete
blocks of length $H$, leaving the remainder aside. Then (2)
holds for the mean over **these disjoint blocks** upon replacing
$q^{-1/2}$ in both errors by
$$
             \frac{\log(2H)\log(2p/H)}{\sqrt p}.              \tag{3}
$$
In particular this does not cost a factor of $H$, even when
only a few starts are sampled.

Here is the completion argument. Expand $C$ as the difference
of two terms, the first averaging $UZ$ over one index and the
second averaging $U,Z$ over two independent indices. In the
expansion of $C^2$ this gives terms averaging over two, three
or four indices. Consider any such term with $m$ independent
indices, coefficient $H^{-m}$ and block average $1/M_0$.
Fix the differences $v_i$ of indices from the first, with
$v_1=0$. There are at most $(2H-1)^{m-1}$ choices. For given
differences the first index lies in an interval $J_0$ of length
$l\le H$, possibly empty, by intersecting the translated index
intervals. The corresponding first levels form the set
$$
       E=\{u_0+d_0(bH+i):0\le b<M_0,\ i\in J_0\}.
$$
All $M_0l$ points are distinct. Every other factor is now
evaluated at a fixed translate of that first level.

For the Fourier transform normalized by $1/p$,
$$
 \sum_n|\widehat{\mathbf1_E}(n)|
   =p^{-1}\sum_{|n|\le(p-1)/2}|S_{M_0}(Hn)S_l(n)|
      \ll \log(2H)\log(2p/H),\qquad S_j(n)=\sum_{a=0}^{j-1}e_p(an).
$$
We absorbed the step by permuting frequencies. Group $n$ by
the nearest integer $t$ to $Hn/p$. In this group
$|S_l(n)|\ll H/(1+|t|)$ by the geometric series bound. The
distances of $Hn/p$ from $t$ on either side are spaced by
$H/p$. Thus the sum of $|S_{M_0}(Hn)|$ in the group is
$O((p/H)\log(2p/H))$ by bounding the nearest terms by
$M_0\le p/H$ and using the harmonic sum for the rest.
Summing over $t$ proves the bound.

For each choice of trace labels and differences, completion
using Theorem 2 gives the usual main term times $|E|$ and
an error $O(\sqrt p\log(2H)\log(2p/H))$ in the unnormalized
sum over $E$. The main terms are exactly those for all starts
because equality of labels is determined by the relative
positions. Summing errors costs at most
$(2H-1)^{m-1}/(M_0 H^m)\ll_m 1/p$ before the coefficient
one-norms, since $M_0H>p/2$. This gives (3).

The same proof for any fixed number of factors transfers the
moment argument of Corollary 4. In that argument the normalization
by $\sqrt H$ simply adds the same factor $H^{k/2}$ as before.
Thus the empirical distribution of $\sqrt H\, C$ over the
complete disjoint blocks tends to the standard Gaussian when
$H\to\infty$ and $H L_1=p^{o(1)}$. If the remainder is joined
to the last block, one changed observation does not affect
convergence in distribution.

### Comparison with gap two

Use the [original notation](LEVEL_TRANSLATES.md#1-the-correlation-and-the-new-estimates)
with $q=p\asymp K^4$ and $J=K^2$. For fixed $d,e$, taking rows
and columns unordered leaves $\binom K2^2$ different corner sets.
Indeed $dy-ex$ is injective on the grid for sufficiently large
$K$, since the differences are $O(K^3)<p$ in absolute value
and $(d,e)=1$ with $d,e>K$. The slopes $2j$ are also distinct.

For **one rectangle against the entire weight** $W_{de,2}$,
even after shifting the two inputs separately, the mean is
$O(J/(K\sqrt p))=O(1/K)$. The same bound holds for the mean
of the block covariance, uniformly in $H$. For a unit Euclidean
combination of $R$ rectangles this becomes $O(\sqrt R/K)$.
Here the first-moment estimate is homogeneous in both inputs
and needs no normalization of $W$.
This gives cancellation up to $R=o(K^2)$ for that mean.
For the mean over the complete disjoint blocks just described,
the bound is $O(\log(2H)\log(2p/H)\sqrt R/K)$ by (3).
Thus $R=o(K^2/\log^4 p)$ works for **all** equal block
lengths with the full $W$.

The original $Y_{de}$ has coefficients $4\sqrt p/K^4$ on
$\asymp K^4$ corner sets, so its coefficient one-norm is
$\asymp K^2$. The one-norm for $W$ can be of order $K$.
Summing the complete estimates absolutely can therefore give
a bound of order $K$ where we need $o(1)$.
A Gaussian law for small subfamilies alone cannot settle the
[within-block estimate (17)](LEVEL_TRANSLATES.md#6-the-remaining-correlation-within-blocks).
The [rectangle overlap study](RECTANGLE_OVERLAPS.md) uses the
denominator average as well. It controls arbitrary rectangle
weights in a complete second moment and separates the contribution
from rectangles sharing rows or columns.

## 3. The quartic family

Fix $\ell\ne p$ and use geometric Frobenius on
$\overline{\mathbb Q}_\ell$-sheaves with a complex embedding.
Put $\mathcal R=\{z:D_{\mathbf c}(z)=0\}$ over the algebraic
closure, with multiplicities $\nu_z$. On
$U=\mathbb P^1-(\{0,\infty\}\cup\mathcal R)$ use the family
$$
 \sum_{i=1}^5 X_i=0,\qquad
 \sum_{i=1}^5 c_i\prod_{j\ne i}X_j=0,\qquad c_5=r .
$$
By the [node and intersection computations](QUARTIC_FIBRES.md#4-the-nonzero-levels)
blowing up the ten disjoint boundary nodes gives a smooth proper
family $\pi$ of K3 surfaces. Indeed the nodes are constant
sections with nondegenerate quadratic terms in every fibre.
In the relative blowup charts the strict transform meets the
exceptional plane along a smooth conic, so the relative Jacobian
criterion applies there too. The ten exceptional curves and
ten strict transforms of the lines are relative divisors.
Choose sixteen with nonsingular intersection matrix, the same
choice over all $U$. Take their orthogonal complement in
$R^2\pi_*\overline{\mathbb Q}_\ell(1)$. This is $V_{\mathbf c}$,
lisse, pure of weight zero, rank six, with an arithmetic
orthogonal pairing. Its trace is $\tau_{\mathbf c}$.

For $z\in\mathcal R$ we also know $\tau_{\mathbf c}(z)$ is the
trace of $6-\nu_z$ eigenvalues of weight zero, compatibly over
all extensions of a field defining $z$. This uses the separate
resolution of that surface and removal of the additional
exceptional classes, including their Frobenius permutation.
Identification with the inertia invariants of $V$ requires an
argument, given in Section 5.

### 3.1 Colliding critical values

A zero signed sum is impossible by the
[elliptic-curve calculation](QUARTIC_FIBRES.md#31-the-elliptic-trace).
If two distinct sign classes give the same square, orient the
two sums to be equal. The terms reversed must sum to zero.
One or two terms are impossible by nonvanishing and distinct
squares. Exactly three are reversed, so the common level is
the omitted corner. For a fixed sign class there is at most
one partner, since the four corners are different.

Thus $\nu_z\le2$. If every class had a partner, all four
corners would occur as double levels. Every triple of roots
would admit signs summing to zero. Given two roots $x,y$,
the other two corners would then have to use both values
$(x\pm y)^2$. In particular
$$
 c+d=2(a+b),\qquad b+d=2(a+c).
$$
Subtracting gives $3(b-c)=0$, a contradiction. There are
at least two simple roots of $D$, and $\sum_z\nu_z=8$.

## 4. Recovering irreducibility from the product transform

All the [orbit identities (11) to (13)](QUARTIC_FIBRES.md#43-the-exact-product-formula)
hold over every finite extension by the same counts and additive
orthogonality. Write $\alpha_q$ for the trace of the smooth
boundary cubic, the sum of two weight-one eigenvalues. We use
$$
 \begin{aligned}
 H_{\mathbf c}(t)
 &=q^{-1/2}\sum_{r\ne0}\tau_{\mathbf c}(r)f(tr)
                  -\frac{2q+(q+1)\alpha_q}{q^2}\quad(t\ne0),\\
 \sum_{r\ne0}\tau_{\mathbf c}(r)&=-5-(1+\alpha_q)/q,\\
 \sum_{r\ne0}\tau_{\mathbf c}(r)\psi(ur)
 &=\sum_{t\ne0}H_{\mathbf c}(t)\psi(-t/u)
                +q^{-2}-(\alpha_q-3)/q\quad(u\ne0).
 \end{aligned}                                                \tag{4}
$$
In the last line the term $q^{-2}$ is $H_{\mathbf c}(0)$.

We use the normalized rank-two Kloosterman sheaf with trace
$-f$ on the torus. Its geometric group is $\mathrm{SL}_2$,
its arithmetic determinant is one, and distinct affine
pullbacks have joint group the product. For the monodromy and
absence of projective symmetries see
[Fouvry, Kowalski and Michel, Sections 2 and 3](https://arxiv.org/pdf/1405.2293#page=17)
and [Katz, Gauss sums, Kloosterman sums and monodromy groups](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf).
These geometric results apply over the algebraic closure, so
the distinct maps can have coefficients in a finite extension.
For the local description see also
[Perret-Gentil, Proposition 4.1](https://arxiv.org/pdf/1609.09628#page=9).
We give a way to track the arithmetic normalization in Section 5.

For two corner sets, orthogonality gives
$\sum_{t\ne0}f(tr)f(ts)=q\mathbf1_{r=s}-1-1/q$ for $rs\ne0$.
Using (4), the bounded mass and $|\tau|\le6$, we get
$$
 \begin{aligned}
 q^{-1}\sum_{r\in U\cap U'}\tau_{\mathbf c}(r)\tau_{\mathbf c'}(r)
 &=q^{-1}\sum_{t\ne0}H_{\mathbf c}(t)H_{\mathbf c'}(t)
                                     +O(q^{-1/2})\\
 &=\mathbf1_{\{\mathbf c\}=\{\mathbf c'\}}+O(q^{-1/2}).
 \end{aligned}                                                 \tag{5}
$$
Braces in (5) mean the sets of entries. On the right each
Kloosterman factor occurs once or twice. A single occurrence
kills the invariants. Each pair contributes exactly its alternating
pairing. This proves the second equality by the trace formula
and the Riemann hypothesis over finite fields.

Here and below we use [Deligne, Weil II](https://www.numdam.org/item/PMIHES_1980__52__137_0/),
in particular geometric semisimplicity, the weight bound on
compactly supported cohomology and local monodromy purity.
On the left of (5) apply the trace formula to $V\otimes V'$
over the common open. On passing to extensions of degree $m$
the leading term is a power sum $\sum_i\eta_i^m$ on geometric
coinvariants, with $|\eta_i|=1$. Indeed the coinvariants identify
with invariants by geometric semisimplicity, and one can evaluate
Frobenius at a rational point after enlarging the base field.
The other terms after division by $q$ are $O(q^{-1/2})$, here
with the two sheaves fixed. A sum of powers of distinct complex
units with fixed coefficients tending to zero has every
coefficient zero, by averaging against each opposite power.
Thus the dimension is one for equal sets and zero otherwise.
By orthogonality and semisimplicity this proves geometric
irreducibility and excludes geometric isomorphism for different
sets. Restricting to a smaller common open does not affect the
geometric image.

## 5. Determining the invariant stalks

This is the key step for distinguishing a translation from a
change of corners. The weight-zero and lower terms of the
**twisted** identity in (4) determine the finite invariant
stalks, even at collisions.

### 5.1 Separating weights

Let $j$ include an open curve in $\mathbb P^1$, and let $F$
be lisse, pure of weight zero, with no geometric invariants
or coinvariants. Over a field splitting the missing points,
$$
 \sum_{x\ {\rm in\ the\ open}}\operatorname{tr}F(x)
 =-\operatorname{Tr}(\mathrm{Fr}\mid H^1(\mathbb P^1_{\bar k},j_*F))
   -\sum_{z\ {\rm missing}}\operatorname{Tr}(\mathrm{Fr}_z\mid F^{I_z}).
                                                               \tag{6}
$$
Use the ordinary direct image, with invariant stalks at the
punctures. The projective $H^1$ is pure of weight one. Indeed
it is the image of $H_c^1$ in ordinary $H^1$ by the boundary
sequence and Leray, so the compact support bound and its dual
give the two inequalities. The invariant stalks have weights
at most zero. More precisely, [Weil II, Theorem 1.8.4 as stated
by Scholl](https://www.dpmms.cam.ac.uk/~ajs1005/preprints/weil.pdf#page=5)
gives monodromy purity. After killing the finite part of inertia,
a block of length $k$ has its kernel line in weight $1-k$.
Taking invariants of the finite part preserves the upper bound.
For tame inertia we get exactly one such line per Jordan block
with eigenvalue one.

We compare (6) over **all** extensions, holding the twist parameter
fixed in the base field. The character values on base points
are then raised to the extension degree. Finite sums of powers
of nonzero eigenvalues with signed coefficients agree only
if the coefficients of each distinct eigenvalue agree, by
Vandermonde inversion. Thus terms of weights at most zero can
be compared separately. Equality for all sufficiently large
degrees works just as well.

### 5.2 The product side

Write $Q$ for the tensor of the four normalized Kloosterman
sheaves at $c_it$. For $u\ne0$ twist by the Artin-Schreier
sheaf of $\psi(-t/u)$. At infinity the Kloosterman sheaf has
both breaks $1/2$ by total wildness, rank two and Swan one
(the Swan conductor of each break piece is integral). The
tensor has breaks at most $1/2$. The linear twist has break
one and leaves no invariant or coinvariant at infinity.

At zero each factor has a single unipotent block of size two.
The invariant eigenvalue is $q^{-1/2}$. Indeed apply (6) first
to one untwisted factor. Its sum on the torus is $-q^{-1/2}$
and it has no invariant at infinity. The second eigenvalue is
$q^{1/2}$ by the Frobenius action on the monodromy operator.
This also gives arithmetic determinant one since the geometric
group is $\mathrm{SL}_2$. At zero the four local representations
can be put in the same basis form. Diagonalize Frobenius and
rescale the second vector to give the same nonzero nilpotent
operator for a fixed tame generator. The twist is trivial there.
The fourth tensor power of the standard two-dimensional
representation decomposes into two trivial copies, three
symmetric squares and one symmetric fourth power, by successive
tensoring with the standard representation. Its invariant lines
under this unipotent have Frobenius trace $2+3/q+1/q^2$.

Consequently the part of the last right hand side of (4)
of weight at most zero is exactly
$$
             -(2+3/q+1/q^2)+q^{-2}-(\alpha_q-3)/q
                         =-2-\alpha_q/q.                      \tag{7}
$$

### 5.3 The quartic side

Write $i_z$ for the Frobenius trace on $V^{I_z}$. The linear
twist by $\psi(ur)$ preserves geometric irreducibility of rank
six. At infinity it leaves no invariants except possibly for
at most six nonzero $u$ over the algebraic closure. Indeed
the inverse linear characters on geometric inertia are pairwise
distinct, since a nonzero difference has break one. Their
eigenvectors in a six-dimensional space are linearly independent.
This step makes no prior tameness assumption on $V$.

For every other nonzero $u$, (6) and the separate resolution
at critical points show that the weight at most zero part on
the left is
$$
             -i_0+\sum_{z\in\mathcal R}
                      (\tau_{\mathbf c}(z)-i_z)\psi(uz).
$$
Equate this with (7). In each sufficiently large field splitting
$\mathcal R$, the Fourier transform of the difference from (7)
is thus zero off at most seven frequencies, including zero.
More explicitly, the function being transformed has coefficient
$2+\alpha_q/q-i_0$ at zero and $\tau_{\mathbf c}(z)-i_z$ at $z$.
It is supported at at most nine points. For a nonzero function
the product of the two support sizes is at least $q$ by
Parseval and Cauchy. Hence for $q>63$ all these coefficients
vanish. Taking all extensions and separating power sums again
now determines the eigenvalue multisets at zero and at each $z$.

In the untwisted mass identity in (4) the critical terms cancel
against their stalks in (6). The same comparison gives
$$
 \boxed{i_0=2+\alpha_q/q,\qquad i_z=\tau_{\mathbf c}(z)
       \ (z\in\mathcal R),\qquad i_\infty=3+1/q.}              \tag{8}
$$
It also gives $H^1(\mathbb P^1_{\bar k},j_*V)=0$ since
there are no weight-one terms.

Here is the descent detail needed to recover Frobenius over
the original residue fields. In (6) over an arbitrary field
sum only over rational punctures. Over further extensions the
contribution of an orbit of degree $d$ is the trace on the
direct sum of the $d$ stalks with Frobenius cycling them.
The same applies to the traces from the separate resolutions
and their twists. The weights stay the same since the $d$th
powers are the residue-field eigenvalues. Thus the comparison
and support argument above work over any sufficiently large
field, using just its rational critical levels. This gives
the finite equalities in (8) at all large degrees over each
point's own residue field, which suffices by Vandermonde.
The untwisted comparison then gives the equality at infinity
over the original field as well.

## 6. From stalks to the orthogonal group

### 6.1 Tameness and determinant

By (8) the invariant dimensions are $4,4,6-\nu_z$ at zero,
infinity and each critical level respectively. The dimension
drops sum to $2+2+8=12$. By Grothendieck-Ogg-Shafarevich,
$$
 0=\chi(\mathbb P^1_{\bar k},j_*V)
     =2\cdot6-\sum_x(6-\dim V^{I_x})-\sum_x\mathrm{Swan}_x(V).
$$
Here $H^0,H^2$ vanish by irreducibility and $H^1$ vanishes by
Section 5. All Swan conductors vanish. The weights on the
invariant lines therefore give the following local information
about a tame generator.

| Place | Weights on invariants | Jordan blocks with eigenvalue one |
| --- | --- | --- |
| $0$ | $0,0,-1,-1$ | $1,1,2,2$ |
| $\infty$ | $0,0,0,-2$ | $1,1,1,3$ |
| $z\in\mathcal R$ | $6-\nu_z$ copies of zero | $6-\nu_z$ blocks of size one |

At the first two places these blocks exhaust dimension six.
At a critical level the fixed space is nondegenerate. Indeed
the generalized one-space is the fixed space and is orthogonal
to the other generalized eigenspaces. On its complement the
isometry has no eigenvalue one. In dimension one this is a
reflection on the full space. In dimension two its determinant
is positive one since eigenvalues pair with their reciprocals
and any unpaired eigenvalues are $-1$ in even number.

It follows that $\det V$ and the Kummer character of $D$ have
the same inertia everywhere. The quotient is geometrically
constant because $\mathbb P^1$ has no nontrivial connected
geometric étale cover. At infinity the Kummer character is
trivial since $D$ is monic of even degree. For $V$ the three
size-one blocks have invariant eigenvalues one, and the length
three chain has successive eigenvalues $q^{-1},1,q$ on its
graded pieces by (8) and the monodromy relation. Their product
is one. This fixes the constant and proves the determinant
formula over the original field.

### 6.2 Full monodromy

Let $G\subseteq\mathrm O(V)$ be the geometric Zariski closure
over $\overline{\mathbb Q}_\ell$. Its identity component $G^0$
is reductive. The unipotent radical has a nonzero fixed space,
which is $G$-invariant by normality, hence all of $V$.
The unipotent at infinity belongs to $G^0$, since the closure
of its powers contains its connected one-parameter subgroup.
Its block of size three forces some irreducible constituent
of $V|_{G^0}$ to have dimension at least three.

The isotypic summands are permuted transitively by $G$, so
all have dimension at least three. An element moving one to
another has $\operatorname{rank}(g-1)\ge3$ by restricting to
that summand. Every inertia element has rank difference at
most two by the table. The resulting permutation representation
therefore extends over the geometric projective line and is
trivial. There is only one isotypic summand. Its multiplicity
is one since the block of length three occurs just once at
infinity. Thus $G^0$ acts irreducibly.

By Section 3 there is a reflection in $G$. Choose a normal
vector $v$ of norm form one, and write $W=v^\perp$. In
$\mathfrak{so}(V)=\bigwedge^2 V$, conjugation by the reflection
preserves the Lie algebra $\mathfrak g$ of $G^0$. Its plus
part lies in $\bigwedge^2 W$, its minus part is $v\wedge M$
for a subspace $M\subseteq W$. The plus part kills $v$ and
preserves $M$ by the bracket with $v\wedge M$. The minus
part preserves $\langle v\rangle+M$ by the formula for a
skew operator $v\wedge m$. Thus this sum is stable under
$\mathfrak g$, hence under the connected group in characteristic
zero. Irreducibility gives $M=W$. Brackets of $v\wedge W$
span $\bigwedge^2 W$. This proves $G^0=\mathrm{SO}_6$ and the
reflection gives $G=\mathrm O_6$.

## 7. Separating labels and taking moments

Suppose two translated quartic systems were geometrically
isomorphic up to a rank-one twist on a common open. At every
inertia group the two fixed spaces have dimension at least
four. In a common six-dimensional space they meet nontrivially,
so the twisting character is trivial on that inertia group.
It is then trivial on the geometric fundamental group. The
unique finite point with nontrivial unipotent blocks for
eigenvalue one is the translated zero, so the shifts agree.
After translating back, (5) forces equal corner sets.

For completeness, the connected joint group has Lie algebra
a subalgebra of a product of simple algebras $\mathfrak{so}_6$
and $\mathfrak{sl}_2$, surjecting to each. Its solvable radical
maps to zero in each factor. In the decomposition into simple
ideals, each factor receives one ideal isomorphically and
the others trivially. Thus the only possible obstruction to
the full product is an identification of two isomorphic
factors. For the Kloosterman factors this was excluded in
Section 4.

For $\mathfrak{so}_6$ any identification carries the standard
six-dimensional representation to an equivalent one. Indeed
the action of $\mathfrak{sl}_4$ on the exterior square gives
an isomorphism onto $\mathfrak{so}_6$ by the wedge pairing,
simplicity and dimension. The Weyl dimension formula for
highest weight $(a,b,c)$ there is
$$
 (a+1)(b+1)(c+1)(a+b+2)(b+c+2)(a+b+c+3)/12 .
$$
Only $(0,1,0)$ gives six. After a change of basis an identification
would therefore give the diagonal Lie algebra. The entire
geometric image normalizes it, so the two matrices of every
element differ by a scalar by Schur's lemma. Those scalars
give a rank-one twist, already excluded. This proves the
connected product assertion of Theorem 1.

Apply the trace formula to the tensor for a product of $L$
factors on their common lisse open. Its rank is at most $6^L$,
at most $10L+1$ points are excluded, and all breaks are at
most $1/2$. By Grothendieck-Ogg-Shafarevich its compactly
supported first Betti number is bounded in terms of $L$.
Purity gives a normalized error $O_L(q^{-1/2})$. Restoring
the finitely many omitted arguments in the given functions
costs $O_L(1/q)$. With a nonzero linear twist, the break one
at infinity kills the coinvariants, since the untwisted breaks
are at most $1/2$. The same conductor argument with break one
gives the twisted bound. Without a twist, the main term is
the trace of Frobenius on the geometric invariants, with the
sign from the Kloosterman convention.

Both connected groups contain minus the identity, so any
odd multiplicity kills the invariants. At even multiplicities
the Kloosterman sign is positive. Through degree four all
connected invariants are fixed by the arithmetic image. For
$\mathrm{SL}_2$ the tensor square splits into the alternating
line and the irreducible symmetric square. This gives invariant
dimensions one in degree two and two in degree four by
self-duality. For $\mathrm{SO}_6$ the pairing and the three
pairings in degree four give dimensions one and three. Here
is a direct check of completeness. In an orthonormal basis,
even sign changes force all indices to occur evenly at degrees
two and four, since fewer than six indices occur. Permutations
with a compensating sign identify entries with the same
equality pattern. In degree four this leaves the all-equal
entry and three types with two pairs. Evaluating the all-equal
entry on $(e_1+e_2)/\sqrt2$ shows it is the sum of the three
pair entries. The pairings are independent by testing those
three types, and are fixed by all of $\mathrm O_6$. This
proves Theorem 2.

There is a precise qualification at higher moments. On
connected invariants for each quartic label the remaining
orthogonal action factors through the two-element determinant
group. Split it into the trivial and sign spaces. A product
of sign choices for a subset $A$ of the labels survives
geometrically exactly when
$$
                     \prod_{(\mathbf c,s)\in A}D_{\mathbf c}(T+s)
               \quad\text{is a square in }\overline{\mathbb F}_q[T].
$$
Indeed this is the triviality criterion for the product of the
Kummer characters. A monic square here has a monic square root
over the base field by uniqueness, so surviving choices have
arithmetic sign one too. The alternating volume tensor first
allows the sign at degree six. Distinct simple-group factors
alone would not justify treating their determinants as
independent.

## 8. Checks

The [calculation](checks/quartic_monodromy.py) takes $s=1$,
$\lambda=2$ and $H=11$. The last column divides the observed
second moment by $10/121$. The second rectangle has a double
critical level since $1+2=3$ among the roots of $1,4,9$.
See the [full data](checks/quartic_monodromy.csv).

| $p$ | Corners | $\mathbb E AB$ | $\mathbb E A^4$ | $\mathbb E B^4$ | $\mathbb E A^2B^2$ | Ratio |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 5003 | $1,4,2,3$ | −0.0041 | 12.347 | 10.151 | 3.943 | 0.995 |
| 5003 | $1,12,4,9$ | −0.1043 | 11.631 | 10.151 | 3.867 | 0.988 |
| 20011 | $1,4,2,3$ | 0.0039 | 11.810 | 9.988 | 3.871 | 0.974 |
| 20011 | $1,12,4,9$ | −0.0020 | 11.971 | 9.988 | 3.938 | 0.983 |

An additional test uses extensions of degrees two and three.
Let $t_m=P_{\mathbf c,\mathbb F_{p^m}}(r)-(p^{2m}-4p^m+11)$.
Newton's identities give the trace on the exterior cube before
Tate twist as
$$
                       (t_1^3-3t_1t_2+2t_3)/6 .
$$
At a regular level with determinant $-1$ this must vanish.
Indeed $\bigwedge^3 V$ is self-dual by the orthogonal form
and is also its dual times the determinant by the wedge pairing.
The [tests](checks/test_quartic_monodromy.py) compute the counts
by additive Fourier transforms in polynomial bases over
$\mathbb F_p$, independently of the signed roots used for
the predicted sign. They use the first rectangle at primes
from 5 through 23 and the second from 13 through 23. All 64
negative-sign cases gave zero. All 69 positive-sign cases in
this sample gave nonzero values, which the proof does not
require. Further tests check critical multiplicities up to
$p=31$, the twisted identity by diagonal counts, the covariance
matrix, the Fourier calculation with relative positions for
disjoint blocks, and the archived results.

[MixedQuarticMonodromy.lean](BitstringSieve/MixedQuarticMonodromy.lean)
checks finite steps including the collision obstruction, weight
arithmetic, the support bound given Parseval and a pointwise
bound, the dimension budgets and the covariance matrix estimates.
The geometry, trace estimates and limit law are arguments in
this note outside Lean. From this directory run

```text
python -B checks/quartic_monodromy.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```
