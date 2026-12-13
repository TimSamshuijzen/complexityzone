# The second moment across gap characters

This note proposes a proof of the [second moment estimate](SCALAR_RATIOS.md#the-next-question).
The result keeps the square **inside** the average over the two
denominators. The main new ingredient is a complete correlation
bound under lower triangular changes of the two scalar arguments.
A prime divisor of the first scalar then supplies many such changes
of variables for the same short sum.

The argument uses geometric Fourier transformation and the
stratification theorem of Fouvry, Kowalski, Michel and Sawin.
It is a mathematical argument for review. The Lean checks in
Section 9 cover finite steps only.

## 1. Statement

Use $J=K^2$, $I=[K,2K)\cap\mathbb Z$, $p\asymp K^4$ prime,
and the [same arithmetic sample](SCALAR_RATIOS.md#1-normalization-and-statements)
$$
 \mathcal P=\{J<d,e\le2J:(d,e)=(de,1080p)=1\},\qquad
 \mathcal J_{de}=\{1\le j\le J:(j,de)=1\}.
$$
Write $P=|\mathcal P|\asymp J^2$ and
$N=\sum_{\mathcal P}|\mathcal J_{de}|\asymp PJ$. We take $K$ large enough that $p>2J$.
Let $f(z)=p^{-1/2}\sum_{a\ne0}e_p(a+z/a)$.
For a rectangle $R=(x,X,y,Y)$ with $x\ne X$, $y\ne Y$ write
$$
 H_{\lambda,R}(s)=\prod_{i\in\{x,X\},\,j\in\{y,Y\}}
                  f(s(i+\lambda j)),\qquad
 D_\lambda(s,t)=K^{-4}\sum_{R\in I^4}^{*}H_{\lambda,R}(s)H_{\lambda,R}(t).
$$
The star means **ordered** distinct rows and distinct columns.
Extend $D$ by zero when $st(s-t)=0$. This convention applies
throughout this note. With
$$
 \lambda=-d/e,\quad u=-e/(1080(de)^2),\qquad
 U_{de}(h)=\frac1J\sum_{j,k\in\mathcal J_{de}}D_\lambda(uhj,uhk),
 \qquad U_h=\frac JN\sum_{\mathcal P}U_{de}(h)
$$
we recover exactly the earlier signed off-diagonal. Write
$\mathbb E_h$ for the uniform mean on $\mathbb F_p^\times$.

**Theorem.** As $K\to\infty$,
$$
 \boxed{\displaystyle
 \mathbb E_{de\in\mathcal P}\mathbb E_h |U_{de}(h)|^2=o(1).}       \tag{1}
$$
In particular for $\widehat U(\chi)=\mathbb E_h\chi(h)U_h$,
$$
 \boxed{\displaystyle \sum_\chi|\widehat U(\chi)|^2
       =\mathbb E_h|U_h|^2=o(1).}                               \tag{2}
$$
Indeed use Cauchy, $PJ/N\ll1$ and Parseval. The diagonal
estimate [in the product study, equation (13)](PRODUCT_MATRICES.md)
then gives $\mathbb E_h|M_h-1|^2=o(1)$ for the full scalar
square in [equation (1) of the ratio study](SCALAR_RATIOS.md).
For every fixed $\eta>0$ only $o(p)$ gaps can have
$|M_h-1|>\eta$.

These are field multipliers. This does not exclude $h=2$ from
the exceptional set, bound the correlations between different
denominator lines at that gap or prove the prime-tuple conjecture.
The proof gives a qualitative limit. We take $K$ to infinity
with auxiliary prime ranges fixed before enlarging those ranges.

## 2. Two complete estimates

For a lower triangular invertible matrix $A$ over $\mathbb F_p$
write $D_{\lambda,A}(s,t)=D_\lambda(A(s,t)^{\mathsf T})$, with
the two entries read as arguments. Put
$$
 \langle F,G\rangle_*=
    p^{-2}\sum_{\lambda\ne0}\sum_{s,t\in\mathbb F_p}
                       F_\lambda(s,t)\overline{G_\lambda(s,t)}.
$$
This has one fewer factor of $1/p$ than a probability mean. Our
norms on short sums, denoted by $\|\cdot\|_2$, always use the
probability mean over $(d,e),h$ in (1).

**Complete estimates.**

1. On every arithmetic direction,
   $p^{-1}\sum_{s,t}|D_\lambda(s,t)|^2\ll1$.
2. Uniformly in invertible lower triangular $A,B$,
$$
 |\langle D_A,D_B\rangle_*|
 \ll K^{-1}+
    \mathbf1_{BA^{-1}=v\,\mathrm{Id}}\,
       \frac{\#\{R\in I^4:\ vR\in I^4\}}{K^4}.                \tag{3}
$$
In the indicator term the entries of $R$ are multiplied in the
field. For $v=g'/g$ with $1\le g,g'\le J$, this fraction is
at most $O(q^{-4})$ where $q=\max(g,g')/(g,g')$. Indeed
$g'i=gi'$ modulo $p$ is an integer equality since $2KJ<p$.
Each entry has at most $2K/q$ choices.

For the first estimate expand in two rectangles and complete
$s,t$ independently, initially including $s=t$. Each inner
sum is the square of a complete correlation in one scalar.
Grid values on the arithmetic line are distinct and nonzero
by [the grid argument](SCALAR_RATIOS.md#31-count-the-proportional-rectangles).
Unless the two rectangles agree up to ordering there is a singleton
argument, so the scalar sum is $O(\sqrt p)$ by independence of
Kloosterman translates. Matches have proportion $O(K^{-4})$ and
cost $O(p^2)$ before normalization. Removing the diagonal from
the nonnegative square of the kernel only decreases the answer.

Sections 5 to 8 prove (3). Here are its two uses.

* For any subset of pairwise nonproportional triangular matrices,
  $\|\sum_{A}D_A\|_*^2\ll n+K^{-1}n^2$, with $n$ its size.
* The same bound holds for any $n$ distinct scalar matrices
  $g\,\mathrm{Id}$ with $1\le g\le J$. For fixed $g$ each
  height $q$ occurs at most $2q$ times, and
  $\sum_{q\ge1}2q/q^4<\infty$.

The small term in (3) is crucial. A bound for the individual
norms alone would not give these estimates.

### 2.1 Returning to primitive pairs

A primitive pair $(m,n)$ has $\gcd(m,|n|)=1$ and $m>0$.
Allow either sign for $n$. In any box $m,|n|\le C J$ each
field direction $[m:n]$ has $O_C(1)$ primitive lifts. Distinct
integer directions have cross determinant of magnitude at least
$p$ if they agree modulo $p$. Their angles are therefore
separated by a positive constant, as in the
[gap overlap count](GAP_AVERAGES.md#3-the-overlaps-of-two-gap-samples).
This also gives bounded multiplicity of the directions $-d/e$.

Take any $L$ primitive pairs in that box, weights of absolute
value at most one, and any nonzero scalar factor $v_{de}$.
For any family of kernels $F$,
$$
 \left\|\frac1J\sum_{m,n} w_{de,m,n}
      F_\lambda(v_{de}hm,v_{de}hn)\right\|_2
          \ll_C \frac{\sqrt L}{J}\|F\|_*.                     \tag{4}
$$
Use Cauchy in the pairs. As $h$ runs over the units, every
nonzero field vector is covered boundedly often. Now sum over
directions, using $P(p-1)\asymp p^2$. If the sum is restricted
to a proportion $\theta$ of denominator lines one may instead
use $\sqrt\theta$ times the maximum arithmetic line norm
$(p^{-1}\sum_{s,t}|F_\lambda|^2)^{1/2}$ in place of $\|F\|_*$.
Likewise for $F=D$ and general weights the bound is
$O_C(J^{-1}(\mathbb E_{de}\sum |w_{de,m,n}|^2)^{1/2})$
by the first complete estimate. These variants follow by
applying Cauchy separately on each line.

## 3. Large common divisors

Let $U^{\ge H}$ restrict $U_{de}$ to $(j,k)\ge H$. We show
$$
 \|U^{\ge H}\|_2\ll_\epsilon H^{-1/4+\epsilon}
                      + K^{-1/2}\log^3(2K),\qquad 1\le H\le J. \tag{5}
$$
This step will also control an extra set of pairs introduced
by the triangular substitution.

Write $j=gm$, $k=gn$ with $(m,n)$ primitive,
and first restrict $G\le g<2G$, $g\le J$. The primitive pairs
have $m,n\le J/G$, and the allowed $g$ form a prefix of this
interval ending at $J/\max(m,n)$, subject to $(g,de)=1$.
Remove that last condition by $\sum_{l\mid(g,de)}\mu(l)$.
The tests $(mn,de)=1$ are just a common mask on primitive pairs.

For a fixed $l\le2G$ keep the multiples of $l$ in the interval.
For any sublist of size $n_0$ the squared complete norm of
the corresponding dilation sum is
$O(n_0+K^{-1}n_0^2)$ by (3). The complete norm of the
**maximum absolute prefix sum** is therefore
$$
 \ll \log(2G)\left(\sqrt{G/l}+K^{-1/2}G/l\right).
$$
Indeed pad the list to a power of two. At each dyadic scale
the maximum is bounded by the square root of the sum of the
squared block sums. Sum the resulting norms over scales. This
argument permits a different cutoff for every primitive pair.
Apply (4) with $O((J/G)^2)$ pairs. The cost for this $l$ is
$$
 \ll \log(2G)\left((Gl)^{-1/2}+K^{-1/2}/l\right).             \tag{6}
$$

There is a second bound $O_\epsilon(l^{-3/2+\epsilon})$.
On each arithmetic line sum the norms of the $O(G/l)$ dilates
using the first complete estimate and the triangle inequality,
also valid for the maximal prefix by summing absolute values.
Only a proportion $O_\epsilon(l^{-1+2\epsilon})$ of lines
have $l\mid de$. Indeed distribute $l=l_1l_2$ with $l_1\mid d$,
$l_2\mid e$ and count multiples up to $2J$, then use the
divisor bound. Apply the restricted version of (4).

Sum (6) for $l\le\sqrt G$ and the second bound for larger $l$.
The resulting cost is
$O_\epsilon(G^{-1/4+\epsilon}+K^{-1/2}\log^2(2G))$.
Summing dyadically from $H$ proves (5).

## 4. A fixed common divisor

Fix $g$ and put $L=\lfloor J/g\rfloor$. Absorb $gu$ into
the unit multiplying $h$. It suffices to treat the sum on
primitive $1\le j,k\le L$ with normalization $1/J$.
Keep the line mask $(g,de)=1$. In $(jk,de)=1$ it suffices
to test the primes up to a fixed $Z$, then send $Z$ to infinity.
The mean number of discarded or added pairs is at most
$$
 \ll J^2\sum_{q>Z,\ q\ {\rm prime}}q^{-2}\ll J^2/Z
$$
by counting multiples in the interval and in the denominators.
The weighted form of (4) gives an error $O(Z^{-1/2})$.
For fixed $Z$ we can split the lines into finitely many classes
and prescribe residues of $j,k$ modulo a fixed $W$, the product
of those primes. Denote any resulting periodic mask by $w(j,k)$,
of absolute value at most one. A fixed mask on the lines is
harmless. In this section abbreviate
$D(j,k)=D_\lambda(gu hj,gu hk)$.

### 4.1 Introducing an extra scalar

For large dyadic $A$ put
$$
 \mathcal A=\{a\ {\rm prime}: A\le a<2A\},\qquad
 \mathcal C=\{c\ {\rm prime}: 2A\le c<4A\},\qquad C=|\mathcal C|.
$$
Thus $C\asymp A/\log A$. Define
$$
 T_A=\frac1J\sum_{a\in\mathcal A}
     \sum_{\substack{1\le j,k\le L,\ (j,k)=1\\a\mid j}}
                      w(j,k) D(j,k).
$$
We will bound the limsup of its norm as $K\to\infty$ at fixed $A$.

For $a\mid j$ write $j=am$ and average over $c\in\mathcal C$.
First omit $c\mid m$. For each fixed $a$ the square of the
omitted weight
$C^{-1}\sum_c\mathbf1_{ac\mid j}$ has mean over $j\le J$
at most $1/(a C\cdot 2A)+1/(a(2A)^2)$ by counting common
multiples. Consequently by (4) the cost summed over $a$ is
$O(1/\sqrt{A\log A})$.

Next replace $(am,k)=1$ by $(m,k)=1$. The extra pairs have
$k=a l$ with $(m,l)=1$ and $a\nmid m$. Their contribution
is small, but they must be accounted for. To estimate it,
temporarily restore all $m$ by dropping $a\nmid m$ and
$c\nmid m$. The error is $O(A^{-1/2})$ by (4) applied
for each $a,c$ to the primitive pairs $(m,l)$ with
$m,l\le L/a$ and $a\mid m$ or $c\mid m$. There are
$O(J^2/A^3)$ such pairs and the factor $a$ is absorbed in $h$.
The restored sum is
$$
 \frac1J\sum_{(m,l)=1}\ \sum_{\substack{a\in\mathcal A\\
                   a\max(m,l)\le L}} w(am,al)D(am,al).
$$
Split $a$ by its residue modulo $W$. In each class apply the
maximal dilation estimate of Section 3 and (4) to the
$O((J/A)^2)$ primitive pairs. The cost is
$O_W(\log(2A)(A^{-1/2}+K^{-1/2}))$.

We have thus reduced the problem to the sum with $(m,k)=1$
and $c\nmid m$. There is exactly one representation
$$
                   k=bm+cn,\quad 0\le b<c,\quad n\in\mathbb Z
$$
because $m$ is a unit modulo $c$. Here $(m,k)=1$ is equivalent
to $(m,n)=1$. The transformed sum is
$$
 \frac1{CJ}\sum_{a\in\mathcal A,c\in\mathcal C}\sum_{0\le b<c}
 \sum_{\substack{(m,n)=1,\ m>0,\ c\nmid m\\
                  0<am\le L,\ 0<bm+cn\le L}}
 w(am,bm+cn)\,D(am,bm+cn).                                    \tag{7}
$$
Allowing negative $n$ matters. Our zero convention already
takes care of equal scalar arguments.

### 4.2 Boundary and triangular matrices

Let $0<\delta<1/10$ be fixed. Partition
$(a/A,b/A,c/A,Am/L,An/L)$ into boxes of mesh at most $\delta$
inside a fixed bounded region containing the points in (7).
For instance $0<Am/L\le1$ and $|An/L|\le2$ suffice.
Use inner boxes for the two cuts
$0<am/L\le1$, $0<(bm+cn)/L\le1$, keeping the exact condition
$0\le b<c$ as part of the matrix index. This only drops terms
within $O(\delta)$ of a boundary in the original normalized
$j,k$ coordinates.

For fixed $a,c$, uniqueness of the representation gives at most
$O(\delta J^2/A+J)$ lost primitive pairs in $(j,k)$ and
$O(\delta J^2/A^2+J)$ lost extra pairs in $(m,l)$.
For the primitive pairs, first average the masks over $c$
and **sum over $a$ before Cauchy**. The squared weight is at
most $\omega_A(j)^2$ in the boundary strips, where
$\omega_A(j)=\sum_{a\in\mathcal A}\mathbf1_{a\mid j}$.
For fixed $A$ its limiting mean square on any interval of
positive relative length is at most $S_A+S_A^2$,
$S_A=\sum_{a\in\mathcal A}1/a$. In particular the cost in
limsup is $O(\sqrt{\delta(S_A+S_A^2)})$.
For the extra pairs sum the separate bounds from (4) over $a$,
giving $O(\sqrt\delta/\log A)$ in limsup.

For the sums on inner boxes, split the five integers by
residues modulo $W$. This makes the weight constant.
The primitive domain and the matrix list are now separate,
apart from $c\nmid m$. First ignore this last test.
The matrices
$$
                       \begin{pmatrix}a&0\\ b&c\end{pmatrix}
$$
are pairwise nonproportional for $K$ sufficiently large at
fixed $A$. Equality of $a/c$ as field elements gives equality
of reduced rational fractions, then $b$ is fixed as well.
There are $O(A^3)$ matrices. By (3) and (4), for each box
and residue choice the cost in (7) is
$$
              \ll \frac1{CA}\big(A^{3/2}+K^{-1/2}A^3\big).
$$
To subtract $c\mid m$ fix $c$ first. There are $O(A^2)$
matrices and $O(J^2/A^3)$ primitive pairs for each $c$.
After averaging in $c$ the cost is
$O(A^{-3/2}(A+K^{-1/2}A^2))$.
The number of boxes and residue choices is bounded by
$O_W(\delta^{-5})$.

In the boundary estimate one can and will combine **all**
dyadic ranges before Cauchy. This avoids summing square roots
of prime harmonic sums.

### 4.3 Removing the prime weights

Take successive dyadic ranges from a fixed sufficiently large
one up to a finite endpoint. Let $S=\sum_A S_A$ and
$\omega(j)=\sum_A\omega_A(j)$. At these fixed endpoints,
counting multiples gives
$$
 \limsup_{K\to\infty}J^{-1}\sum_{j\le J}(\omega(j)-S)^2\le S.
$$
Thus replacing 1 in the primitive sum by $\omega(j)/S$
costs $O(S^{-1/2})$ in limsup by (4). The weighted sum is
$\sum_A T_A/S$. The combined primitive boundary cost divided
by $S$ is $O(\sqrt{\delta(S+S^2)}/S)$ by the preceding strip
argument with $\omega$ in place of $\omega_A$. The combined
extra boundary cost is $O(\sqrt\delta)$ since
$S_A\asymp1/\log A$. All other costs after taking the
limsup in $K$ are summable over dyadic $A$ for each fixed
$\delta,W$, by Sections 4.1 and 4.2. After division by $S$
these tend to zero when the endpoint tends to infinity,
since the sum of prime reciprocals diverges.

Let $\delta$ decrease to zero, then remove the finite prime
cutoff $Z$. This proves $o(1)$ in norm for every fixed $g$.
Sum over $g<H$ for fixed $H$ and then use (5) with $H$ tending
to infinity. This proves (1) subject to (3).

## 5. Fourier facts used in the complete estimates

Work uniformly over finite extensions $F/\mathbb F_p$, $Q=|F|$,
using the trace-lifted nontrivial additive character $\psi$ and
the definition of $f$ with $\sqrt Q$. In this and the following
sections all scalar sums are over $F$ unless restricted.
Use $\mathcal Fg(v)=Q^{-1/2}\sum_z g(z)\psi(vz)$.

We record the geometric inputs explicitly. Use weight-zero
rank-two Kloosterman sheaves, with trace $-f$. Distinct
nonconstant affine pullbacks have independent geometric
$\mathrm{SL}_2$ factors by [Fouvry, Kowalski and Michel,
Theorem 1.5 and Section 3.2](https://arxiv.org/pdf/1405.2293#page=5).
For a bounded product with a singleton affine map, the sum is
$O(\sqrt Q)$ even with an additive twist. Indeed that factor
prevents a rank-one constituent. We use the trace formula and
[Deligne's estimate](https://people.math.ethz.ch/~kowalski/trace-functions-pisa.pdf#page=13)
on the common lisse open. At a finite zero the Kloosterman
inertia is [one unipotent block of size two](https://arxiv.org/pdf/1609.09628#page=9).
At infinity all slopes are $1/2$, so tensor products and their
constituents have slopes at most $1/2$.

We use [geometric Fourier transformation](https://people.math.ethz.ch/~kowalski/trace-functions-pisa.pdf#page=12)
and [Laumon's stationary phase theorem as explained by Katz,
Theorem 3, Lemma 5 and Proposition 6](https://web.math.princeton.edu/~nmk/old/travlaumon.pdf#page=11).
In particular normalized Fourier transformation carries each
geometrically irreducible non-Artin–Schreier middle extension
here to a geometrically irreducible middle extension, generically
pure of weight zero, up to the conventional trace sign. Its
conductor is bounded in terms of the original conductor. There
are no slope-one constituents at infinity in the inputs. The
transforms are lisse on the punctured line. At dual infinity
there is no contribution from original infinity since all
breaks are below one. Each finite singularity $z$ contributes
its local transform multiplied by the translation phase
$\mathcal L_{\psi(zv)}$.

### 5.1 The block rule

At a finite singularity with unipotent inertia each block of
size $m$ contributes a block of size $m-1$ after removing the
translation phase, with size zero omitted. Here the input is a
**middle extension**. We give details because a shift by one
changes the argument below.

First consider extension by zero. The local transform from zero
to infinity preserves the sizes of tame unipotent blocks. One
way to see this is to apply stationary phase to the single
unipotent block $V_m$ on $\mathbb G_m$ with tame monodromy at
both ends. Let $j$ be the inclusion into the line. The perverse
Fourier transform of $j_!V_m[1]$ is filtered geometrically by
constant perverse sheaves and skyscrapers at zero. This follows
by filtering $V_m$ by constants, then using the exact sequence
for $j_!\mathbf1[1]$ and Fourier interchange of the constant
and the point mass. On the punctured line the transform is
therefore unipotent of rank $m$.

It has no punctual subobject, since by Fourier inversion such
a map would give a map from the constant sheaf to $j_!V_m$,
which has no global sections. The space of maps to the point
mass has dimension one, by the one-dimensional space of maps
from $V_m$ to the constant on the punctured line. Thus it is
an extension of one point mass by the middle extension of
its restriction. Indeed the maximal punctual quotient is
semisimple, and its kernel has neither punctual subobject
nor punctual quotient. Its stalk Euler characteristic at zero
is zero by $\chi_c(\mathbb G_m,V_m)=0$. Hence the transformed
local system has exactly one inertia invariant there. Its
geometric monodromy is a successive extension of constants
on $\mathbb G_m$, hence tame at both ends, with the two
generators inverse. It is a single block at infinity.
Stationary phase gives the assertion for extension by zero.

For a middle extension one quotients this local transform by
one invariant line per block. Indeed the exact sequence
comparing extension by zero with middle extension has punctual
terms given by the stalk invariants. After Fourier transformation
these inject as the corresponding phase lines. For a fixed
phase they exhaust the invariant space after untwisting.
Taking this quotient shortens every block by one. Distinct
finite points give distinct phases on wild inertia.

### 5.2 A triangular correlation on one line

Suppose the two lists of four corners at $\lambda$ have distinct
rows and columns in the field. Write $H=H_{\lambda,R}$,
$H'=H_{\lambda,R'}$. For $abc\ne0$ we claim
$$
 \left|\sum_{s,t} H(s)H(t)H'(as)H'(bs+ct)\right|\ll Q.        \tag{8}
$$
This includes collisions between the two corner lists. If a
corner is zero use $|f(0)|=Q^{-1/2}$ in both occurrences of
that rectangle. Otherwise each rectangle has a singleton,
since a nondegenerate additive rectangle in odd characteristic
can have at most one repeated diagonal pair. Thus neither $H$
nor $H'$ has a constant constituent.

Put $G(s)=H(s)H'(as)$. Replacing products by the middle
extensions from $\mathbb G_m$ only changes the sum on a bounded
number of lines, at cost $O(Q)$. Separate any constant in $G$.
Its contribution is $O(Q)$ by independence of $t,bs+ct$ and
the two singleton estimates. The remaining sum is
$$
        \sqrt Q\sum_v \mathcal FG(-bv)\mathcal FH(-cv)
                                      \mathcal FH'(v)          \tag{9}
$$
by Fourier inversion, with the constant removed from $G$.

Every unipotent block at zero of the original tensor products
has odd size. There are four or eight standard factors with
the same tame generator, so the diagonal $\mathrm{SL}_2$
has only even highest weights. This also applies to every
direct summand. Geometric semisimplicity follows from purity
or directly from the independent $\mathrm{SL}_2$ factors.
The only rank-one constituents before transformation are
geometrically constant, already removed. By Section 5.1 the
three transforms in (9) have only **even** block sizes at
infinity. The tensor product of the last two has only **odd**
sizes by the tensor rule for unipotent blocks. The first dual
and that tensor product cannot share an irreducible summand.
Indeed the representations on the common open are geometrically
semisimple by purity, so a common summand would give a nonempty
common collection of Jordan blocks. The sum in (9) is therefore
$O(\sqrt Q)$ before its prefactor by Deligne's bound. This
proves (8).

### 5.3 A multiplicative estimate for the side differences

For $r\ne0,1$ let $g_r(z)=f(z)f(rz)$. Define
$$
 A_r(i,j)=Q^{-1}\sum_z
       g_r(z)g_r(z+i)g_r(z+j)g_r(z+i+j),\qquad i,j\ne0.
$$
Uniformly for every multiplicative character $\chi$,
$$
 |A_r(i,j)|\ll Q^{-1/2},\qquad
          \left|\sum_{j\ne0}\chi(j) A_r(i,j)\right|\ll1.      \tag{10}
$$
For the first bound there is a singleton affine map, also
when $i=\pm j$. For the second put $B(z)=g_r(z)g_r(z+i)$.
For the trivial character sum over all $j$ to get
$Q^{-1}(\sum B)^2=O(1)$ and subtract $j=0$.

For a nontrivial character, additive Fourier inversion of
the autocorrelation and the Gauss sum of magnitude $\sqrt Q$
reduce the estimate to
$$
 \left|\sum_{v\ne0}\overline{\chi(v)}
                         |\mathcal FB(v)|^2\right|\ll\sqrt Q
$$
up to a unit factor or inversion of the character.
The four affine maps in $B$ are distinct. Its middle extension
is geometrically irreducible, with tame unipotent inertia at
$0,-i$. Its transform is geometrically irreducible. At infinity
its two possible phases come from $0,-i$, and after removing
each phase its corresponding inertia is unipotent by Section 5.1.
It cannot be isomorphic to its twist by a nontrivial Kummer
character. Such a twist leaves the wild phases distinct and
changes the tame eigenvalue on each. Deligne's correlation
bound proves the displayed estimate. Replacing the product at
$0,-i$ by the middle-extension trace changes its normalized
Fourier transform by $O(Q^{-1/2})$ uniformly, which is within
the error since the transform is bounded. This proves (10).

A useful consequence for any $r,r'\ne0,1$ is
$$
 \mathbb E_{b,c\in F^\times}
 \left|\mathbb E_{i,j\in F^\times} A_r(i,j)A_{r'}(bi,cj)\right|^2
       \ll Q^{-3}.                                             \tag{11}
$$
Use Cauchy in $i$ and multiplicative Parseval in $c$ for each
fixed $i,b$. In probability normalization the largest Fourier
coefficient in $j$ is $O(Q^{-1})$ for the first function,
and the sum of the squares for the second is $O(Q^{-1})$.
Their product with the first bound squared is $O(Q^{-3})$.

## 6. The complete extension-field moment

Change variables in the left hand side of (3) by $A$, and write
$$
      B A^{-1}=\begin{pmatrix}a&0\\ b&c\end{pmatrix}=T,
            \qquad ac\ne0.
$$
Write $\Omega_T$ for the pairs $(s,t)$ for which both $(s,t)$
and $(s',t')=T(s,t)^{\mathsf T}$ consist of distinct nonzero
entries. Its complement is a bounded union of lines.
For two field rectangles with nonzero side differences put
$$
 \begin{aligned}
 Z_\lambda(R,R')&=\frac1Q\sum_{(s,t)\in\Omega_T}
   H_{\lambda,R}(s)H_{\lambda,R}(t)
   H_{\lambda,R'}(s')H_{\lambda,R'}(t'),\\
 C_T(R,R')&=Q\sum_{\lambda\ne0} Z_\lambda(R,R').
 \end{aligned}
$$
Use zero for $C_T$ outside this rectangle domain. We claim,
over **every finite extension**,
$$
            \sum_{R,R'\in F^4}|C_T(R,R')|^2\ll Q^{11}.          \tag{12}
$$
Equivalently the mean square of $Q^{-1}\sum_\lambda Z_\lambda$
over field rectangles is $O(Q^{-1})$. We may take both
rectangles independently uniform with nonzero side differences,
as the density is bounded below.

### 6.1 Equal directions

We need $\mathbb E_{R,R'} |Z_\lambda|^2\ll1$ for each $\lambda$.
Deleting or restoring the excluded scalar lines costs $O(1)$
in $Z_\lambda$. For $b\ne0$ use (8). For $b=0$, the unrestricted
double sum factors into two complete correlations, one scaled
by $a$ and one by $c$. If a corner is zero the two copies of
$f(0)$ already suffice. Otherwise an exceptional correlation
can exceed $O(\sqrt Q)$ only if there is no singleton among
the two lists taken together with the specified scaling.
The first rectangle has at least two distinct singleton values,
even when a diagonal pair coincides. Each must occur in the
second list. Prescribing their positions imposes two independent
affine equations on $R'$, since two different corner forms
are linearly independent. This event has probability $O(Q^{-2})$.
Even $|Z_\lambda|\ll Q$ there suffices. Thus the terms with
equal directions contribute $O(Q^{-1})$ in the required mean.

### 6.2 Different directions

Take $\lambda\ne\mu$, and two scalar pairs $(s,t),(u,v)$
in $\Omega_T$. Put $r=t/s$, $r'=v/u$. The average over $R$
of the four factors involving $R$ in the expanded square is
$$
 B_0=\mathbb E_R H_{\lambda,R}(s)H_{\lambda,R}(t)
                     H_{\mu,R}(u)H_{\mu,R}(v).
$$
All traces here are real. In the first rectangle write the
side differences as $X-x,Y-y$. The two origins
$s(x+\lambda y),u(x+\mu y)$ are independent uniform field
elements given the differences, because the two directions
are distinct. Thus, putting $i=s(X-x)$, $j=s\lambda(Y-y)$,
$$
 B_0=\mathbb E_{i,j\ne0}
       A_r(i,j)A_{r'}\big((u/s)i,(u\mu/(s\lambda))j\big).
$$
For fixed $r,r'$ the two multipliers are uniform independent
units if $s,u,\lambda,\mu$ run independently over units.
Excluding $\lambda=\mu$ costs a bounded factor in the upper
bound for the square of this last expression. Restrictions
from $\Omega_T$ depend only on $r,r'$. By (11) the mean
of $|B_0|^2$ over these scalar pairs and unequal directions
is $O(Q^{-3})$.

The average over $R'$ is the same expression with the two
scalar pairs transformed by $T$. Since $T$ is invertible,
the same bound applies, enlarging the transformed domain to
all pairs with distinct nonzero coordinates in each copy.
Cauchy bounds the mean absolute product of the two rectangle
averages by $O(Q^{-3})$. In expanding the two $Z$'s the four
scalar sums and two factors $1/Q$ cost $O(Q^2)$. This gives
$O(Q^{-1})$ in the normalized second moment. Together with
Section 6.1 this proves (12).

## 7. From the moment to the short box

The function $C_T$ in (12) is an unnormalized trace on eight
rectangle coordinates. Use the same
[bounded-complexity construction](PRODUCT_MATRICES.md#43-the-fourth-moment-and-stratification)
as for product matrices. For each of the sixteen Kloosterman
factors introduce a unit variable $z$ with phase $z+\alpha/z$
for its argument $\alpha$. Take compact direct image of the
additive character of the sum of phases, twisted by 8, summing
also over $s,t,\lambda$ with the indicated open conditions.
This gives the required trace even at zero arguments. The
complex is mixed of integral weights with complexity bounded
independently of $T,p$ by the fixed number and degrees of the
operations, using [quantitative sheaf theory](https://arxiv.org/pdf/2101.00635#page=30).

By [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4,
version 4](https://arxiv.org/pdf/2511.09459v4#page=14), with
their $m=1$ and $A=11$, the stratum $X(4)$ has dimension at
most 7 and bounded total degree. Outside it $|C_T|\ll p^{3/2}$.
Its proportion on the grid $I^8$ is $O(1/K)$ by the
[polynomial grid bound](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).
We need a uniform estimate on this stratum as well.

For $b\ne0$, (8) gives $|Z_\lambda|\ll1$ everywhere.
For $b=0$ fix two short rectangles. Apart from $O(1)$ directions
the four values in each are distinct and nonzero. Moreover
each equality between a first corner and a scaled second
corner either holds identically as a linear polynomial in
$\lambda$ or occurs at just one direction. Collect all these
isolated directions for both scales $a,c$. Their total cost
in $p^{-1}\sum_\lambda Z_\lambda$ is $O(1)$ even trivially.

On the other directions a correlation can have a main term
only if the **grid positions** in the two rectangles match
under its scaling, up to permutations of the rows and columns.
One such match costs at most $O(\sqrt p)$ in $Z_\lambda$ if
the other correlation has a singleton. For each fixed first
rectangle and scale there are at most four matching ordered
second rectangles. Both correlations can match only when
$a=c$, since each short row pair has nonzero sum in the field
and admits no nonidentity scaling symmetry. Both matching
costs at most $O(p)$ in $Z_\lambda$.

## 8. Completing the comparison

The desired inner product is $K^{-8}\sum^*_{R,R'} C_T(R,R')/p^2$
on the short grid. Use the generic bound off $X(4)$, the
uniform $O(1)$ part of Section 7 on the stratum, and charge
the additional matching costs on the whole grid. This gives
$$
 \begin{aligned}
 |\langle D_A,D_B\rangle_*|
 &\ll p^{-1/2}+K^{-1}+\sqrt p\, K^{-4}\\
 &\quad+\mathbf1_{T=a\,\mathrm{Id}}\,
      \frac{p}{K^8}\#\{R\in I^4:aR\in I^4\}.
 \end{aligned}
$$
Since $p\asymp K^4$ this is (3), completing the proof of (1)
and (2).

## 9. Checks and the fixed gap

The [calculation](checks/gap_character_moment.py) orders the
gaps by powers of a generator. For each line it sums the
rectangles over scalars divisible by each $g$, removes the
diagonal, then subtracts the contributions already assigned
to strict multiples of $g$. This gives exact gcd classes before
the multiplicative Fourier transform, up to floating point
roundoff. Here are the [archived results](checks/gap_character_moment.csv)
for the first prime above $K^4$.

| $K$ | $p$ | $\sum_\chi\lvert\widehat U(\chi)\rvert^2$ | $\mathbb E_{de,h}\lvert U_{de}(h)\rvert^2$ | $\mathbb E_h\lvert U_h^{(g=1)}\rvert^2$ |
| --- | --- | --- | --- | --- |
| 3 | 83 | 0.00459973 | 0.02766176 | 0.00489216 |
| 4 | 257 | 0.00069353 | 0.01462839 | 0.00054767 |
| 5 | 631 | 0.00019879 | 0.00711685 | 0.00012401 |
| 6 | 1297 | 0.00004684 | 0.00390683 | 0.00002958 |

The third and fifth columns use $1/N$ and the fourth uses
$1/J$ on each line. The fifth column can exceed the third
because different gcd classes have cross terms. No rate of
decay is inferred from this table.

The [tests](checks/test_gap_character_moment.py) compare the
spectrum to the earlier all-gap calculation, check the exact
gcd classes by enumeration, the extra pairs of (7), the
triangular Fourier identity and the independent-origin
calculation. [MixedGapCharacterMoment.lean](BitstringSieve/MixedGapCharacterMoment.lean)
checks finite steps including Parseval given orthogonality,
the triangular algebra, the residue uniqueness, the primitive
and extra cases, block parity and the Gram estimates given
the correlation bounds. The sheaf calculations, the uniform
correlation theorem, the analytic estimates and the limiting
argument are outside Lean. From this directory run

```text
python -B checks/gap_character_moment.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

### What is missing at gap two?

We still need the phase-sensitive sum
$U_2=\sum_\chi\overline{\chi(2)}\widehat U(\chi)$.
Cauchy in this identity costs $\sqrt{p-1}$, so (2) alone
does not suffice. The exact place where the proof uses the
gap is the passage to (4). For example take a set $\mathcal B$
of $O((J/A)^2)$ primitive pairs in a box from Section 4.2 and
a corresponding list $\mathcal L$ of $O(A^3)$ matrices. Put
$F=\sum_{T\in\mathcal L}D_T$. The proof uses
$$
 \mathbb E_{de,h}\sum_{(m,n)\in\mathcal B}
     |F_\lambda(gu hm,gu hn)|^2
       \ll \|F\|_*^2 \ll A^3+K^{-1}A^6.                       \tag{13}
$$
This is the bounded-covering step before Cauchy's factor
$\#\mathcal B/J^2$. The average over $h$ supplies the whole
line through each primitive point and divides by $p-1$.
At $h=2$ even bounded multiplicity would lose that divisor.

A concrete next question is whether the left side with $h=2$
and only the denominator average is $O(A^{4-\eta})$ in limsup
as $K\to\infty$ for some $\eta>0$, uniformly for these lists
and boxes. Indeed after Cauchy and division by $C^2$ in (7)
this would cost $O(A^{-\eta}\log^2 A)$ in squared norm for
the main inner boxes. One would also need restricted estimates
for the boundary, the common-divisor tail and the subtractions
in Section 4. Such a restriction does not follow from (13).

The [fixed-gap triangular study](FIXED_TRIANGLES.md) examines
this restriction directly at gap two. It improves the dependence
on `K` and separates the exact diagonal and several classes
of repeated inputs. The bound uniform in `K` remains open.
