# Distinct rectangles in the selected Kloosterman average

The [signed remainder in (21)](COLUMN_RATIOS.md#82-a-remaining-signed-average)
admits a power saving. For the prime-modulus sample the result is
$$
     \boxed{\displaystyle
        \mathbb E_{\rm sel}|T_{\rm dist}|
                       \ll_\epsilon K^{-5/8+\epsilon}.}        \tag{1}
$$
This takes absolute values separately for every coefficient
pair **after** summing the distinct rectangles. The previous
target was a signed mean smaller by a power than $K^{-1/2}$.

The reason to remove the repeated rows and columns first is
that the remaining **second** moment is small. Its expansion
involves just two rectangles. At a prime, a complete correlation
of order $p^2$ can occur for two nondegenerate rectangles only
if their two sets of corners agree. For the intermediate
correlations of order $p^{3/2}$ the difficult case is a
hypersurface. It has a scaling symmetry. Two short integer
relations exploit that symmetry in a box of size $p^{1/4}$.

The proof below uses the finite-field inputs from the
[rectangle study](KLOOSTERMAN_BOXES.md#3-complete-moments-and-their-exceptional-sets),
in particular [Theorem 2.4 in the preprint of Fouvry, Kowalski,
Michel and Sawin](https://arxiv.org/pdf/2511.09459v4#page=14).
Section 3 checks a new application with a second moment over
four parameters. The analytic results depend on that input.

## 1. Consequences

In the [original notation for rows, weights and centered tests](SHORT_LINES.md#1-statement),
keep $M=1080$, the gap $h=\pm2$, $m=p\ell$, $r=ce$,
$rt-ms=h$, $D=mr$. The following ranges replace those of the
[prime-square study](PRIME_SQUARES.md#1-consequences-for-the-step).
All inequalities at the upper endpoints are strict.

* For fixed $0<\delta<373/3921$ and some $\sigma>0$,
$$
      \boxed{\displaystyle
         \sum_p |S_p(D\le X^{1+\delta},g)|\ll X^{1-\sigma}.}    \tag{2}
$$
  A smaller upper cutoff is allowed. The sum over $c$ with
  the original Möbius weight stays inside the absolute value.
* For the [count with interval suprema](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors)
  let $X\ll HR\ll X^{1+\delta}$ and
  $\min(H,R)\ge X^{1/2-\xi}$ with $\xi>0$ sufficiently small.
  With separate absolute errors for each $m,c$ the count holds
  for fixed $0<\delta<613/8913$. With one fixed positive
  integer $c$ it holds for fixed $0<\delta<373/3921$.
  Both conclusions allow primes or von Mangoldt weights with
  their respective comparison terms.
* With $c=1$ the [prescribed three-prime representation asymptotic (3)](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
  holds with the same leading constant for
$$
                       \frac12<\beta<\frac{1034}{1887}.         \tag{3}
$$
  This uses the comparable scales directly. For comparable
  scales with all $c$ and separate absolute values the earlier
  range $\beta<7/13$ is unchanged.

The old upper exponents were $16/169$, $25/373$, $23/42$.
The improvement uses the squarefree estimate in Section 5,
including the treatment of nonunits and repeated prime factors
in the averaging argument of Section 6. The prime sample (1)
alone would not imply it. The signed tail beyond (2) remains open.

## 2. The second moment to be estimated

For a modulus $q$ coprime to $M$, write
$$
 f_q(s)=q^{-1/2}\sum_{a\bmod q}^*
                  \exp(2\pi i(a+s\bar a)/q).
$$
A star requires a unit. The function is real. Take the interval
$I=[K,2K)$ for positive integer $K$, or any interval of
$\asymp K$ consecutive positive integers of size $O(K)$.
All averages over coordinates use independent uniform draws.
For two row coordinates and two column coordinates put
$$
     B_{u,v}(x_1,x_2,y_1,y_2)=
                   \prod_{i,j=1}^2 f_q(ux_i+vy_j).
$$
Let $T_q$ be the average of $B_{u,v}$, and write
$$
 T_{\rm dist}=\mathbb E_{x_1,x_2,y_1,y_2\in I}
    \mathbf1_{x_1\ne x_2}\mathbf1_{y_1\ne y_2}B_{u,v},
                   \qquad T_{\rm rep}=T_q-T_{\rm dist}.
$$
The distinctness tests are on the integers, and the denominator
in both terms is $|I|^4$. For squarefree $q$ the Weil bound at
the primes gives $0\le T_{\rm rep}\ll_\epsilon q^\epsilon/K$.
Also $T_q\ge0$ by the [sum of squares formula](KLOOSTERMAN_BOXES.md#2-a-rectangle-estimate-on-a-squarefree-modulus).

**Complete second moment.** Put
$$
             V(q,K)=q^{-2}\sum_{u,v\bmod q}^*T_{\rm dist}(u,v)^2.
$$
We will prove
$$
 \begin{aligned}
 V(q,K)&\ll_\epsilon K^{-13/4+\epsilon}
                    &&(q\text{ prime},\ q\asymp K^4),\\
 V(q,K)&\ll_\epsilon (qK)^\epsilon
        \big(q^{-37/48}+K^{-37/12}\big)
                    &&(q\text{ squarefree}).                 \tag{4}
 \end{aligned}
$$
Use the single coefficient pair and $f_1=1$ at modulus one.

For (1) take the [sample of Section 8](COLUMN_RATIOS.md#8-the-pairs-actually-selected-by-the-arithmetic).
Thus $q\asymp K^4$ is prime, $d,d'\sim K^2$, $1\le j\le K^2$,
$(dd',Mq)=(d,d')=(j,qdd')=1$, and
$$
     (u,v)=s(d',-d),\qquad s=-hj\overline{M(dd')^2}\bmod q .
$$
Here and below $d\sim A$ means $A<d\le2A$.
There are $\asymp K^6$ triples and bounded multiplicity by
the coprimality and determinant counts there. Hence the mean
of $T_{\rm dist}^2$ over them is $O(K^2 V(q,K))$. Cauchy
gives (1), and the trivial bound for $T_{\rm rep}$ gives
$$
       \mathbb E_{\rm sel} T_q^{1/4}
                       \ll_\epsilon K^{-5/32+\epsilon}.         \tag{5}
$$
The same argument works for any sample of comparable size
and bounded multiplicity. We do not obtain an asymptotic for
the mean of $T_q$ from (5).

### 2.1 Two rectangles

Take $\mathbf x,\mathbf y\in I^4$, using indices $1,2$ for the
first rectangle and $3,4$ for the second. Let $\mathcal B$ be
the condition of distinct rows and distinct columns within
each rectangle. Write
$$
 C_q(\mathbf x,\mathbf y)=
   \sum_{u,v\bmod q}^*
    \prod_{b=0}^1\prod_{i,j=1}^2
             f_q(u x_{2b+i}+v y_{2b+j}).
$$
Then
$$
 V(q,K)=\mathbb E_{\mathbf x,\mathbf y}
   \mathbf1_{\mathcal B}\,\frac{C_q(\mathbf x,\mathbf y)}{q^2}
 \le\mathbb E_{\mathbf x,\mathbf y}\mathbf1_{\mathcal B}
               \prod_{p\mid q}\frac{|C_p(\mathbf x,\mathbf y)|}{p^2}.
                                                                  \tag{6}
$$
This uses the CRT factorization for squarefree $q$, absorbing
each inverse square of a cofactor in the two unit coefficients.
We take absolute values only after completing the coefficient
sums.

## 3. Complete estimates at one prime

Call a four-tuple good modulo $p$ when both of its pairs
contain two different nonzero elements. The following three
facts will be used.

1. Everywhere $|C_p|\ll p^2$.
2. Unless all eight corner vectors occur evenly modulo $p$,
   $|C_p|\ll p^{3/2}$.
3. For each fixed good $\mathbf y$, the condition
   $|C_p|>C_0p$ forces a nonzero homogeneous polynomial
   equation of bounded degree on $\mathbf x$. The same holds
   with the roles reversed. The constants including $C_0$ are
   independent of $p$ and of the good tuple.

The first assertion follows from the one-variable Weil bound.
For the second, a zero vector already supplies the factor
$f_p(0)=-p^{-1/2}$. Otherwise choose a direction in the
$(u,v)$ plane on which all eight linear forms are nonzero.
There are at most eight forbidden directions. On each translate
of the chosen line other than the line through zero, different
vectors give different nonconstant affine maps. Thus we can
use the [odd multiplicity bound](KLOOSTERMAN_BOXES.md#31-an-estimate-over-every-finite-extension)
on each line. The omitted line and the coordinate axes cost
$O(p)$ altogether. Finitely many small primes are harmless.

Modulo two in the multiplicities, each rectangle is empty
if it has an equal row or an equal column, and otherwise
contains four different vectors. Consequently evenness in
the second assertion requires one of two patterns.

* **Collapse.** Each rectangle has a repeated row or a
  repeated column modulo $p$, independently of the other.
* **Match.** Both rectangles are nondegenerate and their
  corner sets coincide. Projection onto each axis shows
  that the second pair of rows is a permutation of the first,
  and likewise for the columns.

### 3.1 Fixing one good tuple

For the third assertion fix a good $\mathbf y$ and let $F$
be any finite extension of $\mathbb F_p$, $Q=|F|$. Use the
trace lift of the additive character and normalization
$Q^{-1/2}$ to define $f_F$ and $C_F$. We have
$$
         \sum_{\mathbf x\in F^4}|C_F(\mathbf x,\mathbf y)|^2
                                  \ll Q^6 .                    \tag{7}
$$
Indeed expand, with $(u,v),(a,b)$ the two unit pairs.
For each column pair $y,z$ consider
$$
        H(y,z)=\mathbb E_{x\in F}
               \prod_{w\in\{y,z\}} f_F(ux+vw) f_F(ax+bw).
$$
The left side of (7) divided by $Q^4$ is the sum of
$H(y_1,y_2)^2 H(y_3,y_4)^2$ over the two unit pairs.
If all four affine maps in one $H$ occur evenly, we must
have $a=u$ and $vy=by$ or $vy=bz$, with the slope equality
required in either case. This gives $O(Q^2)$ exceptional
choices for either pair of columns. All other terms are
$O(Q^{-2})$ by the square-root bound for each $H$, giving
(7). Here we use [Fouvry, Kowalski and Michel, Theorem 1.5(1)](https://arxiv.org/pdf/1405.2293#page=5)
and the same geometric argument as for eight affine maps in
the previous study. There are four maps here and the tuple
is normal as soon as one multiplicity is odd.

Use the [trace complex of the rectangle study](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
with just eight corner variables, fixed columns and base
$\mathbb A^4_{\mathbf x}$. Explicitly project away $u,v$ and
the eight nonzero variables $t_{bij}$, with $u,v$ nonzero,
using the compactly supported direct image of the additive
character sheaf of
$$
        \sum_{b,i,j}\left(t_{bij}
                 +(u x_{2b+i}+v y_{2b+j})/t_{bij}\right)
$$
with Tate twist $(4)$. Its trace over every extension is
$C_F$. The integral weights and uniform complexity follow by
the same bounded-degree and direct image estimates cited there.
The fixed columns change coefficients only. Apply
[Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with $m=1,A=6$. The stratum $X(3)$ has dimension at most
three and bounded total degree, and $|C_p|\le C_0p$ off it.

A proper closed set of bounded degree in four-space is
contained in the zero set of a nonzero polynomial of bounded
degree. For example, project each component generically to
a space of dimension one larger than that component, pull
back the defining equation of the image closure and multiply.
Projection does not increase degree. We can work over the
algebraic closure throughout. Since $C_p$ is unchanged on
multiplying the entire row tuple by a nonzero scalar, the
polynomial vanishes on all such multiples of each exceptional
tuple. For $p-1$ greater than the degree, every homogeneous
part therefore vanishes separately. Choose a nonzero part.
Increase $C_0$ to make the exception empty at the finitely
many smaller primes. This proves the third assertion.
By symmetry it also applies with a good row tuple fixed.

## 4. Counting the intermediate correlations

Write $\mathcal E_p$ for the event $|C_p|>C_0p$.
We need the following improvement over counting one forced
coordinate. For squarefree $R_0\ge K^{7/2}$,
$$
  \Pr\big(\mathcal B\text{ and }\mathcal E_p
                          \text{ for every }p\mid R_0\big)
           \ll_\epsilon (K R_0)^\epsilon K^{-5/4}.             \tag{8}
$$
This section proves (8). All implicit constants may depend
on the uniform degree bound from Section 3.

### 4.1 Two elementary counts

**Forced coordinates.** A nonzero polynomial in a fixed
number of variables of bounded degree forces at least one
coordinate to have boundedly many values given the preceding
ones, in any prescribed order and in boundedly many cases.
View it as a polynomial in the last variable. Either some
coefficient is nonzero at the preceding coordinates or a
fixed nonzero coefficient polynomial vanishes and we recurse.
A nonzero constant gives the empty event. The coefficients
may be in an extension field.

For simultaneous conditions modulo different primes, record
the cases. If the primes forcing a coordinate have product
$D$, its conditional proportion is $O(1/D+1/K)$ for given
residues by CRT. All bounded choices per prime together cost
$O_\epsilon(R_0^\epsilon)$, as do fixed powers of divisor
functions. In particular one polynomial per prime of a
squarefree modulus $S$ gives a proportion
$\ll_\epsilon S^\epsilon/\min(K,S)$, since the product of
the $\min(K,D)$ is at least $\min(K,S)$.

**Small integer normals.** Say that $\mathbf x$ has a short
relation if a nonzero integer vector $a$ of maximum norm
at most $K^{1/4}$ satisfies $a\cdot\mathbf x=0$. Such tuples
number $O(K^{15/4})$. Indeed take $a$ primitive, of maximum
norm $A$. Solve for a coordinate with coefficient $\pm A$.
The remaining three coordinates satisfy one congruence
modulo $A$ with $A^2$ solutions per full residue box by
primitivity. The bound is $O(K^3/A)$ for $A\le K$.
There are $O(A^3)$ normals of height exactly $A$, which
gives the claim on summing.

### 4.2 A homogeneous box lemma

Let $S\gg K^{13/4}$ be squarefree. At each $p\mid S$ prescribe
a nonzero homogeneous polynomial $H_p$ of bounded degree in
four variables. The number of positive integer $\mathbf x$
of size $O(K)$ satisfying $H_p(\mathbf x)=0\bmod p$ for all
these primes and **without** a short relation is
$$
                       \ll_\epsilon (KS)^\epsilon K^{11/4}.    \tag{9}
$$
The equations need have no common lift to characteristic zero.

First reduce to primitive vectors $X$ by writing $\mathbf x=gX$.
Discard primes dividing $g$. Their product is at most $g$,
so the remaining modulus is $\gg (K/g)^{13/4}$. Set $T$ equal
to a fixed sufficiently large multiple of $K/g$, with $T\ge1$.
Then $1\le X_i\le T$, and every nonzero integer normal to $X$
has length $\gg T^{1/4}$. It suffices to show
$O_\epsilon((TS)^\epsilon T^{11/4})$ for these primitive $X$,
since $\sum_g g^{-11/4}$ converges. Rename the remaining
modulus $S$. We can assume $T$ sufficiently large.

**First relation.** Take a shortest nonzero integer normal
$a$ in Euclidean length. It is primitive, and its maximum
norm $A$ satisfies
$$
                         T^{1/4}\ll A\ll T^{1/3}.
$$
For the upper bound take integer coefficients between zero
and $H$ with $H$ a sufficiently large multiple of $T^{1/3}$.
There are more coefficient vectors than the $4HT+1$ possible
integer dot products with $X$. Subtract two with the same
product. Group $A$ dyadically, at cost $O(A^4)$ normals per
group. In expressions involving a pivot we use the exact $A$.

Let $S_1$ be the product of the primes where $H_p$ vanishes
identically on the hyperplane of $a$. Here and below identical
vanishing is polynomial vanishing over the algebraic closure.
At each such prime the corresponding linear polynomial divides
$H_p$. There are boundedly many possible projective normals.
Fix $S_1$ and these possibilities, paying divisor losses.

* If $S_1>C T^{2/3}$ for a sufficiently large constant $C$,
  any two such $a$ are proportional over the rationals. Their
  two by two minors are multiples of $S_1$ and too small to
  be nonzero. Thus at most two primitive normals occur.
  Their integer hyperplanes contain $O(T^3/A)\ll T^{11/4}$
  points by the congruence count of Section 4.1.
* If $T^{1/3}\le S_1\le C T^{2/3}$, there are
  $O_\epsilon(S^\epsilon T^{1/3})$ normals. Indeed each
  prescribed projective class forces three coordinates modulo
  its prime, using the first nonzero coordinate as the free
  one. To count at scale $H=T^{1/3}$ use
  $1/D+1/H\le 2D^{-\log H/\log S_1}$ for every product
  $D\mid S_1$ of forcing primes. The three forced positions
  per prime save $H^3$ in a box of size $O(H^4)$.
  For each normal solve for a pivot coordinate of $X$ with
  coefficient $\pm A$ and discard primes dividing this pivot
  coefficient. On a modulus $\ge S/(S_1 A)\gg T$ we still have
  a nonzero polynomial per prime in the other three coordinates.
  Section 4.1 bounds the count by $O_\epsilon(S^\epsilon T^2)$
  per normal.

It remains to consider $S_1<T^{1/3}$.

**Second relation.** Set $L=C_1(T/A)^{1/2}$ with $C_1$ a
sufficiently large absolute constant, so $L\gg A$.
Take coefficient vectors with the pivot entry in $[0,A)$
and the other three in $[0,L]$. There are $\gg A L^3$
vectors and only $O(T L)$ possible dot products. The choice
of constant makes the first count larger. Subtract two to
obtain a nonzero integer normal $b$ with pivot entry of
absolute value less than $A$ and other entries $O(L)$.
It is independent of $a$, since every integral multiple in
the rational span of the primitive $a$ is an integer multiple.
There are $O(A L^3)$ choices for this second normal per $a$.

Use the full lattice of integer vectors in the rational span
of $a,b$. It admits a basis $a,c$ with $|c|\ll L$ and with
the two rows independent modulo **every** prime. To see this,
extend $a$ to an integral unimodular basis using the Euclidean
algorithm, and take the gcd $e$ of the last three coordinates
of $b$ in that basis. Then $c=(b+j a)/e$ for a suitable
$|j|\le e$, chosen to make the first coordinate integral.
The last three coordinates of $c$ are relatively prime, so
$a,c$ extend to a unimodular basis. In particular the map
with rows $a,c$ is onto $\mathbb Z^2$.

Let $W$ be the two-dimensional vector space cut out by
$a\cdot X=c\cdot X=0$. Write $S_2$ for the product of
$p\mid S/S_1$ where $H_p$ vanishes identically on this space
modulo $p$. For fixed $a$, at each such prime there are
boundedly many possible spaces, from linear factors of the
nonzero restriction to the hyperplane of $a$.

**Many primes containing the space.** If $S_2>C_2 T$ with
$C_2$ sufficiently large, fixing $a,S_2$ and the local spaces
determines $W$ over the rationals. Indeed for any two choices
$c,c'$ all three by three minors of $a,c,c'$ are divisible by
$S_2$ and are $O(A L^2)=O(T)$. Here we count the space only
once regardless of how many choices of $b$ led to it.

Let $D$ be the largest absolute two by two minor of $a,c$.
Then $D\gg A^2$. Subtracting a nearest integer multiple of
$a$ from $c$ reduces its parallel component to length at most
$|a|/2$. Its length remains at least $|a|$ by shortestness,
so the area of the parallelogram is $\gg A^2$. The squared
area is the sum of squares of the minors.

Project $W\cap\mathbb Z^4$ onto the two coordinates outside
a minor of size $D$. This projection is injective with image
a sublattice of index $D$ in $\mathbb Z^2$. Indeed the two
projected coordinates must give zero in the quotient by the
two pivot columns, a group of order $D$, and they map onto
that group by surjectivity of the full matrix. A triangular
basis, or counting the first coordinate and its fibers, gives
$O(T^2/D+T+1)$ points in the box. In detail the projection to
the first coordinate has step $d_1$, its kernel has step $d_2$
in the second coordinate and $d_1 d_2=D$.
Summing over the normals in the dyadic group thus costs
$$
        \ll_\epsilon S^\epsilon A^4(T^2/A^2+T+1)
                  \ll_\epsilon S^\epsilon T^{8/3}.
$$

**Remaining primes.** If $S_2\le C_2T$, the remaining modulus
is
$$
                     S_3=S/(S_1 S_2)\gg T^{23/12}.
$$
At each of its primes the nonzero binary homogeneous restriction
to $W$ has boundedly many projective zeros. A primitive $X$
remains nonzero at every prime. Record these local points.
For two possible $X,X'$ all two by two minors are divisible
by $S_3$.

Choose two coordinates giving an injective projection on
$W$ over the rationals. The slope of the projected pair
determines the primitive positive $X$. For slopes between
$0$ and $1$, distinct values differ by at least $S_3/T^2$
by the determinant condition. For larger slopes use reciprocals.
This gives $O(1+T^2/S_3)=O(T^{1/12})$ possibilities. We use
the original coordinates in the determinants, so even a
projection vanishing at a local prime causes no loss.
Including both choices of normals gives
$$
        A^4 (A L^3) T^{1/12}
           \ll A^{7/2} T^{3/2+1/12}\ll T^{11/4}.
$$
Local records and dyadic groups cost at most
$O_\epsilon((TS)^\epsilon)$. This proves (9).

### 4.3 Applying the lemma in both orientations

Record the primes of $R_0$ where $\mathbf y$ is bad, of
product $B$. Each such prime divides one of $y_1,y_2,y_1-y_2$
or the analogous three integers from the other pair. These
are all nonzero by positivity and $\mathcal B$. Assign each
prime to one such factor and let $B_1,B_2$ be the products for
the two pairs. Thus $B_i\ll K^3$. For fixed $\mathbf y$,
the remaining primes force polynomial conditions on $\mathbf x$.
By Section 4.1 the total proportion is bounded, up to divisor
losses, by
$$
     \frac1{\min(K,B_1)\min(K,B_2)\min(K,R_0/B)} .
$$
If $B\ge K^{1/4}$ this is $O(K^{-5/4})$. Indeed the first
two factors in the denominator supply at least $K^{1/4}$,
which suffices if $R_0/B\ge K$. Otherwise $B>K^{5/2}$.
If $R_0/B\ge K^{1/4}$ use at least $K$ from $B$. If
$R_0/B<K^{1/4}$ then $B>K^{13/4}$ and each $B_i\gg K^{1/4}$
with at least one exceeding $K$ for large $K$.

By symmetry we may now assume the products of bad primes
for $\mathbf x$ and for $\mathbf y$ are both below $K^{1/4}$.
For fixed $\mathbf y$, the good primes for $\mathbf y$
alone have product $\ge K^{13/4}$. If $\mathbf x$ has no
short relation use (9), giving the required proportion.
If $\mathbf x$ has a short relation, there are $O(K^{15/4})$
such tuples by Section 4.1. Fix each of them and use its good
primes, of product at least $K^{13/4}$, to bound the number
of $\mathbf y$ by $O_\epsilon(R_0^\epsilon K^3)$.
Since $15/4+3=8-5/4$, this proves (8).

For prime $q\asymp K^4$ the two collapse conditions are
impossible for large $K$ and matches have proportion $O(K^{-4})$.
Use (6), Section 3 and (8) to obtain
$$
      V(q,K)\ll_\epsilon q^{-1}+q^{-1/2}K^{-5/4+\epsilon}
                                      +K^{-4}.
$$
This proves the prime assertion in (4).

## 5. All squarefree moduli

We prove the second bound of (4). In (6) assign each prime
to one of four groups according to Section 3, with products

* $N$ for the ordinary bound $O(p)$,
* $R_0$ for the exception $|C_p|>C_0p$ with a vector of
  odd multiplicity, giving $O(p^{3/2})$,
* $M_0$ for matching rectangles,
* $D_0$ for collapse of both rectangles.

Resolve any overlaps by classifying the ordinary primes first.
The normalized factors cost $O_\epsilon(q^\epsilon N^{-1}R_0^{-1/2})$
in total. For one assignment use logarithms to base $K$,
$$
       n=\log_K N,\quad r=\log_K R_0,\quad
       m=\log_K M_0,\quad d=\log_K D_0 .
$$
We can assume $K>1$. Write $z$ for a saving exponent on the
proportion of tuples for this assignment, so the bound for
the proportion is $O_\epsilon((qK)^\epsilon K^{-z})$.

Reveal all four columns followed by all four rows, using
the first rectangle before the second within each group.
At $p\mid R_0$ first record whether $\mathbf y$ is good.
If bad, one column is zero or forced by an earlier column.
If good the equation of Section 3 forces a row position.
At a matching prime four positions in the second rectangle
are forced. At a collapse prime choose a pair in each rectangle
that must be equal. We may choose the two pairs independently.
The product of collapse primes assigned to any one position
divides a **nonzero** difference of size $O(K)$, so it is
$O(K)$. This is where removing the integer repetitions matters.

For each of the eight positions take the logarithm of its
product of forcing primes. By Section 4.1 their sum, with each
logarithm capped at one, gives a valid $z$.

* If none is capped, take $z=r+4m+2d$.
* Otherwise select one capped position. The other seven still
  contain the collapse requirements for at least one full
  rectangle, giving $d$ up to an $O(1/\log K)$ loss, absorbed
  in constants. They also contain at least three positions
  forced at every matching prime. This gives
  $z=1+\max(d,3\min(1,m))$.
* In either case if $r\ge7/2$ we may increase $z$ to at least
  $5/4$ by (8), ignoring all other requirements.

In all cases
$$
          n+r/2+z\ \ge\ \frac{37}{48}\min(4,n+r+m+d).          \tag{10}
$$
This is immediate without capping or if $m\ge1$ in the capped
case. Otherwise put $w=m+d$, so $z\ge1+3w/4$ since
$\max(d,3m)\ge3w/4$. Write $s=\min(4,n+r+w)$.
For $r<7/2$ we have
$n+r/2+z\ge 1+3s/4-r/4\ge 1/8+3s/4$.
For $r\ge7/2$ we have $z\ge\max(5/4,1+3w/4)$, so
$n+r/2+z\ge s/2+13/12$ by splitting at $w=1/3$.
Both imply (10), with equality in the last comparison possible
at $s=4$, $r=11/3$, $w=1/3$ at the level of these inequalities.
Summing the records costs $O_\epsilon(q^\epsilon)$ after
reducing the original $\epsilon$. This proves (4).

## 6. Applying the estimate to the inverse sum

Use the [corrected inverse sum](PRIME_SQUARES.md#4-a-weighted-second-moment)
for $m\sim H$, $d\sim A$, $y\sim B$, $AB\asymp R$,
numerators $k\in I$ of size and interval length $\asymp K$.
For $(y,Mm)=1$ it is
$$
 F_{m,y}=\sum_{\substack{d\sim A\\(d,Mm)=1}}\sum_{k\in I}
      a_{y,d,k} e_M(ku\overline{dy}) e_{dy}(-hk\overline{Mm}),
      \qquad e_b(v)=\exp(2\pi i v/b).
$$
Here $u$ is the fixed residue of the original line variable
$s\bmod M$. Set $F_{m,y}=0$ at excluded $y$. The coefficients
have absolute value at most one and are independent of $m$.
All scales are at least one and polynomial in $X$. Set
$$
 \gamma=\frac{37}{48},\qquad \theta=1-\gamma=\frac{11}{48},
 \qquad J=BA^2/H,\qquad
 \mathcal D=(1+B/A^2)(1/J+1/B)(B^\theta+B/K^{4\gamma}).
$$
Then the new joint estimate is
$$
 \boxed{\displaystyle
 \frac{\sum_{y\sim B}\sum_{m\sim H}|F_{m,y}|^2}{HBA^2}
 \ll_\epsilon X^\epsilon
 \left(\frac KA+\frac{K^3}{R}
    +\frac{K^2\sqrt{AR}}H\left(K^{-1/4}+\mathcal D^{1/8}\right)
 \right).}                                                     \tag{11}
$$
The older estimates can still be used wherever stronger.

### 6.1 Completion and multiplicity

Use [the same smooth completion in the row modulus](PRIME_SQUARES.md#42-completion-and-the-local-factors).
Put $L=ydd'$, $N=kd'-ld$ locally, with $l$ the second numerator.
The zero frequency gives the first two terms of (11) as before.
At nonzero frequency $j$ the complete sum is
$S_L(j,-hN\bar M)$ with weight $(H/L)\widehat w(jH/L)$.
Keep every pair $k,l$, including $N=0$.

Split $L=VqDD'$ as in that proof, with one change. In $q$
keep only primes $p\parallel y$ with $p\nmid dd'j$.
Thus every repeated prime power in $y$ stays in $V$.
As before $D$ contains the full prime powers of $d$ coprime
to $yd'$, and similarly for $D'$. The factors are coprime.
The factor at $q$ of the normalized sum is $f_q(Uk+U'l)$,
where
$$
   U=s d',\qquad U'=-s d,\qquad
                   s=-hj\overline{M(L/q)^2}\bmod q .
$$
The other factors and the two coefficients have the form
$a_l b_{k,l\bmod V}$. The [projection inequality (11)](PRIME_SQUARES.md#41-a-matrix-inequality-for-residue-classes)
and [Weil bound](https://arxiv.org/pdf/1502.00769#page=1)
therefore give the bound for the numerator average
$$
 \ll_\epsilon X^\epsilon W
       \big(K^{-1/4}+|T_{\rm dist}(U,U')|^{1/4}\big),\qquad
          G=(j,L),\quad W=V^{1/4}G^{1/2}.                     \tag{12}
$$
This time we can omit the support restriction used for (9)
of the prime-square study.

Let brackets denote the sum over $y,d,d',0<|j|\le Z$ divided
by $BA^2 Z$ with the unit tests, where $Z\ge J$ is polynomial
in $X$. Empty ranges are harmless. Put $U_*=(d,d')(y/q)$.
As in the [determinant count](PRIME_SQUARES.md#43-sampling-with-varying-moduli),
at fixed $y$, $q\mid y$ and $g\le(d,d')<2g$ dyadic, the
multiplicity of $(U,U')$ is
$$
                        O(g(1+A^2/q)(1+Z/q)).
$$
The count includes $q=1$. Insert (4), divide by $U_*$ and
normalize by $A^2 Z$ at fixed $y$. Up to $X^\epsilon$ each
group costs
$$
   \frac qy(1+q/A^2)(1/Z+1/q)(q^\theta+q/K^{4\gamma})
                                      \ll \mathcal D .
$$
Indeed $(q/y)(1/Z+1/q)\le 1/J+1/y$. We conclude that
$$
             \left\langle T_{\rm dist}^2/U_*\right\rangle
                             \ll_\epsilon X^\epsilon\mathcal D. \tag{13}
$$

### 6.2 Averaging the remaining weights

The other estimate needed is
$$
                   \left\langle (W^8 U_*)^{1/7}\right\rangle
                                   \ll_\epsilon X^\epsilon.   \tag{14}
$$
For each prime put $m,x,z,n$ equal to the valuations of
$y,d,d',|j|$ respectively, $u=x+z$, $e=\min(x,z)$ and
$g=\min(n,m+u)$. The exponent of $W^8 U_*=V^2G^4U_*$
is at most $3m+2u+4g+e$.
The weight is one locally in the following cases.

* $m=0$ and $u=0$, or $m=0,u=1,n=0$.
* $m=1$ and $u=n=0$.

For all remaining patterns
$$
       3m+2u+4g+e-7(m+u+n)\le-7 .                              \tag{15}
$$
Indeed the left side is at most $-4m-9u/2-3n$ by
$g\le n$ and $2e\le u$, and the listed exclusions suffice.
Thus the local sum after taking the seventh root and counting
multiples is $1+O(1/p)$, with geometric tails.

For clarity, record the exact valuations at the primes in
the remaining patterns only. Count multiples of the four
prescribed products in the four ranges to bound each record,
giving a relative factor $O(\prod p^{-m-u-n})$ with one
absolute constant. As $j\ne0$, all relevant primes are of
polynomial size. The product of $1+O(1/p)$ up to $X^C$ is
$O_\epsilon(X^\epsilon)$. For instance take
$s=1+1/\log(X^C)$ and use
$\sum_{p\le X^C}1/p\le \exp(1)\log\zeta(s)$ and
$\zeta(s)\le1+1/(s-1)$ for $X$ large. This proves (14).

Since $U_*\ge1$, (14) also bounds $\langle W\rangle$ up
to $X^\epsilon$. Hölder gives
$$
 \left\langle W |T_{\rm dist}|^{1/4}\right\rangle
 \le \left\langle(W^8 U_*)^{1/7}\right\rangle^{7/8}
      \left\langle T_{\rm dist}^2/U_*\right\rangle^{1/8}
                            \ll_\epsilon X^\epsilon\mathcal D^{1/8}.
$$
Apply (12) in the ranges $Z=2^i J$, using rapid decay of the
transform on successive shells. The factor $H/L\asymp1/J$
pays for the first range and the excess $2^i$ on the later
ranges is summable against the decay. Beyond polynomial
scales the trivial bound and rapid decay suffice. Restoring
the $K^2$ numerator pairs and $\sqrt L\asymp\sqrt{AR}$ in
the completion gives (11).

## 7. The new exponent ranges

Use the [previous completion, coefficient separation and Vaughan grouping](SELECTED_FREQUENCIES.md#3-combining-the-estimates).
As in [the earlier transfer](PRIME_SQUARES.md#5-from-the-moment-to-the-new-ranges),
set
$$
 \lambda=\log_X H,\quad \rho=\log_X R,\quad t=\lambda+\rho-1,
 \qquad a=\log_X A,\qquad k=\log_X K .
$$
Here $k,t$ denote exponents only. First take
$\lambda,\rho\ge1/2$, $0\le k\le t<1/10$ and put
$$
      E=\lambda-\rho+2t,\qquad C(k)=2\lambda-\rho-4k,\qquad
      F=t+\lambda/2 .
$$
The side of exponent $a$ is independent of the row modulus.
We always have $a\ge\rho/5$, so $k-a$ and $3k-\rho$ are
negative. For $a<C(k)$ the earlier selected bound already
saves. The two remaining terms of (11) have exponents which,
multiplied by eight, are
$$
 \begin{aligned}
 P(a,k)&=14k+4(a+\rho)-8\lambda,\\
 L(a,k)&=16k+4(a+\rho)-8\lambda+[\rho-3a]_+\\
       &\quad-\min(a+\rho-\lambda,\rho-a)
            +\max\big(\theta(\rho-a),\rho-a-4\gamma k\big).
 \end{aligned}                                                 \tag{16}
$$
Here $[x]_+=\max(0,x)$. Both are increasing in $k$ and
convex in $a$. Thus at fixed outer scales we may use $k=t$
and check both ends of a closed interval of factor sizes.

We use the [same free and fourth moment tests](SELECTED_FREQUENCIES.md#32-which-factor-sizes-work).
With cutoff $X^\nu$, $\rho/5\le\nu\le\rho/3$, the free
estimate saves if $F<\rho-\nu$. The centered fourth moment
saves on an independent side $\rho/5\le a\le\rho/2$ if $a>E$.
Its five tests, also used on a longer side below, require
negativity of
$$
     E-a,\quad 4t-\rho,\quad 2t+a-\rho,\quad
          2t+3a-\rho-\lambda,\quad 4t+2a-\rho-\lambda .
$$
An uncentered moment on a shorter side $b$ allows dependence
on $m$ on both sides when $b>E$ and $4t<\rho-b$.
Retain the real correction for (11). For the centered fourth
moment separate it into the smooth weight, with the
[coefficient restrictions of the earlier argument](SELECTED_FREQUENCIES.md#31-the-role-of-the-coefficients).

### 7.1 Original rows and a fixed partner factor

Take the shorter factor to be independent of $m$ as in
[the original row separation](SELECTED_FREQUENCIES.md#4-original-row-weights)
or the [fixed partner separation](LOCAL_DENSITIES.md#62-comparable-sizes).
In particular $Y_p\le X^{0.285}<X^{2\rho/3}$ by a power margin.
When $3\lambda+6t<4\rho$ take $\nu=\rho/3$. Then the free
estimate works and $a\ge\rho/3>E$ gives the centered moment.

Otherwise $\lambda\ge\lambda_0=(4-2t)/7$. Set
$$
           G_0=\rho-F,\qquad \nu=G_0-\eta
$$
for sufficiently small fixed $\eta>0$. Indeed
$\rho/5<G_0\le\rho/3$ by $t<1/10$ and the present case.
This choice gives a strict free-factor saving.
The lower limit is useful because $L(a,k)$ can **increase**
as $a$ decreases below $\rho/3$. Use the centered moment
for $a>E$. First check (16) for $G_0\le a\le E$ before
allowing the small enlargement by $\eta$.

Here $P(a,t)\le22t-4\lambda$. For $L$ the two values are
$$
 \begin{aligned}
 L(E,t)&=22t-4\lambda+
          \max\big(\theta(2-3\lambda),2-3\lambda-4\gamma t\big),\\
 L(G_0,t)&=16t+4\rho-7\lambda+
          \max\big(\theta F,F-4\gamma t\big).
 \end{aligned}                                                 \tag{17}
$$
Indeed $G_0\le\rho/3\le E$ and $2E\le\lambda$ since
$\lambda\le1/2+t$ and $t<1/10$. Each branch decreases with
$\lambda$ at fixed $t$, and $G_0=E$ at $\lambda_0$.
There the two branches of $L$ reduce to
$$
       \frac{(162+6\theta)t-16+2\theta}{7},
                       \qquad (24-4\gamma)t-2 .
$$
Both are strictly negative for $t<373/3921$, with the first
giving that endpoint. The upper bound for $P$ is negative
as well. By convexity and continuity this suffices for
$G_0-\eta\le a\le E$ with small enough $\eta$. At
$t=0.0951,\lambda=\lambda_0$ the lower choice $a=C(t)$
would have given $L>0$. The adjustment of the cutoff prevents
this gap.

For comparable scales put $\lambda=\rho=\beta$,
$t=2\beta-1$. If $C(t)>E$ the earlier selected and centered
moments cover the shorter factors. Otherwise $\beta\ge6/11$,
$G_0\le E$ and both $2-3\beta$ and $F$ are at most $4t$.
The two tests in (17) become
$$
            (40-3\theta)\beta-22+2\theta,\qquad
            (29+5\theta/2)\beta-16-\theta .
$$
They and $P(E,t)$ are negative for $\beta<1034/1887$, with
the first giving the endpoint. This proves the required
inequalities for (3).

### 7.2 Separate errors for each pair

Take $t<613/8913$. Keep the arbitrary phase on the side
carrying $c$ as in [the interval comparisons](SELECTED_FREQUENCIES.md#5-separate-absolute-errors).
Use the other factor as the independent one. For
$c\le X^{\rho-\nu}$ this gives $\nu\le a\le\rho-\nu$ in
bilinear terms. For $X^{\rho-\nu}<c\le R^{3/4}$ take $d=e$
directly, giving $\rho/4\le a\le\nu$ when that range occurs.

If $3\lambda+6t<4\rho$, take $\nu=\rho/3$. For $a\le\rho/2$
the previous tests suffice since $\lambda\ge1/2>6t$.
For $\rho/2\le a\le2\rho/3$ use the uncentered moment on the
other side when $a>4t$, as $\rho-a\ge\rho/3>E$. If $a\le4t$
use the centered moment on the longer independent side.
Here $B\ll H$ and $2K<A$. The five exponents are negative,
in particular $2t+3a\le14t<1+t$ and $4t+2a\le12t<1+t$.

Otherwise $\lambda\ge\lambda_0$. Choose $\rho-\nu=F+\eta$
with $\eta>0$ small, using $2\rho/3\le F<3\rho/4$.
The free estimate saves and $a\le F+\eta$. Use the earlier
selected estimate if $a<C(k)$. If $C(t)>F$, choose
$\eta<C(t)-F$. Otherwise it suffices to check (16) for
$C(t)\le a\le F$ before the enlargement by $\eta$.
Here $C(t)\ge\rho/3$ since
$\rho-3C(t)\le(132t-12)/7<0$.
Consequently $L(a,t)$ increases with $a$ on this interval.
The maximum in (16) at $a=F$ takes its first branch since
$\rho-F\le4t$ by $C(t)\le F$ and $\lambda\ge\lambda_0$
(which imply $t\ge3/47$). We get
$$
 \begin{aligned}
 L(F,t)&=4+24t-10\lambda-\gamma(1-3\lambda/2)
          \le\big((188-3\gamma)t-12-\gamma\big)/7,\\
 P(F,t)&=4+22t-10\lambda\le (174t-12)/7 .
 \end{aligned}
$$
The first bound gives $t<613/8913$, and the second is
strictly negative throughout that range.

### 7.3 Margins and transfer

All tests used at the limiting scales are strict in the
successful estimate. The cutoff is chosen at the outer scales
before the bilinear factor size is known. Cover the compact
sets of allowed factor and frequency exponents by the successful
tests. As in the [previous finite cover argument](PRIME_SQUARES.md#53-transfer-and-margins),
continuity of the endpoints allows that choice on an open
neighborhood, then a finite cover of the outer scales gives
uniform margins inside the stated ranges. This includes
equality in the case split $3\lambda+6t=4\rho$.
Choose $\xi$, then smoothing and divisor losses sufficiently
small. The [small partner and edge estimates](SELECTED_FREQUENCIES.md#41-completing-the-step-range)
apply since $373/3921<1/10$. The comparison term vanishes
on the centered test. The [removal of higher powers and partial
summation](DISTINGUISHED_PRIMES.md#62-unequal-sizes) and
[deduction of the representation asymptotic](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
are unchanged. This gives Section 1. For any fixed $\delta$
in (2) the remaining signed steps satisfy $st<X^{1-\delta}$
in the original line variables.

## 8. Checks and the next question

The [calculation](checks/distinct_rectangles.py) removes
repetitions before squaring and sums over every unit pair.
For $I=[K,2K)$, $h=2$, some [archived values](checks/distinct_rectangles.csv)
are below. The third column is the full second moment of
$T_q$ divided by $q^2$. The last is the average of the
**absolute** signed remainders for the selected triples.

| $K$ | $q$ | Full second moment | $V(q,K)$ | Selected mean absolute remainder |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 83 | 0.568803 | 0.019594 | 0.102719 |
| 4 | 257 | 0.303044 | 0.008049 | 0.062065 |
| 5 | 631 | 0.184523 | 0.003998 | 0.048074 |
| 6 | 1297 | 0.123730 | 0.002111 | 0.034298 |
| 6 | 1309 | 0.054119 | 0.000088 | 0.008399 |

These are finite checks. The Cauchy bound is quite loose at
these sizes. For example at $K=6,q=1297$ the [earlier signed
mean](checks/selected_rectangles.csv) was about $-0.000642$,
much smaller in absolute value than the last column here.

The [tests](checks/test_distinct_rectangles.py) directly expand
(6) and (7) in small examples, check the CRT and scaling
identities, enumerate even patterns, test short relations
and slope separation, and evaluate the boundary exponents
as rational numbers. [MixedDistinctRectangles.lean](BitstringSieve/MixedDistinctRectangles.lean)
checks finite algebra, the pigeonhole relation, determinant
and exponent comparisons, the local valuation budget and the
cutoff inequalities. The geometric, trace-function and analytic
proofs including the passage to prime counts are outside Lean.
From the Lean directory run

```text
python -B checks/distinct_rectangles.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next question is whether $V(q,K)\ll_\epsilon K^{-4+\epsilon}$
for prime $q\asymp K^4$. At that scale the ordinary and matching
terms already satisfy the bound. The only remaining term in
this proof comes from the intermediate correlations on
$\mathcal E_q$. A sufficient condition is a codimension-two
exceptional set for the pairs of rectangles on the open set
of distinct rows and columns. It would also suffice to save
another $K^{3/4}$ in their total contribution by cancellation.
This would put the absolute remainder in the selected sample
at $O_\epsilon(K^{-1+\epsilon})$, the same exponent as the
repeated-coordinate term.

The [reciprocal-section argument](RECIPROCAL_SECTIONS.md) gives
this codimension bound when the coordinates are also nonzero,
proves the requested moment estimate and extends it to all
squarefree moduli by counting the four differences first.
