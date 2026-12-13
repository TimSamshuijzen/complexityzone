# Collective cancellation among even character ratios

This continues the [constant direction calculation](CONSTANT_DIRECTION.md#3-multiplicative-characters-at-the-fixed-point)
for the gap $h=2$. Keep the ordered denominator pairs, the
two triangular matrices with independent second rows, and
the weight for rectangles meeting in exactly one cell.

Here is the distinction that matters for this question.
**Differences of equal-length blocks of ratios cancel** in
a typical cyclic ordering, even for blocks containing a
positive fraction of the ratios. There is also a common
term in every block. Its size at the prescribed gap
remains open.

The proof below gives two quantitative results for review.

* The complete second moment in the earlier calculation
  improves from $O(K^{-1})$ to $O(K^{-6/5})$. The extra
  saving comes from counting points of a homogeneous
  exceptional set on the short integer grid.
* In mean over the generators of the even character group,
  the sum of the worst interval errors over **all modes**
  is $O(K^{-6/5}\log K)$. This allows each mode to pick
  its own interval after seeing the coefficients. The gap
  stays fixed. Only the ordering of the ratios changes.

The interval argument is independent of the improvement to
the moment. Using the earlier moment alone gives the same
conclusions with $6/5$ replaced by $1$.

## 1. The signed coefficients

Use the [previous definitions](CONSTANT_DIRECTION.md#1-the-matrix-and-the-complete-estimate).
In brief, $N=K^2$, $p\asymp K^4$ is prime, $P\asymp K^4$
counts the denominator pairs and $B\ll K^4$ counts the
chosen primitive directions. The matrix at dilation $\rho$
has entries $P^{-1/2}N^{-2}F_\lambda(s,t)$, with the
partner mean subtracted. Take a fixed real orthonormal
eigenbasis $v_i$ of $A_1^{\mathsf T}A_1$ and retain the
indices of positive eigenvalue $g_i$. Put
$$
 z_i(\rho)=(v_i^{\mathsf T}\mathbf1) A_\rho v_i,\qquad
 f_i(\rho)=\|z_i(\rho)\|^2,\qquad f=\sum_i f_i,\qquad
 \mathcal C=f(1)=\|A_1\mathbf1\|^2.
$$
The last equality uses orthogonality at $\rho=1$. At other
dilations $f$ need not equal $\|A_\rho\mathbf1\|^2$.
This distinction changes even the character diagonal.

For all multiplicative characters of $\mathbb F_p^\times$ set
$$
 r_{i\chi}=\mathbb E_\rho\overline{\chi(\rho)}z_i(\rho),
 \qquad
 H_i(\psi)=\sum_\chi\langle r_{i\chi},r_{i,\psi\chi}\rangle,
 \qquad H=\sum_i H_i .
$$
Conjugate the first entry in the inner product. Expanding
$\|z_i\|^2$ by Fourier inversion gives
$$
 H_i(\psi)=\mathbb E_\rho\overline{\psi(\rho)} f_i(\rho).
                                                               \tag{1}
$$
Swapping the ordered denominators gives $z_i(-\rho)=Jz_i(\rho)$
for one permutation $J$. Thus $f_i$ descends to
$\Gamma=\mathbb F_p^\times/\{\pm1\}$, of order $n=(p-1)/2$.
Odd ratios vanish. Write $\mu_i=\mathbb E_\Gamma f_i$,
$\mu=\sum_i\mu_i$. Then
$$
 \sum_{\psi\in\widehat\Gamma}H(\psi)=\mathcal C,\qquad
 H(1)=\mu,\qquad
 \sum_{\substack{\psi\in\widehat\Gamma\\\psi\ne1}} H(\psi)
                      =\mathcal C-\mu .                        \tag{2}
$$

The estimate proved in Sections 4–6 is
$$
 \boxed{\mathbb E_{de,s,t}(|Y_\lambda(s,t)|^2+|F_\lambda(s,t)|^2)
          \ll K^{-6/5},\qquad \mu\ll K^{-6/5}.}                \tag{3}
$$
For each $i$, Cauchy and Parseval give
$\sum_\chi|\langle r_{i\chi},r_{i,\psi\chi}\rangle|\le\mu_i$.
Hence deleting any $M$ ratios per mode costs at most $M\mu$.
This now permits $M=o(K^{6/5})$. The rest of the argument
concerns far larger sets, where the signs matter.

## 2. Intervals in a cyclic ordering

Let $\theta$ be a generator of $\widehat\Gamma$. For each
cyclic interval $J$ in $\mathbb Z/n$ let
$$
 E_i(\theta,J)=
   \sum_{k\in J}H_i(\theta^k)-\frac{|J|}{n}f_i(1).
$$
Allow an interval to wrap around zero. The following estimate
keeps the maximum **inside** the expectation.
$$
 \boxed{\displaystyle
 \mathbb E_\theta\sum_i\max_J |E_i(\theta,J)|
 \le 2(1+2\log n)\left(\mu-\frac{\mathcal C}{n}\right).}       \tag{4}
$$
Here and below the generators are uniform. No independence
is assumed between the choices of intervals.

**Proof.** Write $\theta(\rho)=e^{2\pi i j/n}$ and
$|j|_n=\min(j,n-j)$ for $0\le j<n$. In (1) the point
$\rho=1$ contributes precisely the subtracted term. At every
other point the geometric series has modulus at most
$1/|\sin(\pi j/n)|\le n/(2|j|_n)$. Consequently
$$
 \sum_i\max_J |E_i(\theta,J)|
 \le D(\theta):=\sum_{\rho\ne1}\frac{f(\rho)}{2|j_\theta(\rho)|_n}.
                                                               \tag{5}
$$
This bound is deterministic and computable for any ordering.
Positivity of $f_i$ is essential for the use of $\mu_i$.

For a fixed $\rho$ of order $m>1$, the index $j$ has the
distribution $(n/m)u$ with $u$ uniform on the units modulo $m$.
Indeed changing the generator multiplies the index by a
uniform unit modulo $n$, and reduction onto the units modulo
$m$ is surjective by the Chinese remainder theorem. Thus
$$
 \mathbb E_\theta\frac{1}{2|j|_n}
 \le \frac{m}{n\varphi(m)}
              \sum_{\substack{1\le u<m\\(u,m)=1}}\frac1u
 \le \frac{2(1+2\log m)}{n}.                                 \tag{6}
$$
For the first inequality use
$1/\min(u,m-u)\le1/u+1/(m-u)$. For the second, multiply the
coprime harmonic sum by $\prod_{\ell\mid m}(1+1/\ell)$
over primes. The products $ud$ with $d$ a square-free divisor
of $m$ are distinct, since $(ud,m)=d$, and at most $m^2$.
Their reciprocal sum is at most $1+2\log m$. Finally
$\prod_{\ell\mid m}(1-\ell^{-2})\ge1/2$ by comparison with
the telescoping product over all integers from two onward.
Summing (6) against $f(\rho)$ proves (4).

## 3. What disappears and what survives

Put $S_\theta(J)=\sum_{k\in J}H(\theta^k)$. By (3) and (4),
$$
 \mathbb E_\theta\max_{|J|=|J'|}
      |S_\theta(J)-S_\theta(J')|\ll K^{-6/5}\log K.             \tag{7}
$$
Both intervals may avoid the trivial ratio and have length
$\lfloor(n-1)/2\rfloor$. This is a signed estimate for two
disjoint sets covering all but at most one nontrivial ratio
when the intervals are placed consecutively. By (5), the
same proof allows at most $R$ disjoint intervals per mode
with error $R D(\theta)$ after subtracting their common term.
Allowing $M$ arbitrary deletions as well costs another $M\mu$
if keeping the original main term. For instance, for fixed
$\epsilon>0$ and $R,M\le K^{6/5-\epsilon}$ the combined
error tends to zero in mean and hence in probability.
These statements do not give a worst-generator bound.

We can also bound **uncentered** blocks. The
[fixed-gap trace bound](LARGE_DETERMINANTS.md#1-the-signed-matrix-at-a-prescribed-pair)
gives $\mathcal C\le B\,\mathrm{tr}(A_1^{\mathsf T}A_1)\ll K^{5/2}$.
Consequently
$$
 \boxed{\mathbb E_\theta\max_{|J|\le L}|S_\theta(J)|
       \ll L K^{-3/2}+K^{-6/5}\log K.}                         \tag{7a}
$$
This tends to zero for $L=o(K^{3/2})$. The same bound holds
with the sum over modes of the individual maxima, because
the main terms are nonnegative and sum to at most
$L\mathcal C/n$. The two terms balance at about
$K^{3/10}\log K$. For smaller sets the direct $L\mu$
bound is also available.

There is a shorter equivalent target. Fix $0<\epsilon<6/5$
and take $L=\lceil nK^{-6/5+\epsilon}\rceil\asymp K^{14/5+\epsilon}$.
Then
$$
 \mathbb E_\theta\max_{|J|=L}
 \left|\frac nL S_\theta(J)-\mathcal C\right|
                 \ll K^{-\epsilon}\log K .                    \tag{8}
$$
In particular $\mathcal C=o(1)$ is equivalent to
$$
 \boxed{\displaystyle
       \mathbb E_\theta\left|\sum_{k=1}^{L}H(\theta^k)\right|
                           =o(L/n).}                           \tag{9}
$$
The interval in (9) contains no trivial ratio for large $K$.
It uses only a vanishing fraction of the even ratios. If
$\mathcal C$ stays bounded below along a subsequence, then
for a proportion tending to one of generators, **every**
block of this length has a positive real part of order at
least $L/n$. This follows from Markov's inequality in (8).

There is an exact obstruction to going further using only
the mean and positivity. The model $f=\mathbf1_{\rho=1}$
on $\Gamma$ has $\mu=1/n$, $H(\psi)=1/n$ for every even
ratio, zero error in (4), and nontrivial sum $1-1/n$.
It is even a squared amplitude. It makes no claim to come
from the rectangle matrix. Thus a proof of (9) has to use
additional arithmetic of that matrix. The common contribution
cannot be bounded by checking more equal-length differences.

### 3.1. A single block that bounds the full answer

One can remove the average over orderings from the **test**
by using a triangular weight. For $1\le L\le n$ define
$$
 Q_{i,L}(\theta)=\frac{n}{L^2}
   \left(L\mu_i+2\operatorname{Re}\sum_{k=1}^{L-1}
                           (L-k)H_i(\theta^k)\right).
$$
The weights count the differences of two indices in
$\{0,\ldots,L-1\}$. By (1),
$$
 Q_{i,L}(\theta)=\sum_{\rho\in\Gamma} f_i(\rho)
       \left|\frac1L\sum_{k=0}^{L-1}\theta(\rho)^k\right|^2
       \ \ge\ f_i(1).                                        \tag{9a}
$$
This inequality holds for every generator. In particular
one upper bound works even if the generator was selected
using the values of the coefficients. Write
$Q_L=\sum_i Q_{i,L}$. We have
$$
 \boxed{\mathcal C\le\sum_i\min_\theta Q_{i,L}(\theta)
       \le\min_\theta Q_L(\theta)
       \le\mathbb E_\theta Q_L(\theta)
       \le\mathcal C+\frac{n}{L}\mathbb E_\theta D(\theta).}  \tag{9b}
$$
For the last step write $Q_{i,L}$ as $n/L^2$ times the
sum of $L$ interval sums of length $L$, one for each
subtracted index. Their main terms give $f_i(1)$ exactly.
Bound the errors by (5) before averaging.

At the length of (8), the gap between the endpoints in
(9b) tends to zero. Consequently it is necessary and
sufficient to find **one** generator for each $K$ with
$Q_L(\theta)=o(1)$. One can also choose a separate
generator per mode if the sum of those upper bounds tends
to zero. Only the first $L-1$ nontrivial powers and their
conjugates enter. The diagonal $n\mu/L$ already tends to
zero. An upper estimate for the weighted real part over
those powers would suffice without an absolute value on
the whole sum.

The point mass above gives $Q_L=1$ for every $L$.
Multiplying it by $K^{5/2}$ keeps its mean $O(K^{-3/2})$
and saturates the first term of (7a). A further improvement
has to distinguish arithmetic concentration at one from
this model.

## 4. An exceptional set with uniform sections

We now prove (3). The starting point is the
[complete shape sum](CONSTANT_DIRECTION.md#41-complete-scalar-cancellation-for-two-shapes).
Write a shape as three rows $(x,X_1,X_2)$ and three columns
$(y,Y_1,Y_2)$, each triple distinct. It stands for
$$
 R=\{x,X_1\}\times\{y,Y_1\},\qquad
 Q=\{x,X_2\}\times\{y,Y_2\}.
$$
Use $e=(\lambda,s,t)$, $r=\alpha s+\beta t$ with
$\alpha\beta\ne0$, $\lambda str(s-t)(s-r)\ne0$.
With $\mathrm{Kl}$ the real normalized rank-two Kloosterman
trace, let
$$
 H_R(s)=\prod_{(u,v)\in R}\mathrm{Kl}(s(u+\lambda v)),\qquad
 b_e(X)=H_R(s)H_R(t)H_Q(s)H_Q(r).
$$
For two shapes $X,X'$ group their six row coordinates into
$\mathbf x$ and their six columns into $\mathbf y$. Put
$$
 C(\mathbf x,\mathbf y)=\sum_e b_e(X)b_e(X').
$$
The sum includes all nonzero field directions. In auxiliary
sums evaluate the displayed products even with repeated
coordinates. The final grid has distinct triples.

For a sufficiently large uniform constant $c_0$ call a pair
of valid triples on each side exceptional when
$|C|>c_0p^{3/2}$. We need three facts.

1. All exceptional pairs lie on the zero set of a nonzero
   bihomogeneous polynomial of bounded degree in the two
   groups of six variables.
2. For any fixed valid $\mathbf y$ there are $O(K^5)$
   exceptional $\mathbf x$ in $I^6$, where
   $I=[K,2K)\cap\mathbb Z$.
3. The same holds with $\mathbf x,\mathbf y$ exchanged.

The [previous global stratification](CONSTANT_DIRECTION.md#43-returning-to-the-interval)
puts the exceptional pairs in a bounded-degree set of
dimension at most eleven. The column mask there is one on
valid pairs. Take a nonzero bounded-degree polynomial
vanishing on this set, for example by linear projection of
its components to hypersurfaces over the algebraic closure.
Now $C(a\mathbf x,b\mathbf y)=C(\mathbf x,\mathbf y)$ for
$a,b\in\mathbb F_p^\times$, by reindexing the edges as
$(b\lambda/a,as,at)$. Distinctness is preserved. The
polynomial therefore vanishes under all these rescalings
of each exceptional point. Since $p-1$ exceeds its degree
for large $K$, each bihomogeneous part vanishes there.
Take any nonzero part. This proves the first fact.

### 4.1. Six free variables suffice

Fix two distinct-entry column triples $y_*,y_*'$ over the
base field. They may equal each other. Over every finite
extension of size $q$, using the lifted additive character,
we claim
$$
 \sum_{\mathbf x\in\mathbb F_q^6}
           |C(\mathbf x,\mathbf y)|^2\ll q^9.                 \tag{10}
$$
For a single fixed column triple write
$$
 B_{y_*}(e,e')=\mathbb E_{x,X_1,X_2} b_e(X)b_{e'}(X).
$$
The left side of (10) is exactly
$q^6\sum_{e,e'} B_{y_*}(e,e')B_{y_*'}(e,e')$. By Cauchy
it suffices to show
$$
                  \sum_{e,e'} |B_{y_*}(e,e')|^2\ll q^3         \tag{11}
$$
uniformly for each fixed triple.

The three row averages factor. In one row the arguments
have the form $a(z+\lambda y_j)$, for a nonzero slope $a$.
A singleton affine argument saves $q^{-1/2}$ in that row
by [Fouvry, Kowalski and Michel, Section 3.2](https://arxiv.org/pdf/1405.2293#page=17)
and the trace bound, as in the
[earlier exchange](CONSTANT_DIRECTION.md#42-the-exchange-of-the-two-shape-sums).
Write $P_1=\{s,t\}$, $P_2=\{s,r\}$ and use primes for $e'$.

* If both $P_1\ne P_1'$ and $P_2\ne P_2'$, each private
  row has a singleton because an unmatched slope occurs
  at two distinct intercepts. For the common row choose
  an unmatched slope of $P_1$ at $Y_1$. The argument there
  is a singleton unless
  $\lambda y_i=\lambda' y_j$ for some **different** indices.
  Each such match fixes $\lambda'/\lambda$ or is impossible,
  even when the triple includes zero. Thus $O(q^6)$ pairs
  cost $O(q^{-3})$ each in (11), apart from $O(q^5)$
  pairs costing $O(q^{-2})$ each.
* If either pair agrees there are $O(q^4)$ choices. One
  unordered pair determines $s,t$ up to two choices because
  $\beta\ne0$. Exclude $\lambda=\lambda'$ and the same
  cross-index matches, at a cost of $O(q^3)$ pairs with
  bounded summands. Otherwise take a nonzero column among
  $y,Y_1$ in the first private row. Its intercept differs
  from both intercepts for the other edge, so a singleton
  saves $q^{-1/2}$ before squaring.

This proves (11) and (10), including the possibility $r=t$.

### 4.2. The two uniform grid bounds

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
to the six free coordinates with $m=1$ and $A=9$. As in
the global calculation the complex is the compact direct
image of the 32 Kloosterman phases with Tate twist 16 and
the indicated edge exclusions. Fixing the columns leaves
a bounded number of variables and bounded degrees uniformly
in their values. Weights are integral. The exceptional
stratum for weight four has dimension at most $9-4=5$
and bounded degree. Outside it $|C|\ll p^{3/2}$. Increase
$c_0$ once to accommodate this estimate. The
[short grid bound](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors)
proves the second fact. Transposition and the bijection
$(\lambda,s,t)\mapsto(1/\lambda,\lambda s,\lambda t)$
prove the third.

## 5. Counting the homogeneous exceptional set

We give details of the extra saving on the short grid. All
degrees in this section are bounded independently of $K$.
We work over $\overline{\mathbb F}_p$ and only count integer
points reduced modulo $p$. We use repeatedly that a variety
of bounded degree and dimension $d$ meets a product of
intervals of length $O(U)$ in $O(U^d)$ points when the
coordinates reduce injectively. One proof is to split into
irreducible components, slice each positive-dimensional
component by a nonconstant coordinate, and induct using the
degree bound for hyperplane sections.

### 5.1. A nonlinear homogeneous polynomial in six coordinates

Let $V$ be the zero set of an absolutely irreducible
homogeneous polynomial of degree at least two in six
variables. Then
$$
 \boxed{\#\{x\in I^6:x\bmod p\in V\}\ll K^{24/5}.}             \tag{12}
$$
The bound is uniform in the coefficients. We prove it by
covering the **rational directions** of the points by
projective lines. A projective line here comes from a
two-dimensional rational subspace of $\mathbb Q^6$. Its
height $D$ is the covolume of its full integer lattice.

**Covering.** First count primitive integer vectors in the
cube $\|x\|_\infty\le U$, $1\le U\le 2K$. For nonzero primitive
$x$, the lattice of integer relations $h\cdot x=0$ has
rank five and covolume $\|x\|_2$. Indeed a basis extends to
a unimodular basis by adjoining a vector of scalar product
one with $x$, of perpendicular height $1/\|x\|_2$. By
[Minkowski's second theorem](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf#page=37)
the five successive minima have product $O(U)$. Four
independent relations at the first four minima therefore
have product of lengths $O(U^{4/5})$. Their common kernel
is a line in projective space through $[x]$ with
$$
                            D\ll U^{4/5}.                      \tag{13}
$$
Indeed the exterior product of the four relations has
integral coordinates and norm at most that product of
lengths. Its Hodge dual is an integer multiple of the
primitive exterior product of a basis of the kernel lattice.
The latter is primitive since the lattice is saturated and
a basis extends to an integer basis of $\mathbb Z^6$.

**All lines.** Use a shortest vector $v$ of the kernel
lattice and extend it to a basis $v,w$, reducing $w$ along
$v$ until the absolute projection on $v$ is at most
$\|v\|_2/2$. If the lengths have dyadic sizes $A,B$, then
$1\le A\le B$ and $D\asymp AB$ by the angle bound. There
are $O(A^6B^6)$ possible pairs of these sizes up to constant
enlargement. Each line provides $\gg B/A$ pairs by replacing
$w$ by $w+jv$ for $0\le j\le B/A$, within the enlarged
bounds. A pair determines a unique line. The line count
is therefore $O((AB)^6 A/B)$. In a dyadic height range
$D\asymp T$ this sums to $O(T^6)$ since
$\sum_{A\ll\sqrt T} A^2/T\ll1$ over dyadic $A$.

The two basis vectors are independent modulo $p$ by
saturation. Unless the reduced line is contained in $V$,
the binary restriction has at most $\deg V$ projective
roots. Two distinct rational directions of height at most
$U$ cannot reduce to the same point, since their two by
two minors are bounded by $2U^2<p$. Each rational direction
has at most two primitive representatives. Hence all
noncontained lines together give $O((U^{4/5})^6)$ primitive
vectors.

**Contained lines.** There are only $O(T^{9/2})$ such
lines in the same height range. To see the saving, split
according to the reduction of a chosen shortest $v$.

* At a smooth point $v$ there are $O(A^5)$ choices for
  $v$. The vector $w$ lies in $V$ and in its tangent
  hyperplane at $v$, by differentiating along the line.
  This intersection has dimension at most four, since $V$
  is irreducible and nonlinear. There are $O(B^4)$ choices
  for $w$.
* At a singular point there are $O(A^4)$ choices for $v$,
  since the singular locus has dimension at most four
  for $p$ larger than the degree. There are $O(B^5)$
  choices for $w\in V$. All the $\gg B/A$ replacements
  above are still in $V$ modulo $p$ with the same singular
  first vector. Dividing by this multiplicity gives
  $O(A^5 B^4)$ again.

These grid counts use only lengths $O(U^{4/5})$. Summing
$O(T^4 A)$ over dyadic $A\ll\sqrt T$ proves the assertion.
Each line contains $O((1+U/A)(1+U/B))=O(U^2/T)$ lattice
points in the cube by the reduced basis and (13).
Consequently the contained lines cost
$$
 \ll \sum_{\substack{T\ll U^{4/5}\\T\ {\rm dyadic}}}
                U^2 T^{9/2-1}\ll U^{24/5}.
$$
This proves the primitive count in both cases. Finally,
divide out the coordinate gcd $d\le 2K$, which is a unit
modulo $p$. Homogeneity permits the primitive estimate with
$U=2K/d$ and $\sum_d d^{-24/5}<\infty$ proves (12).

### 5.2. Mixed factors and varying hyperplanes

We can now count the exceptional pairs of Section 4. Factor
the bihomogeneous polynomial over $\overline{\mathbb F}_p$.
Each irreducible factor is bihomogeneous, by comparing the
highest and lowest degrees in each group separately.
Factors depending only on rows give $O(K^5)$ choices of
$\mathbf x$ and, for each valid choice, $O(K^5)$ exceptional
columns by Section 4. Pure column factors have the same cost.
This is where uniform sections are needed.

Let $P(\mathbf x,\mathbf y)$ be one irreducible factor
depending on both groups. We need the following elementary
way of testing its linear factors after specialization.
For each coordinate vector $e_i$ in the row space there is
a bounded integer vector $w_i$ independent of $e_i$ such that
$$
  P(w_i+t e_i,\mathbf y)\ne 0
  \quad\text{as a polynomial in }\mathbf y
  \quad\text{for every }t\in\overline{\mathbb F}_p.             \tag{14}
$$
To prove this, write $P=\sum_\nu c_\nu(\mathbf x)\mathbf y^\nu$.
The $c_\nu$ have no nonconstant common factor by irreducibility.
Over the fraction field in the other five row variables
their gcd in $x_i$ is one by Gauss's lemma. The univariate
Bézout identity, with denominators cleared, gives
$\sum_\nu a_\nu(\mathbf x)c_\nu(\mathbf x)=b(\mathbf x_{\ne i})$
with $b\ne0$ of bounded degree. For uniformity, univariate
extended Euclid on a bounded list of bounded-degree
polynomials requires boundedly many field operations, so
the degrees of all numerators and denominators stay bounded.
Choose the other five coordinates from a fixed grid of
positive integers larger in side length than $\deg b$, with
$b\ne0$, and set the $i$-th coordinate of $w_i$ to zero.
This proves (14).

Put $H=\lfloor K^{1/5}\rfloor$. Discard column tuples for
which $P(w_i+t e_i,\mathbf y)=0$ for some $i$ and
$t=a/b$ with $|a|\le H$, $1\le b\le H$. By (14) there are
$O(H^2 K^5)$ such tuples. This includes all specializations
where $P(\cdot,\mathbf y)$ vanishes identically. On valid
discarded columns there are only $O(K^5)$ exceptional rows
per tuple by Section 4.

For each remaining $\mathbf y$ factor $P(\cdot,\mathbf y)$.
The nonlinear factors cost $O(K^{24/5})$ by (12).
For a linear factor $\ell$ take $i$ with $\ell(e_i)\ne0$.
Slice the row cube in the directions $e_i,w_i$. In detail,
complete them with four coordinate vectors to an integer
matrix of bounded nonzero determinant. In its coordinates
all row points have bounded common denominator and size
$O(K)$. Clearing that denominator preserves $\ell=0$.
Fix the four extra integer coordinates in $O(K^4)$ ways.

Two solutions in the remaining coordinates with differences
$(a,b)$ of absolute values at most $H$ would give
$a\ell(e_i)+b\ell(w_i)=0$. If distinct then $b\ne0$,
and after a simultaneous sign change $t=a/b$ is one of
the discarded slopes. This contradicts
$P(w_i+t e_i,\mathbf y)\ne0$. Thus the remaining solutions
are separated by more than $H$ in maximum norm. They lie on
one affine line modulo $p$, which by itself gives at most
$O(K)$ solutions. To obtain the stronger $O(K/H)$ here,
take differences from one solution. Any two differences
are proportional modulo $p$, so their integer determinant
is zero since it is $O(K^2)<p$. All the points therefore
lie on an ordinary real line of length $O(K)$ in the box.
The asserted spacing gives $O(1+K/H)$ points. This works
also for linear factors over the algebraic closure.

Combining the costs gives the desired bound
$$
 \boxed{\#\{\text{exceptional pairs in }I^{12}\}
  \ll K^{10}+H^2K^{10}+K^6(K^{24/5}+K^5/H)
  \ll K^{54/5}.}                                             \tag{15}
$$
The previous count was $O(K^{11})$.

## 6. The complete moment

We retain the [complete scalar estimate for distinct shapes](CONSTANT_DIRECTION.md#41-complete-scalar-cancellation-for-two-shapes),
$|C|\ll p^2$ when $X\ne X'$. On identical shapes use
$O(p^3)$. Extend the nonnegative sum of squares in the
denominator direction to the full field of nonzero
directions before expanding, exactly as in the
[earlier moment](CONSTANT_DIRECTION.md#43-returning-to-the-interval).
The direction multiplicity is bounded. By (15),
$$
 \begin{aligned}
 \mathbb E_{de,s,t}|Y_\lambda(s,t)|^2
 &\ll \frac{K^{-8}}{Pp^2}
       \big(K^{12}p^{3/2}+K^{54/5}p^2+K^6p^3\big)\\
 &\ll K^{-2}+K^{-6/5}+K^{-2}.
 \end{aligned}
$$
The [partner centering term](CONSTANT_DIRECTION.md#44-partner-centering)
has mean square $O(K^{-2})$. This proves the first part of
(3). The bounded multiplicity of $(\rho,u)\mapsto(s,t)$
for each denominator pair gives
$$
 \mathbb E_\rho\|A_\rho\|_F^2\ll K^{-4}K^{-6/5}=K^{-26/5}.
$$
Finally $|v_i^{\mathsf T}\mathbf1|^2\le B$ and the sum of
$\|A_\rho v_i\|^2$ is at most the squared Frobenius norm.
Thus $\mu\ll B K^{-26/5}\ll K^{-6/5}$, completing (3).
The same substitution improves the earlier sparse amplitude
and low-degree contribution bounds to $O(M K^{-6/5})$ and
$O(D K^{-6/5})$ respectively.

## 7. Numerical and formal checks

The [calculation](checks/even_ratios.py) uses the
[same matrices and primitive sample](CONSTANT_DIRECTION.md#6-exact-degrees-in-the-small-boxes)
as before. The [archive](checks/even_ratios.csv) includes
the previous factor of $256$ in squared quantities. The
tables below give those archive values in units of $10^{-6}$.
The diagonal here is the sum over all **right** modes.

| $K$ | $n$ | $\mathcal C$ | $\mu$ | Signed nontrivial sum | Sum of $\lvert H(\psi)\rvert$ for $\psi\ne1$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 128 | 210.798 | 131.024 | 79.774 | 2305.525 |
| 5 | 315 | 103.638 | 73.293 | 30.345 | 789.920 |
| 6 | 648 | 59.213 | 27.164 | 32.049 | 206.341 |
| 7 | 1205 | 20.946 | 14.529 | 6.417 | 71.301 |

At $K=7$ the signed sum is about $9.00\%$ of the absolute
sum. The absolute value in the last column is taken **after**
grouping by ratio. The fraction varies from $3.46\%$ to
$15.53\%$ in these samples. There is no clear trend.

For (9b) use $L=\lceil n/K\rceil$, corresponding to
$\epsilon=1/5$ in (8). Enumerate every generator.

| $K$ | Generators | $L$ | Mean $Q_L$ | Minimum $Q_L$ | Sum of modal minima |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 64 | 32 | 621.937 | 342.712 | 323.803 |
| 5 | 144 | 63 | 397.597 | 289.913 | 235.476 |
| 6 | 216 | 108 | 194.645 | 166.794 | 150.034 |
| 7 | 960 | 173 | 107.816 | 97.440 | 88.602 |

The best single ordering at $K=7$ uses only 172 positive
powers and their conjugates but gives $4.65\mathcal C$.
The sum of individually optimized bounds is $4.23\mathcal C$.
In particular the absolute error tending to zero in (9b)
does not give a relative approximation when $\mathcal C$
itself is small.

The archive also records $D(\theta)$ averaged over generators,
the largest centered prefix error, and the maximum absolute
centered error over all intervals of length $\lfloor n/2\rfloor$
for the first ordering, in mean and at worst. The first
ordering uses the first primitive root located by
[powers](checks/scalar_ratios.py). For the triangular bounds
the code uses the real parts of the Fourier coefficients.
The [tests](checks/test_even_ratios.py) compare them with
the direct nonnegative expression (9a), reconstruct the
unfolded inner products by an independent SVD, enumerate
all intervals for small groups, check the generator average
by element order, test the point mass and exhaust the
singleton cases over $\mathbb F_5$ for two pairs of slopes.

[MixedEvenRatios.lean](BitstringSieve/MixedEvenRatios.lean)
checks the finite exchange and cross estimate, forced
dilation ratio, autocorrelation expansion, geometric series,
removal of the identity, simultaneous triangle inequality,
averaging of costs, the interval square and its lower bound,
the point mass and exponent arithmetic. The trace estimates,
stratification, lattice argument, generator distribution
and asymptotic deductions are outside Lean. From this
directory run

```text
python -B checks/even_ratios.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. The next arithmetic estimate

I would pursue the square in (9a) **before** expanding it
into ratios. Indeed
$$
 Q_{i,L}(\theta)=\frac{n}{L^2}
       \sum_{\chi\in\widehat{\mathbb F_p^\times}}
       \left\|\sum_{j=0}^{L-1}r_{i,\chi\theta^j}\right\|^2
$$
by expanding pairs of indices. There is also a version
without choosing eigenvectors. Take a single vector
$z(\rho)=A_\rho\mathbf1$, whose square is even and has the
same value $\mathcal C$ at one. Its mean is $O(K^{-6/5})$
by the Frobenius estimate. The individual ratios can
change, but (9a) and (9b) apply unchanged to this family.
Writing $\widehat A_\chi=\mathbb E_\rho\overline{\chi(\rho)}A_\rho$,
the precise test at $L=\lceil n/K\rceil$ becomes
$$
 \boxed{\min_{\theta\ {\rm generator}}
       \sum_\chi\left\|\sum_{j=0}^{L-1}
            \widehat A_{\chi\theta^j}\mathbf1\right\|^2
                           =o(L^2/n).}                         \tag{16}
$$
More precisely, if $W_L$ denotes the minimum on the left,
(9b) for this single vector gives
$$
      0\le \frac{n}{L^2} W_L-\mathcal C
                        \ll K^{-1/5}\log K .                  \tag{17}
$$
Thus even an upper bound obtained from **one** choice of
$\theta$ in (16) suffices. A separate numerical test compares
the shifted coefficient square with (9a) for the constant
vector at $K=4$, using all 64 generators. The shift in the
full character index is twice the index in the even group.

This formulation keeps the denominator sum of squares and
the primitive-vector sum inside it. The diagonal is already
$O(LK^{-6/5})=o(L^2/n)$. Cauchy alone would give
$O(L^2 K^{-6/5})$ for the whole expression. The missing
step is cancellation across shifts of the character in
that square. The fixed-gap problem for this component,
the other parts of the [triangular square](FIXED_TRIANGLES.md)
and the prime-tuple conjecture remain open.

The [denominator twist calculation](DENOMINATOR_TWISTS.md)
introduces a second character at fixed denominator product.
It estimates intervals in each column and removes both
trivial-character contributions from the test in (16).
