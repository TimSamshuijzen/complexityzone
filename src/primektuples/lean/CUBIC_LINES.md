# Input collisions on the two cubic lines

The [two cubic character lines](DENOMINATOR_TWISTS.md#8-the-next-correlation)
complete one denominator within a square class and keep
the other in its original short interval. I study their
common nonnegative value at gap two. The argument below
removes **all additional coincidences of Kloosterman
inputs** in the expanded square, including simultaneous
ones. For fixed rational matrices we can even forbid up to
$K^{4/5-\epsilon}$ ratios between each pair of slots across
the two copies. The two forced double inputs from the two
common cells stay in the sum.

The key estimate costs $K^{-1+o(1)}$ for the signed
contribution with a match between the two copies after
cleaning up each copy. It holds even with the remaining
denominator prescribed. Completing the first denominator
makes every input a quadratic polynomial. An estimate for
products of these traces controls the sums with a grid
cell fixed. An integer divisor count then controls how
many such sums can have a given input value.

This leaves a precise correlation with **30 distinct
field values**. It is still necessary to bound that
correlation. In particular removing coincidences on the
two lines does not remove the two lines themselves.
The analytic estimates below are for review.

## 1. The completed denominator

Use the [previous definitions](DENOMINATOR_TWISTS.md#1-extending-the-squared-amplitude).
Here $N=K^2$, $p\asymp K^4$ is prime,
$I=[K,2K)\cap\mathbb Z$, $G=\mathbb F_p^\times$ and
$c=g/1080$ for fixed positive $g$. Take uniform ordered
pairs
$$
 \mathcal P=\{(d,e):N<d,e\le 2N,\ (d,e)=(de,1080p)=1\}.
$$
The primitive vectors $b=(m,n)$ form an arbitrary subset
$\mathcal B$ of $1\le m\le C N$, $|n|\le C N$.
Write $s=s(b),t=t(b),r=r(b)$ for the scalar forms
$T_1,T_2,S_2$ of the two triangular matrices, pairwise
independent over the field. They may depend on $p$.
The sample uses $2m,5n,m+7n$.

Let $\sigma$ be a uniform sign, and given $d,e$ take
$\tau$ uniform on the coset $(e/d)G_{\rm sq}$, where
$G_{\rm sq}=\{a^2:a\in G\}$. In other words
$\tau=e/(a^2d)$ for uniform $a\in G$. Set
$$
 u=-\sigma c\tau^2/e^3,\quad v=\sigma c\tau/e^3,\quad
 L_\tau(x,y)=\tau y-\tau^2 x,\quad \gamma=2\sigma c/e^3 .
$$
Thus $2(ux+vy)=\gamma L_\tau(x,y)$. We write $\mathbb E$
for the mean over the pairs, sign and coset. The
[sign folding and reciprocal symmetry](DENOMINATOR_TWISTS.md#2-two-uniform-means)
give exactly
$$
 \mathcal D=\sum_\psi H(\psi,\psi^3)
           =\sum_\psi H(\psi,\psi^{-3})=\mathbb E|Z(u,v)|^2.    \tag{1}
$$
This is a sum over all even gap ratios. The auxiliary
variable $\tau$ is the only one needed for the cancellation
in Sections 2–5. There we fix $d,e,\sigma$ and use
$\mathbb E_\tau$.

All amplitudes are zero when $L_\tau$ is noninjective or
has a zero on $I^2$. There are $O(K^2)$ such values of
$\tau$, by taking ratios of coordinate differences or of
coordinates. The coset mean still has denominator $(p-1)/2$.

### 1.1. The two copies of a shape

Write
$$
 f(z)=p^{-1/2}\sum_{h\in G}\exp(2\pi i(h+z/h)/p),\qquad
 H_R(j)=\prod_{z\in R} f(\gamma j L_\tau(z)).
$$
A shape $X=(x,X_1,X_2,y,Y_1,Y_2)$ has distinct row and
distinct column triples from $I$. It represents
$$
 R=\{x,X_1\}\times\{y,Y_1\},\qquad
 Q=\{x,X_2\}\times\{y,Y_2\}.
$$
This parametrizes ordered rectangles sharing exactly
one cell, without a multiplicity. On an admissible grid
put
$$
 w(b,X)=\mathbf1_{str(s-t)(s-r)\ne0}
               H_R(s)H_R(t)H_Q(s)H_Q(r),\qquad
 Z_0=K^{-8}\sum_{b,X}w(b,X).
$$
The actual $Z$ is $Z_0$ minus the complete partner mean.
That mean uses $r'$ uniform in $\mathbb F_p$ in place
of $r$, including the two exclusions $r'=0,s$.

Each active term has the following **15 labelled slots**.
Use the seven cells of $R\cup Q$ with form $s$, the four
of $R$ with form $t$ and the four of $Q$ with form $r$.
The slot $(s,(x,y))$ occurs twice in the product of 16
traces. For a slot $i$ write $\xi_i(b,X)$ for its value
$\gamma j L_\tau(z)$. A term is clean if its 15 slot
values are all distinct. Write $w_c$ for $w$ restricted
to clean terms, and $Z_c=K^{-8}\sum w_c$. In particular
if $r=t$ on a vector, every active term on it is removed.
Define
$$
 \mathcal R(\tau)=K^{-16}\sum_{b,X,b',X'} w_c(b,X)w_c(b',X')
            \mathbf1_{\{\xi_i(b,X)\}_i\cap
                         \{\xi_j(b',X')\}_j=\varnothing}.
$$
Our reduction is
$$
 \boxed{\begin{aligned}
 \left|\mathbb E_\tau (Z_c^2-\mathcal R)\right|
                    &\ll K^{-1+o(1)},\\
 \mathcal D &=\mathbb E\mathcal R+O(K^{-3/5}).
 \end{aligned}}                                               \tag{2}
$$
The first line is uniform in the fixed denominator pair
and sign. The second uses the earlier complete moment to
bound the cost of restoring the centered amplitude. The
first line estimates a **signed sum**. The quantity
$\mathcal R$ need not be nonnegative.

## 2. A trace estimate for quadratic inputs

For a fixed $b$ all arguments have the form
$$
             P(\tau)=\gamma j(\tau y-\tau^2 x)
                       =A\tau(\tau-B),\qquad A B\ne0 .
$$
In a product of at most 32 normalized traces of these
polynomials, assume one polynomial occurs exactly once.
Then
$$
 \left|\mathbb E_\tau\mathbf1_{\rm admissible}
                       \prod_i f(P_i(\tau))\right|\ll p^{-1/2}. \tag{3}
$$
The singleton condition here is on **polynomials**, prior
to evaluating them at a particular $\tau$.

Here are the geometric details. Work first on the common
open excluding roots and infinity. The rank-two Kloosterman
sheaf has geometric group $\mathrm{SL}_2$ and trivial
projective automorphism group by
[Fouvry, Kowalski and Michel, Section 3.2](https://arxiv.org/pdf/1405.2293#page=17).
At zero tame inertia acts by one nontrivial unipotent
block, and the breaks at infinity are $1/2$, as recorded
in [Ebadi, Theorem 2.1](https://arxiv.org/pdf/2610.04099v2#page=10).
Pullback by each separable quadratic preserves the connected
geometric group. Indeed after removing branch values the
cover is finite étale, so the fundamental group maps to a
finite-index subgroup. Passing to further punctured opens
preserves the monodromy image.

For two distinct polynomials there are two cases.

* Different $B$ give different nonzero simple roots. At
  one of them the corresponding pullback is projectively
  ramified while the other is lisse. This precludes an
  isomorphism up to a rank-one twist.
* For equal $B$ both are pullbacks along the same map
  $\tau\mapsto\tau(\tau-B)$ of two distinct scalar
  translates. The translates have product geometric group
  by the same independence criterion, and the product is
  connected. The finite-index observation preserves this
  product on pullback.

Thus distinct polynomials have product geometric group
by the [Goursat–Kolchin–Ribet criterion, Lemma 2.4](https://arxiv.org/pdf/1405.2293#page=10).
The factors are self-dual geometrically. A singleton gives
a standard representation in one independent factor, so
the product has no geometric invariant. The same remains
true with a quadratic character twist in $\tau$, since
restriction to its kernel preserves the connected product.
All ranks and conductors are bounded, by the fixed tensor
length, bounded degree and the local data above. The trace
formula and the Riemann hypothesis over finite fields give
$O(\sqrt p)$ for both complete sums. These two sums give
the coset sum. The bounded number of removed points and
the $O(K^2)=O(\sqrt p)$ inadmissible parameters fit the
same error by boundedness. This proves (3).

## 3. Fixing one or more cell positions

Fix any nonempty list of slots on one side. Prescribing
their physical cells prescribes $h$ distinct row and
column coordinates of the shape, with $2\le h\le6$.
Denote an assignment of these coordinates by $z$ and put
$$
 A_{b,z}=K^{-4}\sum_{X\ {\rm extending}\ z} w(b,X).
$$
Here no cleanliness restriction is imposed. We claim
$$
       \boxed{\mathbb E_\tau\sum_{b,z}|A_{b,z}|^2
                         \ll K^4(K^{-2}+K^{2-h})\ll K^4.}      \tag{4}
$$
To see this, call an active $b$ exceptional if the ratio
of two different forms equals $i/j$ for some $i,j\in I$
in the field. There are $O(K^2)$ such $b$. Each ratio
determines a field direction by independence and there
are [boundedly many primitive lifts](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
This also covers ratios equal to one. For example, in
the sample at $K=4$ and $b=(1,2)$ the slopes $10,15$
satisfy $10\cdot6=15\cdot4$.

Outside these directions, polynomials from different
forms cannot be equal, by comparing the quadratic
coefficients. At the same form equality would force
both cell coordinates to agree. For $X\ne X'$ either
$R\ne R'$ or $Q\ne Q'$. The first case provides a
singleton with form $t$ in the symmetric difference,
and the second gives one with form $r$. The ordered pair
of rectangles determines the shape, so these exhaust the
possibilities.

After expanding the square in (4), for each ordinary
vector there are $O(K^6)$ diagonal pairs and
$O(K^{12-h})$ pairs with the fixed coordinates agreeing.
Equation (3) bounds the result per vector by
$$
               \ll K^{-8}(K^6+K^{12-h}K^{-2}).
$$
For each exceptional vector boundedness alone gives
$O(K^{4-h})$. There are $O(K^4)$ vectors in all. This
proves (4). In particular the saving on the off-diagonal
only needs a singleton somewhere in the two products.

## 4. Counting the ways to obtain a specified input

Fix an admissible $\tau$, a nonzero form $j(b)$ and
$\xi\in G$. Uniformly in the coefficients of the form,
$$
 \boxed{\#\{(b,x,y):\gamma j(b)L_\tau(x,y)=\xi\}
                                      \ll K^{3+o(1)}.}         \tag{5}
$$
This step needs no primality of the entries of the matrices.
We explain the height dependence because a general form
need not take values in a short ordinary interval.

For any nonzero field coefficient pair there is a proportional
primitive integer pair of height $O(\sqrt p)=O(N)$. For a
ratio $r$ use two of the $\lceil\sqrt p\rceil+1$ multiples
of $r$ starting at zero whose representatives belong to
the same one of $\lceil\sqrt p\rceil$ equal subintervals
of $[0,p)$. Their difference has the required size in both
coordinates. Divide out the gcd, a unit modulo $p$. A zero
component can be treated directly.

Apply this twice. After absorbing units in the right side,
our equation becomes
$$
              (A m+B n)(D x+E y)\equiv c_0\pmod p,\qquad
              c_0\ne0,
$$
with $(A,B)$ primitive of height $H\ll N$ and $|D|,|E|\ll N$. The integer product has absolute value
$O(HN^2 K)$, giving $O(HK)$ possible nonzero lifts as
$p\asymp N^2$. Each lift has $K^{o(1)}$ signed divisor
pairs by the elementary divisor bound used in the
[product count](DENOMINATOR_TWISTS.md#2-two-uniform-means).
For each pair the first factor has $O(1+N/H)$ lattice
solutions in the vector box, since consecutive solutions
differ by $(B,-A)$. The second factor fixes $(x,y)$ uniquely
by grid injectivity. This proves (5) since
$HK(1+N/H)\ll KN=K^3$.

The same bound holds for a **whole tuple** of input
values in the selected slots of Section 3, counting
assignments $(b,z)$. Indeed one slot already bounds the
number of choices of $b$ and its cell as in (5). For that
$b$ each other specified value determines its physical
cell or is impossible. We only need active vectors here.
The tuple may repeat a slot.

## 5. All cross matches, with their overlaps

For any nonempty list $J$ of slots on one side write
$$
 V_J(\boldsymbol\xi)=
    K^{-8}\sum_{b,X:\ \xi_J(b,X)=\boldsymbol\xi}w(b,X).
$$
Take the vector to be zero at inadmissible parameters.
First sum over the free coordinates of $X$. This gives
$K^{-4}$ times the sum of the $A_{b,z}$ for the indicated
tuple. By Cauchy in each fibre, (5) and (4),
$$
 \mathbb E_\tau\sum_{\boldsymbol\xi}|V_J(\boldsymbol\xi)|^2
       \ll K^{-8}K^{3+o(1)}
                \mathbb E_\tau\sum_{b,z}|A_{b,z}|^2
       \ll K^{-1+o(1)}.                                       \tag{6}
$$
It is important that the completion in (4) came after
fixing **cells**. Fixing the field values first would
impose additional equations on $\tau$.

### 5.1. Collisions within one copy

For fixed $X$ on an admissible grid, equality of slots
of the same form at different cells is impossible.
Equality of two slots from different forms is a nontrivial
linear condition on $b$ because the two forms are
independent and the labels are nonzero. Hence there are
$O(1)$ primitive vectors per pair of slots per shape.
Even using absolute weights the discarded mass is
$$
            K^{-8}\sum_{b,X}|w(b,X)-w_c(b,X)|
                          \ll K^{-8} K^6=K^{-2}.                \tag{7}
$$
This is stronger than the count of exceptional vectors
in Section 3, which concerned identities possible
somewhere on the grid as the shape varied.
Replacing $w$ by $w_c$ in $V_J$ changes its $\ell^1$
norm by at most this amount, and in fact the $\ell^1$
norm of the difference has this bound. Its $\ell^2$
norm is at most as large. Thus (6) holds also for the
clean version $V_{J,c}$.

### 5.2. Collisions between the two copies

Prescribe any nonempty collection of equalities
$\xi_{i_l}(b,X)=\xi_{j_l}(b',X')$. Use all the left
indices as a list $J$ and the corresponding right ones
in the same order as $J'$. The signed sum with these
simultaneous conditions is exactly
$$
 \mathbb E_\tau\sum_{\boldsymbol\xi}
              V_{J,c}(\boldsymbol\xi)V_{J',c}(\boldsymbol\xi).
$$
It is $O(K^{-1+o(1)})$ in absolute value by (6) and
Cauchy. Inclusion-exclusion over the fixed $15^2$ possible
slot comparisons proves the first assertion of (2).
No small constant is implied. In particular a pair matching
twice must not simply be counted twice in the union.

For one fixed comparison there is also a useful extension.
The same proof permits $\xi_j'=\pi(\xi_i)$ for any
permutation of $G$, even one depending on $\tau$, because
it only permutes one of the vectors in (6). Consequently
for any fixed pair of slots one can discard a union of
$K^{1-\epsilon}$ prescribed **ratios** of their field
values at cost $o(1)$. The ratio conditions for that
single comparison are disjoint. This assertion makes no
claim about inclusion-exclusion with a growing number of
overlapping tests on different slots.

## 6. The cost of the partner mean

We verify a uniform bound without assuming that the
completed denominator still lies in the short interval.
For a grid cell $z$ on an admissible grid put
$$
 C_b(z)=K^{-2}\mathbf1_{st(s-t)\ne0}
               \sum_{R\ni z}H_R(s)H_R(t),\qquad
 h_Q=\mathbb E_{r'\in\mathbb F_p}
                    \mathbf1_{r'\ne0,s} H_Q(r').
$$
Here $r'$ ranges independently of the actual $r$.
On inadmissible grids use zero. Distinct nonzero labels
give $|h_Q|\ll p^{-1/2}\ll K^{-2}$ by the usual
[singleton estimate for scalar translates](https://arxiv.org/pdf/1405.2293#page=17).
The two deletions cost $O(1/p)$.

The same argument as Section 3 with just $s,t$ gives
$$
          \mathbb E_\tau\sum_{b,z}|C_b(z)|^2\ll K^4.           \tag{8}
$$
In detail, for one ordinary vector there are $O(K^4)$
diagonal rectangle pairs with a marked common cell and
$O(K^6)$ pairs in all. Distinct rectangles have a
singleton with form $t$. Thus the cost per ordinary vector
is $O(K^{-4}(K^4+K^6 K^{-2}))=O(1)$. For each of the
$O(K^2)$ exceptional vectors use $O(K^2)$ instead.

Let $M_b$ be the partner mean for one vector in the
$K^{-4}$ shape normalization, so that
$Z_0-Z=K^{-4}\sum_b M_b$. If each rectangle pair is
weighted by its number of common cells, the expression is
$$
         \sum_z C_b(z)\left(K^{-2}\sum_{Q\ni z}H_Q(s)h_Q\right).
$$
The vector in parentheses has entries $O(K^{-2})$ and
norm $O(K^{-1})$. To restore exactly one common cell,
the $O(K^5)$ pairs sharing at least two cells cost
$O(K^{-4}K^5K^{-2})=O(K^{-1})$ including multiplicities.
Hence $|M_b|\ll K^{-1}(1+\|C_b\|_2)$. Cauchy over the
$O(K^4)$ primitive vectors, (7) and (8) prove
$$
       \mathbb E_\tau |Z-Z_0|^2\ll K^{-2},\qquad
       \mathbb E_\tau |Z-Z_c|^2\ll K^{-2}.                     \tag{9}
$$

To quantify the resulting square error, first note the
crude bound
$$
                   \mathcal D\ll K^{4/5}.                      \tag{10}
$$
Indeed, the map $(e,\tau)\mapsto(u,v)$ at a fixed sign
has at most three preimages. The ratio $v/u$ determines
$\tau$ and one coordinate fixes $e^3$, with $e$ in an
interval shorter than $p$. For each $e$ there are
$O(N)$ choices of $d$. Thus the law has mass
$O(N/(|\mathcal P|p))$ per input pair, at most
$O(K^2)$ times uniform mass. Use the
[complete mean (1)](DENOMINATOR_TWISTS.md#1-extending-the-squared-amplitude)
to obtain (10). By Cauchy and (9),
$$
 |\mathbb E Z^2-\mathbb E Z_c^2|
          \ll K^{-1}\mathcal D^{1/2}+K^{-2}\ll K^{-3/5}.
$$
Together with (6)–(7) and inclusion-exclusion this proves
(2). Even without (10), (9) gives an $O(K^{-1})$
difference of root mean squares. Thus the equivalence
$\mathcal D=o(1)\Longleftrightarrow\mathbb E\mathcal R=o(1)$
uses only the uniform estimates and does not require the
earlier improved complete moment.

## 7. A growing set of forbidden ratios at all slots

The same approach gives a stronger reduction. For each
of the $15^2$ comparisons between the copies fix a set
$\Omega_{ij}\subset G$ containing $1$, of size at most
$M$. The sets may differ and may depend on the sampled
parameter and denominator pair. Let $\mathcal R_\Omega$
be the sum defining $\mathcal R$ with the stronger test
$$
          \xi_j(b',X')/\xi_i(b,X)\notin\Omega_{ij}
                             \qquad\text{for every }i,j .
$$
Only active clean terms need to be tested.

**Theorem.** For any fixed $\epsilon>0$ the replacement
of $\mathcal R$ by $\mathcal R_\Omega$ in the vanishing
criterion is valid in the following ranges.
$$
 \boxed{\begin{array}{ll}
 M\le K^{3/5-\epsilon} &\text{for arbitrary allowed matrices},\\
 M\le K^{4/5-\epsilon} &\text{for fixed rational matrices}.
 \end{array}}                                                 \tag{11}
$$
In both cases
$\mathbb E_\tau(Z_c^2-\mathcal R_\Omega)=o(1)$ uniformly.
For the prescribed numerical pair one may, for example,
remove **every** cross-copy ratio represented by a nonzero
fraction of height at most $K^{2/5-\epsilon}$ at once.
There are $O(K^{4/5-2\epsilon})$ such fractions. The test
within a copy still excludes exact coincidences only.

### 7.1. Energy by number of coordinates

Select distinct slots $J$ on one side and keep the number
$h$ of their row and column coordinates. Replace $w$ by
$w_c$ in (4). The same bound holds. Indeed the change of
$A_{b,z}$ has $\ell^1(b,z)$ norm $O(K^2)$ by (7), since
each shape determines its assignment exactly once.
Its maximum is $O(K^{2-h})$ from the number of free
coordinates. The resulting squared norm is $O(K^{4-h})$,
within (4).

Suppose that on some class of tuples the number of
assignments $(b,z)$ for a given tuple is $O(K^{m+o(1)})$.
By the same argument as (6), the restricted energy satisfies
$$
 \mathbb E_\tau\sum_{\boldsymbol\xi\ {\rm in\ class}}
          |V_{J,c}(\boldsymbol\xi)|^2
       \ll K^{-d+o(1)},\qquad d=\min(6,h+2)-m.                 \tag{12}
$$
The general choice $m=3$ gives $d=\min(3,h-1)$.
A second quantity we need is an exponent $l$ such that
if each slot is allowed at most $M$ values, the number of
realizable tuples in the class is $O(M^l)$. We next give
two ways of counting them.

### 7.2. The graph of the selected slots

Draw a bipartite graph on the $h$ row and column coordinates,
with an edge for every selected slot, marked by its form
$s,t$ or $r$. Parallel edges are allowed. The value on
edge $i$ is $j_i(b)$ times a difference of two vertex
variables, since
$\gamma L_\tau(x,y)=\gamma\tau y-\gamma\tau^2 x$.
Thus on every cycle the alternating sum of
$\xi_i/j_i(b)$ vanishes. This includes cycles of length
two. If $a_s,a_t,a_r$ are the alternating sums of the
actual values separately for each form in a cycle, then
$$
            a_s t r + a_t s r + a_r s t=0.                    \tag{13}
$$

* If one cycle has some $a_j\ne0$, its equation (13)
  is a nonzero homogeneous quadratic in $b$. Indeed the
  products $tr,sr,st$ are linearly independent by
  evaluating on the three distinct kernels. It fixes at
  most two field directions, so $m=0$ by primitivity and
  cell injectivity. Here we may take $l=h$.
* Otherwise the values themselves have alternating sum
  zero on each cycle. They are determined by the values
  on a spanning forest, so $l=h-1$ suffices. This includes
  a graph without cycles. Use $m=3$ in general.

Here is a short interpolation proof of $l=h$ in the first
case, valid in fact for either class. Absorb the nonzero
form $s$ into all vertex variables and subtract a common
origin. Every output is a polynomial of degree at most two
in the remaining $h-1$ variables and $t/s$, since
$r/s=\alpha+\beta t/s$ for constants $\alpha,\beta$.
For any prescribed sets of at most $M$ values per slot,
the product of the univariate Lagrange indicators singles
out any one tuple on this product of sets. Pull these
polynomials back to the $h$ parameters. Those for the
realizable tuples are linearly independent, by evaluation
at one preimage per tuple. They have total degree at most
$2|J|(M-1)$, giving dimension $O(M^h)$ as claimed.

In the first case $d=\min(6,h+2)\ge l$ since $h\le6$.
In the second $d/l\ge3/5$, with the smallest guaranteed
ratio at $h=6$. This proves the needed comparison of
exponents for general matrices.

### 7.3. Extra saving for fixed rational matrices

In the second case of Section 7.2 we can often use $m=2$
instead. After clearing constant denominators the forms
have bounded integer coefficients. The proof of (5) with
$H=O(1)$ shows that **one specified input permits only
$K^{1+o(1)}$ possible values of its form**, before counting
lifts to $b$. If the selected edges use two different forms,
their values determine $b$ in the field by independence,
hence in the box for large $K$. This gives $m=2$.

If the graph uses one form and has two adjacent edges,
subtract their inputs. The result is a fixed nonzero
field multiple of the product of the form and one coordinate
difference. The inputs differ by cleanliness. After clearing
fixed denominators this integer product has size
$O(NK)<p$ for large $K$. There are boundedly many integer
lifts and $K^{o(1)}$ possible values of the form by the
divisor bound. Each value costs $O(N)$ vector lifts, so
again $m=2$. There are no parallel edges of one form.

In these cases $d=\min(4,h)$ and $l=h-1$, giving
$d/l\ge4/5$. In the remaining one-form case every edge
is disjoint from the others. Take $l=h/2$ and $m=3$,
so $d=\min(3,h-1)\ge l$. This proves the second comparison
of exponents.

### 7.4. Simultaneous restrictions

Expand the union over **slot pairs**, leaving the ratio
sets intact. The number of terms is independent of $M$.
For each nonempty intersection take the distinct participating
slots on either side, and split each side into the classes
of Section 7.2. Write $d,l$ and $d',l'$ for the resulting
exponents. For a fixed left tuple each right slot has at
most $M$ possibilities by any one incident comparison.
Thus the zero-one matrix of permitted hits has row sums
$O(M^{l'})$ and column sums $O(M^l)$ on the two classes.
By Cauchy over its nonzero entries, its bilinear form
on the two tuple vectors has absolute value at most
$$
           O(M^{(l+l')/2})\|V_{J,c}\|_2\|V_{J',c}\|_2
$$
with the norms restricted to the classes. Average and
use (12) on both sides. The cost is
$$
               \ll M^{(l+l')/2}K^{-(d+d')/2+o(1)}.
$$
In (11) this is $O(K^{-\epsilon+o(1)})$ since $l,l'\ge1$.
This proves the theorem, including for changing ratio sets.
The gain would be lost by expanding separately in one
ratio choice for each comparison.

## 8. Numerical and formal checks

The [calculation](checks/cubic_lines.py) uses the constant
vector, the [earlier matrices and primitive sample](CONSTANT_DIRECTION.md#6-exact-degrees-in-the-small-boxes),
and the same factor $256$ in squared quantities. The
[cubic line archive](checks/cubic_lines.csv) sums the
characters on each line and independently completes the
first denominator within its square class, including both
signs. The two lines agree. The table gives archive values
in units of $10^{-6}$ apart from $K$.

| $K$ | Original fixed value | Cubic line $\mathcal D$ | Nontrivial signed sum on one line | Absolute sum off the origin |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 210.798 | 167.228 | 24.639 | 228.302 |
| 5 | 103.638 | 67.113 | −3.541 | 81.160 |
| 6 | 59.213 | 26.908 | 0.647 | 12.398 |

The signed nontrivial column is $\mathcal D-H(1,1)$.
The absolute sum takes absolute values after grouping by
joint character pair. The archive also gives the minimum,
mean and maximum of the earlier triangular majorant for
each line over every generator. At $K=6$ its mean is
$157.994$ in these units against $\mathcal D=26.908$.
The asymptotic error in that comparison is absolute.

At $K=4$ the [second calculation](checks/cubic_collisions.csv)
enumerates all $3\cdot576=1728$ vector and shape choices
per parameter before the exclusions. It forms the exact
union of cross matches by bit sets. The sign and square
class weights retain the inadmissible fraction as zeros.
Here are the results in the same units of $10^{-6}$.

| Quantity | Value |
| --- | ---: |
| Uncentered $\mathbb E Z_0^2$ | 169.449642 |
| $\mathbb E(Z_0-Z_c)^2$ | 86.302161 |
| Internally clean $\mathbb E Z_c^2$ | 82.477952 |
| Clean pairs matching at the two common $s$ slots | 101.090817 |
| Clean pairs with any cross match | 82.506410 |
| Remaining $\mathbb E\mathcal R$ | −0.028459 |
| Remaining after forbidding all cross ratios of height at most two | 0.000268 |

The last row excludes $\pm1,\pm2,\pm1/2$ at every
comparison. The internal squared difference is not an
additive part of the uncentered square because there is
also a cross term. In contrast, the union of cross matches
and its complement add to the clean square. A single
comparison can exceed the union in a signed sum.
These small samples cannot establish decay of the last
two rows, and they show that the contribution removed by
(2) can be large at small sizes.

The [tests](checks/test_cubic_lines.py) compare the
completion weights with direct denominator enumeration,
the 15-slot products with the earlier rectangle matrix,
and the bit sets with literal set intersections. They
include the exceptional $(1,2)$ example, a comparison of
the two cubic slopes and the triangular weights, the
cycle equation over a small field, and all $2^{15}-1$
nonempty slot selections in the exponent comparison.

[MixedCubicLines.lean](BitstringSieve/MixedCubicLines.lean)
checks the quadratic input formula, common-root identity,
forced direction, height balance, anchored expansion and
cost inequality, grouping and bounding tuple energies,
inclusion-exclusion, square error, the incidence matrix
inequality, clearing the cycle denominators and exponent
arithmetic. The monodromy and trace input, counting bounds,
interpolation argument and asymptotic conclusions are
outside Lean. From this directory run

```text
python -B checks/cubic_lines.py
python -B checks/cubic_lines.py --collisions
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 9. The next correlation

For the fixed matrices I would now take $\Omega_{ij}$ to
contain all fractions of height at most $K^{1/3}$.
This fits (11). The remaining contribution is a signed
sum of 32 traces at 30 distinct values, with no small
rational ratio across the copies. Within a copy the two
occurrences of its common $s$ slot are still intentional.

There is a second way to see the issue from (6). Fix a
single slot and write $v_\xi=V_{J,c}(\xi)$ for its
signed weight. With the convention that $v_\xi=0$ on
inadmissible grids, let
$$
          C(a)=\mathbb E_\tau\sum_{\xi\in G} v_\xi v_{a\xi}.
$$
Then
$$
 \sum_{a\in G}C(a)=\mathbb E_\tau Z_c^2,\qquad
 |C(a)|\le C(1)\ll K^{-1+o(1)},\qquad
 \sum_{a\in G}\chi(a)C(a)
       =\mathbb E_\tau\left|\sum_\xi \chi(\xi)v_\xi\right|^2
       \ge0 .
$$
The first equality asks for the trivial multiplicative
frequency of this correlation. The reduction also applies
to the original triangular test in mean over generators.
Indeed, for $L=\lceil (p-1)/(2K)\rceil$ take
$D_{\pm3}(\theta)$ as in the
[denominator calculation](DENOMINATOR_TWISTS.md#8-the-next-correlation).
For the height cutoff $K^{1/3}$ above, Section 7 gives
error $K^{-2/15+o(1)}$ by taking $M=O(K^{2/3})$.
By (9)–(10) and the nonnegative excess of the triangular
bound over $\mathcal D$,
$$
   \mathbb E_\theta
       \left|D_{\pm3}(\theta)-\mathbb E\mathcal R_\Omega\right|
      \ll K^{-1/5}\log(2K)+K^{-3/5}+K^{-2/15+o(1)}=o(1).
$$
Thus it is the average of the remaining signed terms
that must be small. Pointwise control leaves too many
possible ratios. A specific next target is
cancellation in the sum of $C(a)$ over ratios of large
rational height, using the dependence of the quadratic
arguments on the still short denominator $e$. The two
cubic lines, the wider [mixed-character sum](DENOMINATOR_TWISTS.md#5-removing-both-trivial-characters-from-the-short-test)
and the prime-tuple conjecture remain open.

The [common-cell calculation](COMMON_HEIGHTS.md) uses the
average over $e$ to reach rational heights just beyond $K$
at the nine comparisons between common cells. It also
gives a [simultaneous cutoff](COMMON_HEIGHTS.md#6-simultaneous-tests-at-all-slots)
for the remaining comparisons.
