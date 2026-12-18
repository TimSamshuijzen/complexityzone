# Relative character phases at shift two

The [common-denominator calculation](JOINT_SPECTRUM.md) left
two problems. The square-root estimates required complete sums
over reduced numerators, while the remaining integration region
could cut through such a sum. Also, the sizes of the individual
character coefficients allowed both vectors to saturate the
large sieve simultaneously.

Here we keep the complete sums for the **whole count** and
prove cancellation for families of character pairs. The
cancellation can occur even when the two characters and their
quotient all have conductor $d$. It uses how the shift phase
changes under multiplication of the numerator by a unit.

The resulting expression for $\Delta(G_H)$ is given in Section 5.
The upper bound $.094$ for the remaining sum is **open**.

The [subsequent sum over denominators](CROSS_MODULI.md)
removes the small-left part of (15) and reduces the small-right
part to a single principal projection on a restricted sample.

## 1. Phase estimate

Write $U_d=(\mathbb Z/d\mathbb Z)^\times$, $e(x)=\exp(2\pi i x)$.
On the character group of $U_d$ consider the matrix

$$
 A_d(\chi,\psi)=\frac{1}{\varphi(d)}
    \sum_{a\in U_d} e(2a/d)\chi(a)\overline{\psi(a)} .
 \tag{1}
$$

In the orthonormal character basis for normalized counting measure
this is the pairing for multiplication by $e(2a/d)$. Its full
operator norm equals one. A restriction below means replacing
entries outside the indicated set by zero. Write $c(\rho)$ for
the primitive conductor of a character on $U_d$.

Fix a divisor $b\mid d$, put $M=d/b$ and define

$$
 H_b=\ker(U_d\longrightarrow U_b),\qquad
 G=(b,M),\qquad R=\frac M G=\frac{d}{(d,b^2)} .
$$

For any two fixed nonzero integers $r,s$ and any character
$\xi$ on $U_d$, the restricted matrix satisfies

$$
 \boxed{\left\|A_d\,\mathbf1_{c(\chi^r\psi^s\bar\xi)\mid b}
                 \right\|_{\rm op}
 \ll_{r,s,\nu} d^\nu R^{-1/2}} \qquad(\nu>0). \tag{2}
$$

The product with the indicator is entrywise. For the untwisted
quotient there is a stronger estimate, including at prime powers,

$$
 \boxed{\left\|A_d\,\mathbf1_{c(\chi\bar\psi)\mid b}
                  \right\|_{\rm op}\le \frac{3}{|H_b|}
                   \ll_\nu d^\nu\,\frac b d .} \tag{3}
$$

Both estimates allow arbitrary further restrictions on each
input separately. In particular one may project both inputs
onto characters of conductor exactly $d$.

### Why the phase helps

Take $d=pq$ for distinct odd primes and $b=q$. Restrict
$\chi,\psi$ to inverse local characters at $p$ of order greater
than two. At $q$ take two disjoint sets of nonprincipal
characters of roughly equal size. Every $\chi,\psi,\chi\bar\psi$
in this rectangle is primitive modulo $d$, yet $\chi\psi$
is trivial at $p$. The norm on this rectangle is at most
$\sqrt p/(p-1)$. Indeed the $p$ sum in (1) is a nontrivial
Gauss sum and the matrix at $q$ is a submatrix of a unitary
matrix. The Chinese remainder theorem changes the local
frequencies by units, which leaves this argument unchanged.

For $p=5,q=43$ the rectangle has size $20$ by $21$. Taking
absolute values of all entries gives norm
$\sqrt{20\cdot21\cdot215}/168>1.78$, while retaining their
phases gives a bound below $.56$. The same construction saves
a power when $p$ grows as a power of $d$.

### Proof of (2) and (3)

Decompose the left and right vectors into orthogonal sums
according to their restrictions $\gamma,\delta$ to $H=H_b$.
For one block let $F_1,T_1$ be the corresponding functions
on $U_d$. Then

$$
 F_1(at)\overline{T_1(at)}
   =\rho(t) F_1(a)\overline{T_1(a)},\qquad
 \rho=\gamma\bar\delta,\quad t\in H .
$$

Change $a$ to $at$ and average over $t$. In this pairing the
unit multiplier in (1) can be replaced exactly by

$$
 \frac{Z(2a)}{|H|},\qquad Z(v)=\sum_{t\in H}\rho(t)e(vt/d).
 \tag{4}
$$

Consequently the block norm is bounded by the maximum absolute
value in (4).

Write $t=1+by$ for $y\bmod M$. After removing $e(v/d)$,
$Z(v)$ is a Fourier sum on the grid modulo $M$, with exactly
$|H|$ coefficients of magnitude one. In particular $|Z(v)|$
is periodic modulo $M$ and

$$
 \sum_{v\bmod M}|Z(v)|^2=M |H|.
$$

The magnitudes at $2at$ are equal as $t$ runs over $H$. There
are at least $|H|/(2G)$ distinct such frequencies modulo $M$.
Indeed a fiber requires $2b(y-y')=0\bmod M$ and thus has size
at most $(2b,M)\le2G$. This proves

$$
 |Z(2a)|^2\le2GM,\qquad
 |H|=\varphi(d)/\varphi(b)\ge\varphi(M).
 \tag{5}
$$

The map $U_d\to U_b$ is surjective by lifting on each prime
power. Equations (4) and (5) give the bound in (2) on one block.

The condition on the block indices is $\gamma^r\delta^s=\xi|_H$.
Each row meets at most $d^{o(1)}$ blocks, since any nonempty
fiber of the $s$-power map is a translate of its kernel. A
subgroup of the units on each prime power has at most two cyclic
factors, so this kernel has size at most $|s|^{2\omega(d)}$,
where $\omega(d)$ counts distinct prime factors. The same holds
for columns with $r$. Cauchy–Schwarz over the allowed block
pairs costs at most the geometric mean of these two degrees,
by orthogonality of the input pieces. This proves (2).

For (3) the restriction indices must coincide. In (4) we have
$\rho=1$. Remove the condition $(1+by,d)=1$ by inclusion-exclusion.
Only squarefree divisors $l\mid M$ with $(l,b)=1$ occur.
For each one the admissible $y$ form a single residue class
modulo $l$. Its geometric sum vanishes unless $M/l\mid 2a$,
and then has magnitude $M/l$. Since $(a,M)=1$, the only possible
values of $M/l$ are 1 and 2. This gives 3 in (3). There is at
most one block per row and column.

The factor $G$ in (5) matters. For $d=9,b=3$ the phase
$e(2t/9)$ on $t=1+3y$ is a constant times a character of $H$.
A suitable $\rho$ gives $|Z(2)|=|H|$. One cannot treat this
as the coprime case.

### Simultaneous restrictions

For a fixed relation the mask for conductor dividing $b$ is

$$
 \frac1{|H_b|}\sum_{t\in H_b}
      \bar\xi(t)\chi(t)^r\psi(t)^s .
$$

Applying it to **any** matrix averages left and right diagonal
unitary multipliers. Thus an additional such mask does not
increase the norm. The mask for conductor exactly $b$ follows
by Möbius inversion at a cost at most $\tau(b)$, the divisor
count. For a fixed finite list of relations we can therefore
split by every exact conductor simultaneously at total cost
$d^{o(1)}$. If any one of the conditions gives a power saving
in (2) or (3), it survives this split. In using Möbius inversion
on the saving condition itself, a smaller divisor can only
increase $R$ and $M$.

## 2. A complete numerator sum for the original count

Keep [the same boxes, transforms and normalization](JOINT_SPECTRUM.md#1-statements-and-conventions).
Thus $F(\alpha)$ counts $m_1=ab\ell sr$ with phase $e(\alpha m_1)$
and $T(\alpha)$ counts $t_1=pqjf$ with phase $e(\alpha t_1)$.
Only $s$ can be 1. In this part $b$ denotes the second prime
of the left product. Let $L=\log X$, $Q_*=\sqrt X$,
$\lambda\asymp L^2/X$ as before, and $N=m_1+2-t_1$.
Then $H_2=\lambda\sum_{m_1,t_1}\mathbf1_{N=0}$ with the original
multiplicities, and $\Delta(G_H)=H_2-M_H$.

We use a symmetric smooth version of the divisor switch behind
[Heath-Brown's delta method](https://mathdept.byu.edu/~baker/ValuesQuadForm.pdf#page=11).
We give the identity and the estimates needed here directly.

Take real even smooth functions $w,v$ supported in $[-2,2]$,
with $w$ zero near zero, $\int_0^\infty w(t)\,dt=1$ and
$v(0)=1$. Set

$$
 C_Q=Q_*^{-1}\sum_{l\ge1}w(l/Q_*),\qquad
 B(x,y)=w(x)v(y)-v(x)w(y).
$$

By Poisson summation $C_Q=1+O_A(Q_*^{-A})$ for each fixed $A>0$.
Exactly,

$$
 \mathbf1_{N=0}=\frac1{Q_* C_Q}
    \sum_{l\ge1,\ l\mid N} B(l/Q_*,N/(lQ_*)).
 \tag{6}
$$

For $N\ne0$, pair $l$ with $|N|/l$ and use evenness. At zero
every $l$ divides $N$ and the second term is zero. Expand
divisibility by $l$ in additive characters and reduce the
fractions, writing $l=dj$. With
$\widehat w(\xi)=\int w(t)e(-t\xi)\,dt$ and similarly for $v$, put

$$
 W(x,\xi)=\sum_{j\ge1}\left[
 w(xj)\widehat v(xj\xi)-v(xj)\widehat w(xj\xi)\right].
$$

Fourier inversion in $N/(lQ_*)$ contributes a Jacobian $lQ_*$
when the additive variable is $\beta$, cancelling $1/(lQ_*)$.
It follows that

$$
 H_2=\frac{\lambda}{C_Q}\sum_{d\le2Q_*}
 \int_{\mathbb R} W(d/Q_*,X\beta)e(2\beta)
 \sum_{a'\in U_d} e(2a'/d)
 F(a'/d+\beta)\overline{T(a'/d+\beta)}\,d\beta .
 \tag{7}
$$

The integration limits and weights in (7) are the same for
every reduced numerator at a given denominator.

### Bounds for the weight

For $0<x\le2$ and any $A>0$,

$$
 |W(x,\xi)|\ll_A (1+x|\xi|)^{-A},\qquad
 W(x,\xi)=1+O_A\big((x(1+|\xi|))^A\big)
           \quad (x(1+|\xi|)\le1).
 \tag{8}
$$

For $x|\xi|\ge1$ use rapid decay in $j$. For small arguments put
$g(t)=w(t)\widehat v(t\xi)-v(t)\widehat w(t\xi)$.
Then $\int g=0$ by exchanging the two Fourier integrals, and
$g(0)=-2$. The full lattice sum in Poisson summation therefore
has zero main term, and passing to positive $j$ contributes 1.
For each integer $k\ge2$,
$\|g^{(k)}\|_1\ll_k(1+|\xi|)^{k-1}$. This follows by the
product rule and integration of the rapidly decreasing factors
after rescaling when $|\xi|\ge1$. The nonzero dual indices
cost $O_k((x(1+|\xi|))^{k-1})$. This also gives boundedness
in the remaining transition range.

For $d\asymp D$ the natural width is $1/(D Q_*)$.
Within $|\beta|\le B_1/(D Q_*)$ the translated intervals have
overlap $O(1+B_1)$ on the circle by spacing, counting repeated
periods too. Plancherel bounds each original squared norm on
these intervals by $O((1+B_1)X)$ since the coefficients have
bounded multiplicity. The bound also holds for any orthogonal
character projection on each denominator. In particular we may
truncate to $B_1=L$ with arbitrary logarithmic saving by (8)
and dyadic summation. A change of fixed factors in this width
is harmless.

## 3. Evaluating the shorter denominators

We claim that the terms in (7) with $d\le X^{.465}$ give
$M_H+o(1)$. The exponent here belongs to the smooth weights
in (7). The [earlier disjoint arcs](JOINT_SPECTRUM.md) retain
their separate $X^{.4875}$ cutoff.

For $d\le L^{K_1}$ use
[the small-denominator argument](FORCED_PRIME.md#3-small-denominators-and-the-main-term).
On $X|\beta|\le L^{B_2}$ the second estimate of (8) gives
$W=1+O_A(X^{-A})$ for every $A$. Outside these centers the
Mellin cutoff $X^{.51}$ still suffices since
$LQ_*/D\ll X^{.5}L$. Thus the centers give $M_H+o(1)$ and
the tails save arbitrary logarithms. For
$L^{K_1}<d<X^{.05}$ use the [four cubes on each side](JOINT_SPECTRUM.md#5-evaluating-the-arcs-through-x3980).
The shortest cube has exponent $.5787>.55$ so the extra
logarithmic factor in the width is absorbed. The weight is
bounded and independent of the numerator, as required by the
two pairing estimates.

Here and below use the joint level decomposition in
[Sections 2–4 of the common-denominator proof](JOINT_SPECTRUM.md#2-two-counts-for-the-same-level-of-coefficients)
with $\theta=1/2$. We specify the inputs and the changes in
detail. Write $u$ for the limiting exponent of $D$ and
$H,K$ for the losses in primitive conductor, so the two
conductor exponents are $u-H,u-K$. The number of common
denominators has exponent $z$. The numbers of character and
time-interval choices per denominator have exponents $m,n$.
The squared normalized prime polynomial sizes have exponents
$-x_i$, with $x_i=0$ on a removed prime or a constant 1.
Their loss sums are $S$ on the left and $T_0$ on the right.
All these parameters are nonnegative.

If a selected pair of levels fails to save a power for
$.05\le u\le.5$, the necessary conditions are

$$
 z+m=S+H,\quad z+n=T_0+K,\quad m+n\ge u,\qquad
 m\le\min(S,.5-H),\quad n\le\min(T_0,.5-K). \tag{9}
$$

For every monomial of length exponent $l$ and loss $q$ on
unmarked factors one has on the left

$$
 S\le q+(u+.5-2H-l)^+,\qquad
 m\le q+(.5-H-l)^+, \tag{10}
$$

and similarly for $T_0,n,K$. Here $y^+=\max(0,y)$.

Indeed the time length is $X^{.5-u+o(1)}$, so the single-modulus
and hybrid large sieve lengths have exponents $.5-H$ and
$u+.5-2H$. The bound for the count of all character and time
choices per modulus gives $m\le.5-H$. The squared energy
bounds use the full unmarked monomial and $u+.5\le1$.
The two energies must both saturate, and the shifted Gauss
entry bound then gives $m+n\ge u$. The proof there needs
only $X^{o(1)}$ overlap and a bounded numerator-independent
weight, both supplied above. As there, a repeated prime
dividing the denominator on the left costs $O(X^{.8+o(1)})$
in squared norm and is set aside. All these conditions concern
separate character selections on the two sides. We apply them
before the joint masks in Section 1.

Put $x=x_b$ for the loss on the prime $b$ in the left product.
We use the following consequences of (9)–(10), with the
[same exchanges and right monomials as before](JOINT_SPECTRUM.md#4-restrictions-from-the-two-products).

* Always $5x\le S+.0281$, and $m\le2x+.094\le 2S/5+.11$.
  If $b$ is marked then $S=m=0$ by the exchanges. If
  $u\le.488$, the slack $.5-u\ge.012$ gives $S=5x$.
  The fourth power of $b$ then gives $x\le(u-.312)^+$,
  hence $m<u$ by using $m\le5x$ when $u\le.312$.
* For $y=u+.5-2K\le.975$ one has
  $n\le2x_f$ and $.093(T_0+x_f)\le.513(y-.882)^+$.
  This includes the marked cases, where $n=T_0=0$.
* When $m\le2S/5+c_0$ and $n\le2x_f$, the two equalities in
  (9) give $m+n\le 5c_0/3+2(T_0+x_f+K)/3$ by the common
  denominator inequality.

For $u\le.465$ we have $y\le.965$. When $y\le.882$ one gets
$n=0$ and $m<u$. Otherwise

$$
 m+n-u\le\frac53(.094)+\frac23
   \left(\frac{.513}{.093}(u-.382-2K)+K\right)-u<0 .
$$

Indeed the right side increases with $u$ and decreases with $K$,
and is negative at $(.465,0)$. Thus (9) is impossible. The
subsequence argument of the preceding note gives a uniform
power saving in this range. This proves the claim of Section 3.

## 4. Which input conductors can remain?

Suppose now $.465\le u\le.5$. The next two tests apply to the
whole interval of denominator exponents for (7).

**Right input.** If $K\ge.02$ then $y\le.96$. On $y>.882$ use
the last displayed bound with $.11$ in place of $.094$.
It is still negative at the largest corner $(u,K)=(.5,.02)$.
Thus we need $y\le.882$, giving $T_0=n=0$. Now $m\ge u$
requires $u>.488$ by Section 3, and $H\le.5-u$ by (9).
In particular no prime on the left is marked. Applying (10)
locally to each of the five positions gives $5m\le S+1.5$,
including the constant $s=1$ as length exponent zero. Substituting
$z=K$ and $S=z+m-H$ gives

$$
 K\ge4u-1.5,\qquad u-K\le3(.5-u). \tag{11}
$$

**Left input.** If $H\ge.057$, use the four individual right
prime squares, then the four single powers. As in
[the square-root bounds](JOINT_SPECTRUM.md#6-the-actual-square-root-scale)
they yield
$n\le z+.065$ and $3n\le1+z-K$. Thus
$S+H+.065\ge u$ is necessary.

For $.057\le H\le.31$ with no marks, keeping the term $-2H$
in the exchanges gives $S=5x$ and
$x\le(u-.312-2H)^+$. Hence
$S+H+.065<u$ by checking the four corners in $u,H$.
With a mark we have $H\ge11/150>.073$. The inequalities
$5x\le S+.0281$ and $S\le4x+(u-.312-2H)^+$ give

$$
 S+H+.065\le4(.0281)+5(u-.312-2H)^++H+.065<u
 \qquad(.073\le H\le.2)
$$

again by the corners. For $.2\le H\le.31$ use $b^3$ instead.
Its length exponent is at least $.609$, so $S\le3x$ and
$S+H+.065\le3(.0281)/2+.31+.065<u$. These arguments include
the case $b$ marked by $S=0$.

For $H>.31$ the required global length $u+.5-2H$ is below
$.38$. At least two of $a,b,\ell,r$ are free since any three
have total exponent above $.5$. Either free square suffices
in (10), so every other loss is zero. If any third prime
position is free, a sufficiently high power of this position
then forces $S=0$. If only two are free and $s=1$, the prime
$r$ of exponent at least $.394$ must be free, since marking it
and another long prime would exceed $.5$. Thus its single
power together with the other square forces $S=0$. Finally
if only two are free and $s$ is marked, then
$H\ge .1929+.2+11/150$, and either free position alone has
sufficient length. Again $S=0$.

Consequently $m=0$, $z=H$ and $u\le n$. Substituting into
$3n\le1+z-K$ gives

$$
 H\ge3u-1,\qquad u-H\le2(.5-u),\qquad K\le.5-u . \tag{12}
$$

In particular both input conductors cannot be in their small
alternatives simultaneously.

## 5. A single remaining sum

Here is a precise way to use all these estimates at once. Fix
$0<\epsilon<.01$. For each $d$ take the character expansions
on $U_d$ of $F(a'/d+\beta)$ and $T(a'/d+\beta)$ with coefficients
$X_{d,\chi}(\beta),Y_{d,\psi}(\beta)$, respectively. For example

$$
 X_{d,\chi}(\beta)=\frac1{\varphi(d)}
    \sum_{a'\in U_d} F(a'/d+\beta)\overline{\chi(a')}.
$$

These coefficients include nonunits among the prime products.
The induced characters after marking are precisely lifts to
this group. Denote the two primitive conductors by $k_F,k_T$.
Only use $X^{.465}<d\le2\sqrt X$. Start by keeping the union of
the following three regions.

| Region | Left | Right |
|---|---|---|
| Both large | $k_F>d X^{-.057}$ | $k_T>d X^{-.02}$ |
| Small left | $k_F\le X^\epsilon (Q_*/d)^2$ | $k_T\ge d^2/(Q_* X^\epsilon)$ |
| Small right | $k_F\ge d^2/(Q_* X^\epsilon)$ | $k_T\le X^\epsilon (Q_*/d)^3$ |

In the last row one may also require $d>X^{.488}$. Indeed
(11) and (12) rule out every other limiting configuration,
with the $X^\epsilon$ factors providing slack for the finite
cutoffs. For each denominator this is a finite union of
rectangles. Partition the complement into separate selections
of the two conductors to apply (9). The repeated-prime error
remains negligible since orthogonal projection cannot increase
its norm.

Now require, in every row,

$$
 c(\chi\bar\psi)>d X^{-\epsilon}. \tag{13}
$$

Also choose any fixed finite list of pairs $(r_i,s_i)$ of
nonzero integers, and one character $\xi_{i,d}$ per pair and
denominator, chosen independently of $\chi,\psi$. Write
$b_i=c(\chi^{r_i}\psi^{s_i}\bar\xi_{i,d})$. Require

$$
 \frac{d}{(d,b_i^2)}<X^\epsilon\quad\text{for every }i .
 \tag{14}
$$

For example take $(1,1),(2,-1),(1,-2)$ with trivial twists.
For squarefree $d$ this retains only $b_i>dX^{-\epsilon}$.
Write $\mathcal R_d$ for the remaining pairs. Then

$$
 \boxed{\begin{aligned}
 \Delta(G_H)={}&\frac{\lambda}{C_Q}
  \sum_{X^{.465}<d\le2Q_*}\varphi(d)
  \int_{\mathbb R} W(d/Q_*,X\beta)e(2\beta)\\[-2pt]
 &{}\qquad\cdot\sum_{(\chi,\psi)\in\mathcal R_d}
    X_{d,\chi}(\beta)\overline{Y_{d,\psi}(\beta)}
                 A_d(\chi,\psi)\,d\beta+o(1).
 \end{aligned}} \tag{15}
$$

To see the last step, the matrix of discarded pairs inside the
three regions has norm $\ll X^{-\epsilon/2+o(1)}$ by (2)–(3)
and simultaneous restriction. The factor $\varphi(d)$ in (15)
turns the two character norms back into the product of ordinary
numerator norms by Parseval. Cauchy–Schwarz across denominators
and offsets and the weighted overlap estimate of Section 2
therefore bound the discarded integral before normalization by
$X^{1-\epsilon/2+o(1)}$. This argument works with the original
coefficient vectors at each offset. The level decomposition is
needed only for the separate conductor cuts.

One immediate consequence of (13) is
$\gcd(d/k_F,d/k_T)<X^\epsilon$. Indeed the quotient conductor
divides $\operatorname{lcm}(k_F,k_T)$. Thus the two input
conductors together must contain nearly the entire modulus,
even in the row where they are both large individually.

The desired estimate is that the limsup of the real part of
the explicit expression on the right of (15) is at most $.094$.
No other complementary integral is needed. The phase estimate
removes structured families of pairs. For example it controls
the full-conductor rectangle of Section 1 with $p\ge X^\epsilon$
by taking $(1,1)$ and the trivial twist. It gives no saving on
the unrestricted family of pairs with all these relative
conductors large. The following obstruction shows why estimates that use the
actual prime-product coefficients are essential here.

### A limit of uniform matrix estimates

Let $d$ be a prime comparable with $\sqrt X$. Denote by $P$
the orthogonal projection off the principal character, so that
both inputs of $P A_d P$ are primitive. This compression still
has norm one. The input space has dimension $d-1$, and the
conditions $Pz=z$ and $P A_d z=A_d z$ each have codimension one.
A nonzero simultaneous solution exists for $d\ge5$, and on it
the original unitary norm is attained.

At these prime moduli, failing (13) or (14) means the
corresponding character is principal. Taking $b=1$ in (2)
and using the fixed block degrees at a prime shows that
removing all such entries changes the norm by at most
$O_{\rm list}(d^{-1/2})$. Hence the remaining primitive
matrix has norm at least $1-O_{\rm list}(d^{-1/2})$.
This is a statement about worst-case vectors. It does not
show that the actual two prime-product vectors align.
The next estimate would have to control that alignment, or
cancellation between different denominators, in (15).

## 6. Verification

[RelativePhase.lean](BitstringSieve/RelativePhase.lean) contains
23 finite proofs. These include the orbit identity, its squared
norm bound, the shorter Fourier grid argument given its
orthogonality and fiber hypotheses, combination of the
restriction blocks, averaging extra restrictions, the divisor
swap and the exponent inequalities in Sections 3–4. The number
theory establishing the hypotheses and the analytic estimates
leading to (15) are paper arguments.

[The independent checks](checks/test_relative_phase.py) verify
the divisor identity on signed differences, a finite Fourier
version of (7) with multiplicities, the orbit and
Fourier bounds through modulus 55, the prime-power example,
the primitive rectangle at modulus 215 and the rational
endpoint calculations. Finite tests illustrate the phase
estimate and check its normalization. They do not establish
the remaining asymptotic estimate.
