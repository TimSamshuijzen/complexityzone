# Cancellation near the square root for odd neighbors

The bound $\liminf E_X\ge-0.26$ at gap two is **still open**.
Here I reduce it to a smaller signed sum with complete sets of
numerators. The reduction uses two different kinds of cancellation
at the original shift.

* For a selected region of the six prime factors, we can discard
  every denominator $d\le X^{0.465}$, after accounting for the
  main term. Even for $d$ near $\sqrt X$ the right character must
  have conductor **above $\sqrt{dX^{0.465}}$**. Also the principal
  character on either side can be removed. The selected region alone
  has enough main term to reach the original bound if the remaining
  negative contribution is at most $0.00013$ in the limit.
* [A cancellation estimate on multiplicative subgroups](#6-relative-orders-at-the-full-modulus)
  removes additional terms even when **both characters and their
  quotient have full conductor**. It uses the order of the quotient
  at individual prime factors, with a variant for other fixed
  relations. It applies also to the original unrestricted triples
  in a complete numerator sum.

The first assertion concerns a **subcount**. The second is an
operator estimate on a specified part of the sum. Neither bounds
the combined sign of all remaining terms.

## 1. Two sufficient tests at the original shift

Keep [the normalization and notation](ODD_NEIGHBORS.md#2-a-positive-main-term-and-a-signed-remainder-at-two)
$L=\log X$, $\mathcal N=2C_2 X/L^2$, $O_X(2)$ and $E_X(\theta)$.
The exponent $\theta$ of those disjoint rational arcs can be
any fixed number in $[.4,3/7)$. We use
$$
 E_X(\theta)=O_X(2)-M+o(1),\qquad
 M=\log(17/12)\log 3\,h_3(6)<0.26168 .                          \tag{1}
$$
This time we use a **different decomposition** of a lower bound
for $O_X(2)$. In particular, we do not integrate over overlapping
parts of the old remainder as though they were disjoint.

Write $P,B,C$ for the three prime exponents in increasing order
on $n$, and $a,b,c$ for those on $m=n+2$. Each exponent is the
logarithm of its prime divided by $L$. Require squarefree
triples, $\sqrt X\le m\le X$, and all the previous restrictions.
For $v=.460$ or $.465$ let $O_v$ be the count in complete
boxes of Section 2 divided by $\mathcal N$. With $D_0=1/2-C$
and $t^+=\max(0,t)$, keep the region
$$
 \begin{gathered}
 .15<P<.2,\quad .431<C<.499,\quad
 .18<a<.235,\quad .45<c<.499,\\
 W(y)=6(y-5a)^++10(y-3b)^++15(y-2c)^+,\\
 W(v+1/2)+D_0\le v-.001,\qquad
                  3a+2c\ge1.501+D_0 .                          \tag{2}
 \end{gathered}
$$
Let $M_v$ be the integral over (2) with $B=1-P-C$,
$b=1-a-c$, of $dP\,dC\,da\,dc/(PBCabc)$. The ordering
and previous cutoffs then hold automatically. For instance
$.301\le B\le.419$, so $B>(1-P)/4$.

The signed sum $\mathcal R_v$ is defined in Section 2. I obtain
$$
   E_X(\theta)\ \ge\ M_v-M+\mathcal R_v+o(1),\qquad
   O_v=M_v+\mathcal R_v+o(1).                                   \tag{3}
$$

| $v$ | Lower bound for $M_v$ | Sufficient lower bound for $\liminf\mathcal R_v$ |
| --- | --- | --- |
| $.460$ | $.00222$ | $-.00054$ |
| $.465$ | $.00181$ | $-.00013$ |

Either row implies $\liminf E_X(\theta)>-.26$. For example
$.00181-.00013=.00168$ and $M<.26168$. If $E_X(\theta)\le-.26-\delta$ along a sequence for
some fixed $\delta>0$, then *both* tests fail there by a
fixed margin. The rows overlap and must not be added.

### Checking the mass

Use a mesh of width $1/10000$ in $P,a,c$ and $.001$ in $D_0$.
In each cell take the lower endpoints of $a,c$, the lower
bound on $b$ using the two upper endpoints, and the upper
endpoint of $D_0$ to verify (2). For the reciprocal density use
upper bounds for all six exponents including $B,b$. Cell faces
are immaterial. The [integer calculation](checks/test_odd_phases.py)
first sums the left weights for $D_0$ up to each possible endpoint.
The two lower sums, rounded down in units of $10^{-18}$, are
$0.002226610676771179$ and $0.001812505301278624$. The upper
bound in (1) uses $h_3(6)<.6838$ and outward logarithms.

## 2. A complete sum with a conductor restriction

Take the smooth weights of the
[divisor switch](RELATIVE_PHASE.md#2-a-complete-numerator-sum-for-the-original-count).
For clarity let $Q=\sqrt X$ and let $w,f$ be even real smooth
functions supported on $[-2,2]$, with $w$ zero near zero,
$\int_0^\infty w(t)\,dt=1$, $f(0)=1$. Set
$$
 C_Q=Q^{-1}\sum_{l\ge1}w(l/Q),\qquad
 V(x,\xi)=\sum_{j\ge1}\big(w(xj)\widehat f(xj\xi)
                         -f(xj)\widehat w(xj\xi)\big).
$$
Here $e(x)=\exp(2\pi i x)$ and the Fourier transforms have
negative sign. For $N=n+2-m$ use
$$
 \mathbf1_{N=0}=\frac1{QC_Q}
 \sum_{l\mid N,\ l>0}
 \left(w(l/Q)f(N/(lQ))-f(l/Q)w(N/(lQ))\right).
$$
At $N\ne0$ exchange $l$ and $|N|/l$. At zero the sum is $QC_Q$.
The [weight bounds](RELATIVE_PHASE.md#bounds-for-the-weight)
give $C_Q=1+o(1)$,
$V(x,\xi)\ll_A(1+x|\xi|)^{-A}$ and
$V(x,\xi)=1+O_A((x(1+|\xi|))^A)$ for $x(1+|\xi|)\le1$.

Use independent prime boxes of ratio $1+L^{-30}$ as in
[the earlier separation](ODD_NEIGHBORS.md#separation-and-the-small-denominators).
Keep both products above $X/L^{20}$ and inside their original
ranges and the whole joint box inside (2). The number of
boxes is $L^{O(1)}$. Define $O_v$ using precisely
these complete boxes. Partial boxes can be omitted by positivity
*before* any Fourier expansion. There is no assumption about the
number of true gap-two pairs near a coupled boundary. For the
product integral all limiting boundaries have measure zero.
In particular the two extra inequalities each have a nonzero
coefficient of $C$ on every linear piece.

Within each joint box write $F(\alpha)=\sum_n e(n\alpha)$
and $T(\alpha)=\sum_m e(m\alpha)$ on its two separate products.
The box restriction on $n$ uses $[\sqrt X-2,X-2]$ and that
on $m$ uses $[\sqrt X,X]$ before truncating below. For
$U_d=(\mathbb Z/d\mathbb Z)^\times$ expand
$$
 F(j/d+\beta)=\sum_{\chi\bmod d} F_{d,\chi}(\beta)\chi(j)
$$
on the units, with coefficients given by the normalized inner
product, and similarly for $T$. Write $k(\chi)$ for the
primitive conductor. Put
$$
 A_d(\chi,\psi)=\frac1{\varphi(d)}\sum_{j\in U_d}
                  e(2j/d)\chi(j)\overline{\psi(j)} .
$$
Define $\mathcal R_v$ to be the sum over the retained joint boxes of
$$
 \frac1{\mathcal N C_Q}\sum_{X^v<d\le 2Q}\varphi(d)
 \int_{|X\beta|\le LQ/d} V(d/Q,X\beta)e(2\beta)
 \sum_{\chi,\psi}^{*}
 F_{d,\chi}(\beta)\overline{T_{d,\psi}(\beta)}
                    A_d(\chi,\psi)\,d\beta ,                    \tag{4}
$$
where the star requires
$$
         k(\chi)>dX^{-.23},\qquad k(\psi)>\sqrt{dX^v}.           \tag{5}
$$
The optional additional restrictions in Section 6 are allowed
on taking the real part. Without them the integral sum is real
by conjugation and reversal of $\beta$ and $j$.

Expanding $l\mid N$ and reducing fractions in the divisor switch
gives (4) for the full count if one takes **all** $d\le2Q$,
the entire real line and no character restrictions. The change
to $\beta$ in Fourier inversion supplies the Jacobian $lQ$.
Truncation as in (4) costs arbitrary logarithmic savings by
the weight bound, fraction spacing on each dyadic block and
Parseval. The overlap in widths $B_0/(dQ)$ on a block is
$O(1+B_0)$. This norm argument also works after orthogonal
projection of the numerator vector on either side separately.

### The small denominators

For $d\le L^{K_0}$ use the [small denominator evaluation](ODD_NEIGHBORS.md#separation-and-the-small-denominators).
Here $K_0$ is a sufficiently large fixed constant. The kernel
on $|X\beta|\le L^{B_0}$ equals one to arbitrary power accuracy
and the tails still admit Mellin truncation at $X^{.51}$.
The smallest prime on either side leaves a product longer
than $X^{.76}$ up to logarithms. For the main integral
replace the largest prime on each side by its logarithmic
integral with the other two primes fixed. Then integrate the
two resulting densities at $t-2,t$. Uniformly for
$2X/L^{20}\le t\le X-3$ the *sum of their products* over the
retained boxes is $(M_v+o(1))/L^2$. Indeed four independent
prime harmonic measures converge on fixed rectangles, the
two remaining exponents use $\log_X(t-2),\log_X t=1+o(1)$,
and the limiting faces admit covers of arbitrarily small
volume. For either triple the change from its middle to its
largest exponent has absolute Jacobian one. Endpoint strips
are negligible by the unrestricted $O(1/L)$ bounds on the
individual densities. The numerator sum gives the singular
series $2C_2$. This gives $M_v+o(1)$ after normalization.

For $d>L^{K_0}$ with denominator exponent tending to zero use
[the change to logarithms to base the denominator scale](ODD_NEIGHBORS.md#uniformity-when-the-denominator-exponent-tends-to-zero).
The fourth power of the shortest prime and its complement
still exceed $X^{.51}d^2$ by a power. The integration weight
is bounded and independent of the numerator. The contradiction
argument there rules out any failure of the required logarithmic
saving for successively increasing $K_0$ in this range.

## 3. Simultaneous large values

Here is the exponent argument for the rest of (4). It treats
every dyadic block of positive limiting exponent and both
directions of a mixed character pair. I use the
[common denominator calculation](JOINT_SPECTRUM.md#2-two-counts-for-the-same-level-of-coefficients)
with the [width of the smooth switch](RELATIVE_PHASE.md#3-evaluating-the-shorter-denominators).
For clarity the conditions it gives are recorded below.

Write $u=\log_X d$ in the limit, $0<u\le1/2$. On one
side let $G$ be the exponent of the product $g$ of slots
dividing $d$, called marks. Let $H=\log_X(d/k)$ where $k$
is the conductor on that side. The phase of a product with
gcd $g$ factors through $d/g$, so $0\le G\le H\le u$.
There is at most one mark on either side since every pair of
slots has total exponent at least $.501$ in the limit.

On the free slots use normalized prime polynomials at a common
Mellin height. Write $a_i$ for their length exponents and
$X^{-x_i/2+o(1)}$ for their normalized sizes, and put $s=\sum x_i$.
Count choices of a character, the divisor labels and a unit
interval of height meeting this size class. Let the exponent
of that count per denominator be $r$, and the exponent of the
number of common denominators be $z$ after grouping on both
counts. Use subscripts $A$ for the triple on $n$, $B$ for
the triple on $m$, to distinguish the two sets of variables.

In the absence of a power saving we must have
$$
 \begin{gathered}
 z+r_A=s_A+H_A,\qquad z+r_B=s_B+H_B,\qquad r_A+r_B\ge u,\\
 r\le s,\qquad
 s\le w_0+(u+1/2-2H-\ell)^+,\qquad
 r\le w_0+(1/2-H-\ell)^+.                                     \tag{6}
 \end{gathered}
$$
The second line holds on either side for each fixed monomial
of nonnegative integral powers of the free slots. Its length
and loss exponents $\ell,w_0$ are the sums of $a_i,x_i$ with
these multiplicities, including the empty product.

Briefly, the hybrid large sieve on primitive conductors with
height length $X^{1/2-u+o(1)}$ gives
$z+r\le H+w_0+(u+1/2-2H-\ell)^+$ by fixing the conductor
multiplier and then summing over it. The single-modulus mean
square gives the last bound of (6). The product of all free
slots has length exponent $1-G$, giving $z+r\le H+s$ and
$r\le s$. On this class the squared numerator and frequency
norm is at most $X^{1+z+r-s-H+o(1)}$, by the normalized Gauss
scalar, Mellin Plancherel and character orthogonality. Both
norm bounds must be saturated. Summing the shifted phase on
the units first costs at most $\sqrt{2d}$ by the Gauss bound.
After both equalities this gives the integral exponent at
most $1+(r_A+r_B-u)/2$. This proves (6). These are the
[same level estimates with all factors specified](ODD_NEIGHBORS.md#necessary-conditions-for-a-large-contribution).
Subdivisions into boxes, dyadic values and time ranges cost
logarithmic powers, so the limiting conditions follow by
subsequences if a power saving fails. They allow separate
character restrictions on either side. Joint character
restrictions will be applied only after this argument.

### Three local bounds

First, if any free $x_i$ vanishes then $s=0$, by its seventh
power in (6) since $7a_i\ge1.05$. If $s>0$ remove just slot
$i$ from the global monomial to get
$$
           0<x_i\le u+1/2-2H-1+G+a_i .                          \tag{7}
$$
A mark other than the smallest prime is impossible when
$s>0$, since applying (7) to the smallest slot gives
$x_i\le a_i-G\le0$.

Second, on side $A$ apply the local bound to the largest
slot and to the complementary pair, omitting marks. With
$G_1,G_2$ the lengths removed from the respective groups,
the two positive parts together are at most
$$
 (1/2-H_A-C+G_1)^++(1/2-H_A-(1-C)+G_2)^+
                     \le1/2-C=D_0 .
$$
Thus $2r_A\le s_A+D_0$ and $r_A\le z+D_0$. Reverse sides
for the analogous bound with $1/2-c$. Using the first line
of (6) gives two necessary inequalities
$$
       u\le s_B+H_B+D_0,\qquad
       u\le s_A+H_A+1/2-c.                                     \tag{8}
$$

Third, for a side with no marks, if $s>0$ then
$$
            r\le2u-1/2-4H,\qquad 2r\le z+1/2 .                  \tag{9}
$$
For the first inequality square the smallest slot in the
local test and use (7) and $2a_1\le1/2$. For the second,
apply the local bound to each single slot and add, using
$a_i\le1/2$ and $\sum a_i=1$. If there is a mark of length
$G$ and $s>0$, take the shorter free slot of exponent
$t\le(1-G)/2$. Substituting (7) in its local estimate gives
$$
 r\le u-1/2+\max(t-G,1/2-2G)<u
$$
because $G\ge.15$.

## 4. Which conductors can carry a loss?

First suppose both $s_A,s_B$ are positive. Take the unmarked
case on the right. Writing $y=u+1/2-2H_B$, the three global
monomials of degrees five, three and two give
$$
 s_B\le5x_a+(y-5a)^+,\quad
 s_B\le3x_b+(y-3b)^+,\quad
 s_B\le2x_c+(y-2c)^+ .
$$
Multiply by $6,10,15$ and add. The left coefficient is 31
and the slot losses give $30s_B$. Consequently
$$
                            s_B\le W(y).                       \tag{10}
$$
If $y\le v+1/2$, positivity forces at least one active
summand, so $W(v+1/2)\ge W(y)+6(v+1/2-y)$. Equations
(2) and (8) would imply
$$
 u\le v-.001-6(v-u+2H_B)+H_B<u ,
$$
where $u\le v+2H_B$ was used. We conclude
$u>v+2H_B$, exactly the limiting condition underlying
the right cutoff in (5).

### The possible mark on the right

If the smallest prime of exponent $a$ is marked then (7)
gives $x_b\le u+1/2-2H_B-c$. Also
$2b+2H_B\ge2(a+b)=2(1-c)\ge1$. The global square of $b$
therefore gives $s_B\le2x_b$. Combining,
$$
 s_B+H_B\le2u+1-3H_B-2c\le2u+1-3a-2c<u-D_0 .
$$
This contradicts (8) by the **second** constraint in (2).
It explains why that constraint couples the two lists.

On the left, (7) in the unmarked case forces
$2H_A<u-1/2+P$ and hence $H_A<.1$. If the smallest
prime is marked the same square argument now gives
$$
           3H_A+2C+c\le u+1.5,\qquad H_A<.23 ,
$$
using $C\ge.431$ and $c\ge.45$. Thus in either case the
left requirement of (5) holds strictly in the limiting
exponents. This argument also allows discarding the left
terms with $k(\chi)\le d X^{-.1}$ coming from products
coprime to $d$, if one keeps the gcd decomposition.

### If a loss sum is zero

Say $s_B=0$. Then $r_B=0$, $z=H_B$, $r_A\ge u$.
A mark on the left would give $r_A<u$. By (9) we must
have $u=1/2$, $H_A=0$ and $z=1/2=H_B$. The other case is
symmetric. Both zero is impossible for $u>0$.

It follows that, apart from the two mixed regions
$$
 d\ge X^{.49},\qquad k_{\rm small}\le X^{.01},\qquad
                  k_{\rm large}\ge dX^{-.01},                  \tag{11}
$$
every term excluded from (4)–(5) above the small-denominator
range saves a power on blocks of positive limiting exponent.
Indeed the exclusions and the complements of the two regions
can be split by separate cutoffs on each side. The limiting
endpoints just found lie strictly inside (11) in the relevant
directions. There is also no loss of strictness at $u=v$
or $2H_B=u-v$ because of the $.001$ margins. For a fixed
$v$ either mixed region is disjoint from (5).

## 5. Removing both mixed regions

### The common conductor saving

The [common multiple estimate](CROSS_MODULI.md#2-a-conductor-shared-by-many-denominators)
applies in both orientations. Here are the details of the
changed length ranges. Write $d\asymp D$, $V_0=Q/D$ with
$D=Q$ for the last block and take small conductors
$k\asymp K$, $K\le X^{.01}$. We claim that the contribution
on this block, before division by $\mathcal N$, is at most
$$
       X L^{O(1)}\left(X^{-.07}+K^{-1/2} V_0^{-1/4}\right).
                                                                    \tag{12}
$$

On the small side at least two unmarked slots remain, each
of length at least $X^{.15+o(1)}$. In the Mellin bound for
the coefficient norm in $\beta$, take suprema on unit time
intervals of the normalized polynomials on these two slots,
allowing an extra $O(1/N_i)$ on each for primes dividing $d$
that were deleted. Sum their products over the intervals
with weight $(1+|t|/(C_1 L V_0))^{-5}$ for a fixed sufficiently
large $C_1$. This bound $b_\chi$ can include a sum over all
choices of the two slots and is independent of the multiple
$d$. It satisfies
$$
 \sum_{k\asymp K}\sum_{\chi\bmod k}^* b_\chi\ll L^{O(1)}
$$
by Cauchy–Schwarz and the hybrid large sieve since
$K^2 V_0\ll X^{.03}$, much smaller than either length.
The star here means primitive. Including the Gauss scalar,
the small coefficient has norm at most
$L^{O(1)}\sqrt{kX}\,b_\chi/d$, for boundedly many possible
mark assignments at each $d$.

For the other side let $j=d/k_{\rm large}\le X^{.01}$.
There is no mark. Split off the smallest prime at scale $P_1$,
of exponent in $[.15,.235]$, leaving the pair of length
$R_1\asymp X/P_1$ up to log powers. Let $Z_{d,j}$ be the
sum over primitive characters of conductor $d/j$ of the
weighted Mellin norms of the two normalized polynomials
multiplied together, as in [equation (5) there](CROSS_MODULI.md#large-conductor).
Then
$$
 \sum_{\substack{d\asymp D\\k\mid d,\ j\mid d}} Z_{d,j}^2
 \ll L^{O(1)}
  \frac{D\sqrt{V_0}}{jP_1}
       \left(1+\frac{D^2 V_0(k,j)}{j^2 kR_1}\right).
$$
Indeed use the local fourth moment on $P_1$ since
$P_1^2\ll X^{.47+o(1)}<DV_0/j$, and for the remaining
polynomial the global large sieve on conductors divisible
by $k/(k,j)$. Their reduced fractions are spaced at least
a constant times $(k/(k,j))/(D/j)^2$. Take the square root
and sum with $j^{-1/2}$ at logarithmic cost, using
$D^2V_0^2=X$ and $(k,j)\le j$. The sum of squares over the
multiples of $k$ is then at most
$L^{O(1)}(D\sqrt{V_0}/P_1+D/(k\sqrt{V_0}))$. Pair with the
small coefficient using the shifted Gauss bound and
Cauchy–Schwarz over $O(D/k)$ multiples. The resulting factor
is at most a log power times
$V_0^{1/4}/\sqrt{P_1}+k^{-1/2}V_0^{-1/4}$. This proves (12).

Consequently we need only $d\ge Q/L^J$ and $k\le L^J$ for a
sufficiently large fixed $J$. For $k>1$ in this range apply
Siegel–Walfisz to a free prime slot of the small-side sum,
deleting the bounded number of primes dividing $d$ and
using partial summation for $|X\beta|\le L^{J+2}$. The
normalized sum saves arbitrary logarithms. Orthogonality in
the numerator and the above Gauss scalar preserve this
saving in the norm, since there are only $L^{O(J)}$ such
characters per modulus. This leaves $k=1$.

### Principal projections

Restore the whole opposite vector against the principal
character. The extra pairs are negligible by Sections 3–4
since $d\ge Q/L^J$ and they miss (11). The
[absolute projection argument](PRINCIPAL_MULTIPLES.md#an-absolute-estimate-for-the-entire-projection)
now works in either orientation, as follows.

For either triple with coefficients $b_n$, uniformly at
$|X\beta|\le L^{J+2}$, we have for $h_0=\pm2$
$$
 \sum_{\substack{q\le 2Q\\2\nmid q}}
 \left|\sum_n b_n e(n\beta)\left(\mathbf1_{n\equiv h_0\bmod q}
                  -\frac{\mathbf1_{(n,q)=1}}{\varphi(q)}\right)\right|
                  \ll_A X L^{-A}.                             \tag{13}
$$
Use [Maynard, Lemma 8.6](https://arxiv.org/pdf/2006.06572#page=18)
near the square root. In his notation $K,L,M$ are the
middle, smallest and largest prime lengths respectively.
On both sides $KL$ has exponent in $[.501,.569]$ in the
limit. Thus for modulus scales between $Q/L^{J'}$ and
$2Q$ with $J'$ fixed we have $q X^\epsilon<KL<X^{4/7-\epsilon}$
for sufficiently small $\epsilon$. Also $L\le K\le(KL)^{3/4}$
since the shortest exponent is at least $.15>.569/4$.
Use disjoint ordered prime intervals. All slots are rough
and the required Siegel–Walfisz condition, including deletion
of primes dividing an auxiliary modulus, holds on each
prime interval. The dyadic product scale can be $X$ divided
by a log power, harmless given the strict power margins.
The three-variable partial summation and the proof for
$q\le Q/L^{J'}$ by the multiplicative large sieve are
[as in the earlier projection proof](PRINCIPAL_MULTIPLES.md#2-distribution-of-the-left-product).
Choose $J'$ large after the desired saving. All these estimates
are uniform over the independent boxes, and the number of
boxes is at most a fixed power of $L$.

The small-side numerator sum without the shift is bounded by
$O(X)$ because $|c_d(n)|\le(d,n)$ for the Ramanujan sum
and only boundedly many divisors of $d$ composed of these
large primes can occur. The other numerator sum involves
$c_d(n-h_0)$. Expand this as
$\sum_{q\mid(d,n-h_0)}\mu(d/q)q$. After division by
$\varphi(d)$ and summation over $Q/L^J\le d\le 2Q$, (13)
handles the discrepancies with only logarithmic loss.
For the means discard $(n,q)=1$ at cost $X^{1-.15+o(1)}$
per $d$ before the factor $1/\varphi(d)$. Only odd $q$
occur. The residual coefficient $\sum_{q\mid d,\ 2\nmid q}
\mu(d/q)q/\varphi(q)$ has magnitude at most $1/\varphi(d)$
by its prime-power values. Thus the means also save a power.
The remaining $\beta$ interval has length $O(L^{J+2}/X)$.
This removes the principal projections and finishes (3).

## 6. Relative orders at the full modulus

This step exploits the phase $e(2j/d)$ even if all conductors
are maximal. Write $p\parallel d$ when $p$ divides $d$
exactly once. For a character $\rho$ of $U_d$ define
$$
 I_d(\rho)=\prod_{\substack{p\parallel d\\p>2}}
             \frac{p-1}{\operatorname{ord}(\rho_p)} ,           \tag{14}
$$
where $\rho_p$ is the local character on $\mathbb F_p^\times$.
The empty product is one. This is the product of the sizes
of the local kernels at the indicated primes. A primitive
character can have a large value of (14).

Fix any $\epsilon>0$, any nonzero fixed integers $r,s$,
and a character $\xi$ allowed to depend on $d$. For some
$\eta>0$ depending only on the fixed parameters,
$$
 \boxed{\quad
 \left\|A_d(\chi,\psi)
   \mathbf1_{I_d(\chi^r\psi^s\bar\xi)\ge X^\epsilon}
       \right\|_{\rm op}\ll X^{-\eta},\qquad d\le 2\sqrt X .
 \quad}                                                         \tag{15}
$$
The mask is entrywise and the norm is the operator norm on
the character vectors with counting measure. In particular
one can impose
$$
                    I_d(\chi\bar\psi)<X^\epsilon               \tag{16}
$$
in (4), and simultaneously the corresponding tests for a
fixed finite list of relations. For example when $d=p$ is
prime near $\sqrt X$, the quotient must have order greater
than $(p-1)X^{-\epsilon}$. The
[previous conductor test](RELATIVE_PHASE.md#1-phase-estimate)
on the quotient by itself only excluded the trivial quotient
at such a prime. The order test is vacuous on a modulus
with no prime dividing it exactly once.

As a numerical illustration take $d=1009$ and a fixed
nontrivial restriction to the subgroup of order 21. There
are 48 characters in that class. All 48 are primitive, as
is every off-diagonal quotient. On the square block of
those characters the matrix of absolute values has norm
$(1+47\sqrt{1009})/1008>1.48$ by its constant row sum.
The actual norm is bounded by the maximum absolute phase
average on a subgroup coset, numerically $0.4489482$.
The calculation below justifies this bound and gives an
asymptotic estimate independent of this example.

### A twisted subgroup estimate

Let $H\subseteq\mathbb F_p^\times$ be a multiplicative
subgroup of size $h$, $p$ odd, and let $\gamma$ be any
character of $H$. For $z\ne0\bmod p$, changing the first
variable to $ut$ in the squared norm gives
$$
 \left|\frac1h\sum_{t\in H}\gamma(t)e(zt/p)\right|^2
  =\frac1h\sum_{u\in H}\gamma(u)
                       \frac1h\sum_{t\in H} e(z(u-1)t/p).
                                                                    \tag{17}
$$
The term $u=1$ costs $1/h$. If $h\ge p^\delta$ with
$\delta>0$ fixed, all the other inner averages are
$O_\delta(p^{-\kappa(\delta)})$ by the
[Bourgain–Glibichuk–Konyagin subgroup theorem, Theorem 1.1 in Kowalski's exposition](https://people.math.ethz.ch/~kowalski/small-subgroups.pdf#page=1).
Take $\delta/2$ in a version requiring strict inequality.
Thus the original twisted average saves a power of $p$
uniformly in $\gamma,z$. For smaller $h$ use the bound one.

### Applying (17) to a matrix

Fix local order divisibility requirements
$\operatorname{ord}((\chi^r\psi^s\bar\xi)_p)\mid n_p$,
where $n_p\mid p-1$. They mean that the product character
is trivial on the subgroup $H_p$ of size $h_p=(p-1)/n_p$.
Use $H=\prod H_p$ embedded by the Chinese remainder theorem,
with identity on all other factors. Split each character
vector orthogonally by restriction to $H$. A block with
restrictions $\alpha,\beta$ is retained exactly when
$\alpha^r\beta^s=\xi|_H$. It has at most $|s|^{\omega(d)}$
neighbors per row and $|r|^{\omega(d)}$ per column by cyclicity
at each $p$. As in [the orbit calculation](RELATIVE_PHASE.md#why-the-phase-helps),
translate the numerator $j$ to $jt$ and average over $t\in H$
inside that block. The unit multiplier becomes
$$
             \frac1{|H|}\sum_{t\in H}
               (\alpha\bar\beta)(t)e(2jt/d).
$$
Its absolute value factors into the local averages of (17).
Their frequencies are nonzero since $p$ is odd, $j$ is a
unit and the CRT multiplier at $p$ is a unit. The block norm
is bounded by the supremum of this magnitude by Parseval.
Cauchy–Schwarz over the retained blocks costs only
$|rs|^{\omega(d)/2}=X^{o(1)}$.

If $\prod h_p\ge X^\epsilon$, take $\delta=\epsilon/2$
for $0<\epsilon<1$ (larger thresholds are vacuous eventually).
The primes where $h_p<p^\delta$ contribute at most
$d^\delta\le X^{\epsilon/2}$ for large $X$. Hence the product
of the other primes is at least $X^{\epsilon/2}$. Multiplying
the savings in (17) gives a power of $X$ even after the
$O_\delta(1)^{\omega(d)}$ factors.

Finally split the mask in (15) according to exact local
orders. Use Möbius inversion in each $n_p$ to deduce it from
divisibility conditions. Passing to a divisor increases the
subgroup size, preserving the saving. Both the number of
profiles and the inversion cost are bounded by
$\prod_{p\parallel d}\tau(p-1)=X^{o(1)}$, using
$\tau(n)\ll_\nu n^\nu$ for every $\nu>0$ and
$\omega(d)=o(\log X)$. This proves (15).
Other divisibility masks are contractions on **any** input
matrix, being averages of diagonal unitary row and column
multipliers with scalar phases. This proves the simultaneous
version by inversion and a union bound over a fixed list.

Apply (15) with (5) as separate projections of the two inputs.
The total squared norms with the $\varphi(d)$ factor, integrated
and summed on a dyadic denominator block in (4), are each
$O(X L^{O(1)})$ by the overlap estimate of Section 2. Thus
(15) costs $o(1)$ in normalized (4), even after summing all
boxes. This step requires the **complete** numerator sums,
which is why the switch matters.

## 7. Remaining estimate and checks

For $v=.465$ it suffices to show
$$
                       \liminf \mathcal R_{.465}\ge-.00013.
                                                                    \tag{18}
$$
For instance, on a prime denominator $d\asymp\sqrt X$, both
characters in (5) are nonprincipal. Even after (16), a large
set of pairs with large relative order can remain. A bound on
the full matrix alone has a limitation. The matrix without
restrictions is unitary, representing multiplication by
$e(2j/d)$ in an orthonormal basis. At a prime, removing the
principal row and column leaves norm one for $d>3$, by
restricting to vectors orthogonal to the principal coordinate
both before and after the unitary map. By (15) the order
deletions still leave norm $1-o(1)$. Therefore a uniform
operator norm saving on that remaining matrix is impossible.
A further estimate must use the actual inputs or their
dependence across denominators. One specific question is
whether the phase from the quotient Gauss sum cancels when
weighted by the products of the three prime sums on each
side, first at prime moduli with quotient order above
$(d-1)X^{-0.001}$. Controlling just prime moduli would
still leave the composite moduli in (4).

[OddPhases.lean](BitstringSieve/OddPhases.lean) checks 23
finite results, including the weighted inequalities, the
two mark cases, the mixed endpoint, (17) and the threshold
arithmetic. The [checks](checks/test_odd_phases.py) include
the outward cell sums, exact divisor switching, finite complex
subgroup sums and order projections. The analytic estimates,
uniformity arguments and external distribution and subgroup
theorems are outside Lean. No zero hypothesis or varying-gap
estimate is used in the reduction.
