# The correction when the two Möbius cutoffs overlap

The [two sign calculation](POSITIVE_PAIRS.md) suggests a
tempting change. Away from a divisor interval the signed weight
can be written as $C(m) S_T(m) S_B(m)$ on members with a small
prime. Taking the two sums equal would make this a square.
The previous comparison uses **strictly separated** exponents.
Can one average them with the same smooth weight and retain the
comparison?

For this particular change there is an explicit main term to
subtract. Its size can be much larger than the prime-pair count.
The calculation below permits independent profiles at the two
positions, and either order of the two cutoffs within a position.

## 1. Statement

Keep the notation of [the wider cutoff](POSITIVE_PAIRS.md#1-the-comparison-and-the-signs).
In particular $X<n\le2X$, $h>0$ is fixed and even, $L=\log X$,
$\lambda(d)=\log d/L$, $W=X^{0.62}$, and the star requires
$n(n+h)$ squarefree and free of primes through $Y=\exp(\sqrt L)$.
Use fixed real $C^3$ functions $A,B$ on $[0,\infty)$ that vanish
from $R$ onwards, with $0<R\le0.01$ and $A(0)=B(0)=1$.
Define
$$
 \begin{aligned}
 C(m)&=\tfrac12\#\{xy=m:\ x,y\le W\},\\
 E_A(m)&=\sum_{d\mid m}(\mu*\mu)(d)A(\lambda(d))C(m/d),\\
 S_B(m)&=\sum_{d\mid m}\mu(d)B(\lambda(d)),\\
 K_{A,B}(m)&=\left(P(m)-D(m)+E_A(m)\right)S_B(m),\\
 D(m)&=\sum_{d\mid m,\ dW<m}\mu(d).
 \end{aligned}                                                    \tag{1}
$$
In this note subscripts on $E,S,K$ denote **functions**.
For example $A(x)=\int_x^R g(u)\,du$ averages the first
sharp cutoff against $g$ of integral one. Using $A=B$ in
(1) averages two sharp cutoffs **independently**, including
the order not covered by the earlier comparison.

Put $c=2(0.62)-1=0.24$ and define
$$
 \boxed{\quad Q(A,B)=
    \tfrac12\int_0^R x\, B''(x)\big((c+x)A(x)\big)''\,dx .\quad}    \tag{2}
$$
Take one pair of profiles at each member, writing $K_i,Q_i$
for the results. Then
$$
 \boxed{\quad
   \sum_* K_1(n) K_2(n+h)
     =\Pi_h(X)+\mathfrak S_h\frac{X}{L^2}
                   (Q_1+Q_2+Q_1Q_2)+O(X/L^{5/2}).
 \quad}                                                          \tag{3}
$$
All constants here may depend on the fixed profiles and the
gap. With one of the $K_i$ replaced by $P$, put the corresponding
$Q_i=0$. No prime-pair asymptotic is used.

Three consequences clarify the role of the two cutoffs.

* If the derivatives of the two profiles are supported in
  disjoint intervals then $Q(A,B)=0$, **in either order**.
  Thus even a multiplier $B$ which stays one until after $A$
  vanishes works at leading order.
* On the diagonal, $Q(A,A)\ge(c-R)/R^2\ge2300$.
  If both members use diagonal profiles, the correction in
  units of $\mathfrak S_h X/L^2$ is at least **5,294,600**.
  Section 4 gives a proof and an example.
* The gap conjecture with main constant one is equivalent to
  the asymptotic for the left side of (3) with leading
  coefficient $(1+Q_1)(1+Q_2)$ in those units, understood
  additively if a factor is zero. In particular a relative
  estimate that deteriorates as the profiles narrow may miss
  the entire prime-pair term.

On a member with a prime through $X^R$ and no divisor in
$[m/(X^R W),m/W)$, the [central divisor identity](POSITIVE_PAIRS.md#33-any-number-of-primes-through-t)
gives $D=0$ and $C(m)=\tau(d) C(m/d)$ for every divisor
$d\le X^R$. Consequently $K_{A,A}=C S_A^2$ there. When
there is no prime through $X^R$, the weight agrees with
the nonnegative case of that same calculation. The change
to a square has therefore removed one source of pointwise
negative signs, but it has also introduced the correction
in (3).

## 2. Keeping the full main term in the marked count

Write $V=\prod_{p\le Y}(1-1/p)$, let $r(j)$ be the indicator
of no prime through $Y$ (including $r(1)=1$), and set
$M=\mu r$, $M_2=M*M$. Here and below convolution of arithmetic
functions is Dirichlet convolution. Put $Z_{A,B}=K_{A,B}-P$.
Since $S_B(p)=1$ on the primes being counted,
$Z_{A,B}=(E_A-D)S_B$.

The following one-member density for $Z_{A,B}$ includes
the roughness factor at that member. At real $m\in[X,3X]$
put $F_m(x)=(2\log W/L-\lambda(m)+x)A(x)$. The density is
$$
 \begin{split}
 H_{A,B}(m)=\frac{V^2L}{2}
    \sum_{\substack{d\ {\rm squarefree}\\r(d)=1}}
       \frac{\mu(d)B(\lambda(d))}{d}
        \sum_{u\mid d}(\mu*\mu)(u)\tau(d/u)
        \sum_{j\ge1}\frac{M_2(j)}j F_m(\lambda(uj)).
 \end{split}                                                     \tag{4}
$$
The profiles keep every sum finite. With $\simeq$ denoting
errors $O_N(X/L^N)$ for every fixed $N$, the arithmetic
comparison is
$$
 \begin{aligned}
 \sum_* Z_1(n) Z_2(n+h)&\simeq\mathfrak S_h\int_X^{2X}
                                  H_1(m)H_2(m+h)\,dm,\\
 \sum_* Z_1(n)P(n+h)&\simeq\mathfrak S_h\int_X^{2X}
                                     H_1(m)\frac{dm}{\log(m+h)} .
 \end{aligned}                                                    \tag{5}
$$
The analogous mixed formula holds with the positions exchanged.

Here is the derivation, in particular the change needed when
the prescription on $d$ is as long as the cutoff in $E_A$.
Use the [prescribed-divisor calculation](INTEGER_MARKS.md#71-changes-to-the-proof)
with small parts one and with both the prescribed divisor
and the short argument of $E_A$ at most $X^{0.01}$.
The [rectangle and prime progression estimates](POSITIVE_PAIRS.md#2-checking-the-wider-cutoff)
are still valid at equal exponents. The bounds for the
two ordinary rounding exponents are $0.78+o(1)$ and
$0.985+o(1)$, the short prime modulus has exponent at most
$0.39+o(1)$ and the free-sum outer modulus at most
$0.02+o(1)$. The coefficients $A,B$ are bounded and
depend only on the indicated outer factors. Freezing the
start interval costs arbitrary log powers as before. In
restoring the model one can undo the freezing since the
logarithm in (4) changes by $O(L^{-J})$ on relative mesh
$L^{-J}$ and all absolute harmonic masses cost fixed
log powers.

The model of $D S_B$ vanishes as before since the cutoff
for its residual Möbius sum is at least $X^{0.37}$. For
$E_A S_B$, write $d=u x_0 y_0$ according to how the prescribed
divisor splits between the short argument and the two free
factors. The short argument is $u j$. The free harmonic sum
in [equation (4) of the marked calculation](INTEGER_MARKS.md#3-vanishing-of-the-separate-harmonic-models)
is $V\log(W^2 u j/m)$ to arbitrary log accuracy. Its lower
endpoint is at least $X^{0.36}$, uniformly. The choices of
$x_0,y_0$ give $\tau(d/u)$. Include the prescribed density
$1/d$, the coefficient $\mu(d)B(\lambda(d))$, the factor
one half, and one further $V$ for the remaining member
being rough. This gives (4). In particular we have **kept**
the $M_2(j)$ sum, as $X^R/u$ need no longer be a fixed
positive power. No vanishing estimate at that endpoint is
used. Removing shared prime restrictions above $Y$ costs
only a log power times $\sum_{p>Y}p^{-2}$ in the model.
The two-member density has the factor $\mathfrak S_h$
in (5) by the same marker products as for ordinary and
mixed pairs in the [integer comparison](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).

## 3. Evaluating the density

Write $d=uv$. On squarefree $d$,
$$
     \mu(d)(\mu*\mu)(u)\tau(v)=\tau(u)(\mu*\mu)(v).
$$
Allow unrestricted rough $u,v$ on the right, with $M_2(v)$
in place of $(\mu*\mu)(v)$. The cost of a repeat or shared
prime above $Y$ is negligible after all harmonic sums, by
the same $p^{-2}$ bound. For functions of $x\ge0$ put
$$
   (\mathcal M f)(x)=\sum_{j\ge1}\frac{M(j)}j f(x+\lambda(j)).
$$
The square of this operator uses $M_2$. Thus (4) becomes,
up to $O_N(L^{-N})$ for every fixed $N$,
$$
    \frac{V^2L}{2}\sum_u\frac{r(u)\tau(u)}u
        (\mathcal M^2 B)(\lambda(u))
        (\mathcal M^2 F_m)(\lambda(u)).                           \tag{6}
$$
The shared factor is now $u$ alone.

### 3.1. The signed operator

For $C^3$ functions supported in $[0,R]$ on the half-line,
uniformly for $x\ge0$,
$$
            (VL)^2\mathcal M^2 f(x)=f''(x)+O_f(L^{-1/2}).          \tag{7}
$$
To verify this let $U(y)=\sum_{j\le e^y}\mu(j)/j$ for $y\ge0$.
The [Mertens estimate and partial summation](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
give $\int_0^\infty(1+y)|U(y)|\,dy<\infty$ and
$\int_0^\infty U(y)\,dy=1$. The last identity follows by
integrating to $Y'$ and using
$\sum\mu(j)\log j/j=-1$ together with $Y'U(Y')\to0$.

Give each integer $a$ with primes at most $Y$ probability
$V/a$, including the unit. This is a probability law by the
finite Euler product, and
$$
     \mathbb E\lambda(a)=\frac1L\sum_{p\le Y}\frac{\log p}{p-1}
                           \ll L^{-1/2}.
$$
By $M=\mu*\mathbf1_{P^+\le Y}$ and partial summation,
$$
  VL\mathcal M f(x)=-\mathbb E_a\int_0^\infty
                U(y) f'(x+\lambda(a)+y/L)\,dy .
$$
Apply this twice with independent $a$'s. Replacing the
shifted $f''$ by $f''(x)$ costs $O_f(L^{-1/2})$ by the
first absolute moment of $U$ and the mean just computed.
This proves (7), including the contributions at the unit.

### 3.2. The positive factor

For Lipschitz $f$ supported in $[0,R]$ one has
$$
  \frac1{(VL)^2}\sum_{u\ge1}\frac{r(u)\tau(u)}u f(\lambda(u))
             =\int_0^R x f(x)\,dx + O_f(L^{-1/2}).                \tag{8}
$$
In fact let $\nu$ assign mass $r(j)/(jVL)$ at $\lambda(j)$.
Adding an independent $\lambda(a)$ of the preceding law gives
mass $1/(jL)$ at $\lambda(j)$ for **all** positive integers $j$,
by unique factorization into the smooth and rough parts.
The latter measure integrates $f$ to $\int f+O_f(1/L)$ by
harmonic summation. The mass of $\nu$ on any fixed compact
interval starting at zero is bounded. Indeed the added shift
is at most one with probability at least one half eventually,
so compare with the all-integer mass on the interval extended
by one. Thus removing the shift costs $O_f(L^{-1/2})$ by
the Lipschitz bound. Apply this twice to the additive convolution
$\nu*\nu$, using $r*r=r\tau$ on the arithmetic side. This
proves (8).

Combining (6)–(8) gives, uniformly,
$$
  H_{A,B}(m)=\frac1{2L}\int_0^R x B''(x) F_m''(x)\,dx
                           +O(L^{-3/2})
            =Q(A,B)/L+O(L^{-3/2}).                              \tag{9}
$$
Here $2\log W/L-\lambda(m)=c+O(1/L)$ and all the smooth
norms used are uniform. Inserting (9) in (5) and expanding
the product of the two $K=P+Z$ gives (3).

## 4. Why equal profiles are costly

On putting $B=A$ in (2), integration by parts gives
$$
     2Q(A,A)=\int_0^R x(c+x)(A'')^2\,dx
                       -\int_0^R (A')^2\,dx .                   \tag{10}
$$
Indeed $2xA''A'=x((A')^2)'$ and its boundary term vanishes.
Write $E=\int_0^R x(A'')^2\,dx$. Since $A'(R)=0$,
Cauchy's inequality gives $|A'(x)|^2\le E\log(R/x)$
for $0<x<R$. Hence $\int_0^R (A')^2\le RE$. Also
$\int_0^R x A''(x)\,dx=A(0)=1$, so $E\ge2/R^2$ by
a second Cauchy inequality. Thus
$$
                    Q(A,A)\ge (c-R)/R^2.
$$
This bound needs no monotonicity assumption. For an example
take $R=0.01$ and on $0\le z\le1$ let
$$
           A(Rz)=1-35z^4+84z^5-70z^6+20z^7 .
$$
It extends by zero to the right with three continuous
derivatives. Direct polynomial integration gives
$Q(A,A)=6685000/429$.

This also quantifies a failure of interchanging limits.
For smooth probability densities supported in $(0,R)$,
the two independently sampled sharp cutoffs are distinct
with probability one. A limiting formula valid separately
at distinct cutoffs would require integrable uniform error
control to pass through this averaging. The nonzero term
(10) rules out deducing a zero correction for the average
by simply omitting the diagonal.

## 5. Overlap with zero correction

There is freedom beyond changing the order of the profiles.
Choose $0<a<b<R$ and let $A$ be one through $a$ and zero
from $b$ onwards, with any $C^3$ transition. Put
$F(x)=(c+x)A(x)$. By two integrations by parts,
$$
          \int_a^b F''(x)\,dx=-1,\qquad
          \int_a^b x F''(x)\,dx=c .
$$
It follows that **any multiplier with $x B''(x)$ proportional
to $c+x$ on $[a,b]$ gives $Q(A,B)=0$**.
Here is a monotone convex choice. Let $\psi$ be a
nonnegative smooth function supported inside $(0,R)$
and equal to one on $[a,b]$. Set
$$
 B(x)=\frac{\displaystyle\int_x^R (u-x)\frac{c+u}{u}\psi(u)\,du}
             {\displaystyle\int_0^R(c+u)\psi(u)\,du}
                 \quad(0\le x\le R),
$$
extending by zero. The normalization is $B(0)=1$.
It is strictly decreasing throughout the transition of $A$,
and the two derivative supports overlap. Formula (3) for
these choices gives a transfer with error $o(X/L^2)$
and **no extra main term**.

One useful sign property of this $B$ is that $S_B(m)\ge0$
on squarefree members with at most two primes through
$X^R$. In the two-prime case the multiplier is
$1-B(x)-B(y)+B(x+y)$, where $x,y$ are the exponents
of the two small primes. This is the integral of
$B''(s+t)$ on $[0,x]\times[0,y]$. With one prime use
monotonicity. There is no general sign conclusion for
$K_{A,B}$ itself. The first factor in (1) is still signed.

## 6. How close can the profiles be to a square?

Two convex profiles can have zero correction. Fix
$0<a<b<R$. Take any nonnegative smooth densities of
integral one supported inside $(a,b)$ and $(b,R)$
respectively. For each density $g$ use the profile
$$
      P_g(x)=\int (1-x/u)_+\,g(u)\,du .
$$
Here $P_g$ denotes a function on exponent space, unrelated
to the prime indicator. Both profiles are decreasing and
convex. Use the first for $A$, the second for $B$. Then
$B''$ is zero through $b$ while $((c+x)A)''$ vanishes from
$b$ onwards. Hence $Q(A,B)=0$ exactly. In particular both
$S_A,S_B$ are nonnegative on inputs with at most two primes
through $X^R$. Away from the central divisor strip the full
weight is nonnegative on these inputs by the argument after
(3).

These profiles may be arbitrarily close in the uniform norm.
Concentrate the first density just to the left of $b$ and
the second just to its right. Both profiles converge uniformly
to $(1-x/b)_+$. With $\epsilon=\|A-B\|_\infty$, one has
$$
           S_A(m)S_B(m)\ge-\epsilon^2\tau(m)^2/4
$$
by completing the square. For any fixed factor count this
makes the negative part arbitrarily small *per member*
off the strip. Summing this bound uniformly over the
arithmetic sample at the required scale is a separate issue.
In particular the derivatives of the profiles are not
uniformly controlled in this limit.

There is also a limitation on imposing more derivative signs.
Suppose $A''$ and $B''$ are both nonnegative and nonincreasing.
These are natural sufficient conditions to obtain nonnegative
divisor sums through three small primes, by integrating
$-A'''$ and $-B'''$ over the three corresponding intervals.
But they imply
$$
              Q(A,B)\ge(c-2R)/R^2 .
$$
Indeed $-A'(x)\le(R-x)A''(x)$, so
$((c+x)A)''\ge(c-2R)A''$. Since both second derivatives are
nonincreasing, their covariance for the probability measure
$2x\,dx/R^2$ is nonnegative. This follows by integrating
$(A''(x)-A''(y))(B''(x)-B''(y))\ge0$ over two independent
points. Each single integral against $x\,dx$ equals one.
Thus $\int x A''B''\ge2/R^2$, proving the bound.
This rules out zero correction under the stated derivative
conditions. It does not characterize all profiles having
nonnegative sums on three primes.

## 7. A large discrepancy against a genuine neighboring prime

One can locate the failure of uniformity in Section 6 on
the actual arithmetic sample. Fix $0<b<R$. For
$0<\epsilon<\min(b/2,R-b)$ use densities as above supported
inside $(b-\epsilon,b)$ and $(b,b+\epsilon)$ respectively.
Write $A_\epsilon,B_\epsilon$ for the resulting profiles,
suppressing subscripts on the right below. Set
$$
      J_\epsilon=K_{A,A}-K_{A,B}
              =(P-D+E_A)(S_A-S_B).
$$
Then $\|A-B\|_\infty\ll_b\epsilon$, and both Lipschitz
constants are at most $2/b$. Yet in either orientation
$v,w$ of $n,n+h$,
$$
 \frac{L^2}{\mathfrak S_h X}\sum_* P(v)J_\epsilon(w)
      = Q(A,A)+o_\epsilon(1),\qquad
       Q(A,A)\ \ge\ \frac{c-R}{2b\epsilon}.                     \tag{11}
$$
This follows from (3) with one prime, since the off-diagonal
correction vanishes. For the lower bound apply the proof of
(10) with $\int xA''(x)\,dx=1$ supported in $(b-\epsilon,b)$.
The integral of $x$ on that interval is at most $b\epsilon$.

In contrast, for every integer $k\ge1$ and sufficiently
large $X$ depending on $k$,
$$
 \boxed{\quad
   \frac{L^2}X\sum_{\substack{*\\\omega(w)\le k}}
                      P(v)|J_\epsilon(w)|
           \ll_{b,h} k^2\,32^k\sqrt\epsilon .\quad}              \tag{12}
$$
In particular take $k=\lfloor\log(1/\epsilon)/(8\log 32)\rfloor$
for small $\epsilon$. In the order $X\to\infty$ followed by
$\epsilon\to0$, this entire low-count contribution tends to
zero. The positive signed difference of size at least a
constant times $1/\epsilon$ in prime-pair units must come
from members with **more** factors than this. This compares
two weights on the same starts. It does not assert such
growth for the off-diagonal weight by itself.

Here is a proof of (12). Put $u=\lambda(P^-(w))$.
Pair divisors with and without the smallest prime.
The common Lipschitz bound and, separately, uniform closeness
give
$$
       |S_A(w)-S_B(w)|\ll_b 2^k\min(u,\epsilon)
                                      \le 2^k O_b(\sqrt{u\epsilon}).
$$
The first factor of $J_\epsilon$ is $O(4^k)$ by assigning
each prime to one of four factors in $E_A$.

Group starts by $2^{-j-1}<u\le2^{-j}$ for $j\ge0$, with
$1<u\le2$ placed in group zero. Put $\nu=1/(1000k)$.
The product $d$ of the primes of $w$ through $X^\nu$
is at most $X^{1/1000}$. Its prime factors are all above
$X^{2^{-j-1}}$ as well as $Y$. For this fixed $d$ the
number of starts is
$$
                 \ll_h \frac{k^2 X}{dL^2}.
$$
Indeed write $w=dm$ and sieve $m$ and $dm\pm h$ through
$X^\nu$ by the [short square upper bound](EVEN_PAIRS.md#33-the-upper-sieve)
as in [the two-form estimate](POSITIVE_PAIRS.md#52-removing-the-second-interval-in-the-negative-family).
For primes of $d$ there is only one forbidden residue,
which costs $O(1)$ in the product since $d$ is $Y$-rough.
The square level $X^{1/20}$ suffices uniformly as
$2\nu\le0.002$, and rounding is absorbed.

The sum of reciprocals of the permitted primes of $d$
is at most $j\log 2+O(1)$ by Mertens' estimate, uniformly
on the nonempty bands. Allowing all squarefree products
of at most $k$ such primes costs at most
$$
       4^k \prod_{\ell\ \mathrm{permitted}}
                       (1+1/(4\ell))\ll 4^k 2^{j/4}
$$
in the reciprocal sum. Multiply by $\sqrt u\ll 2^{-j/2}$
and sum the geometric series. The other factors give
$8^k\sqrt\epsilon$, which proves (12).

### 7.1. A single limit with growing factor count

For a concrete rate let $g$ be a fixed nonnegative smooth
density supported inside $(0,1)$, with integral one. Take the
two densities in Section 6 to be
$\epsilon^{-1}g((b-u)/\epsilon)$ on the left and
$\epsilon^{-1}g((u-b)/\epsilon)$ on the right, with
$$
       \epsilon=L^{-1/8},\qquad k=\lfloor(\log L)/100\rfloor .
$$
For these choices the off-diagonal transfer still holds
with error $o(X/L^2)$ even if used on **both** members.
At a genuine neighboring prime there is the asymptotic
$$
 \boxed{\quad
   \sum_{\substack{*\\\omega(w)> k}} P(v)J_\epsilon(w)
      \sim \frac{c+b}{2b}\left(\int_0^1 g(u)^2\,du\right)
                    \frac{\mathfrak S_h X}{L^{15/8}} .\quad}     \tag{13}
$$
This is a signed sum for a **difference** of smooth weights.
The unknown prime-pair term cancels from it.

To check the uniformity, first note that (4)–(6) only used
unit bounds on the profiles. All their arguments are log
sizes of outer factors, independent of the free variable
in a progression. The changes from freezing the start
interval affect the inequalities for the free factors and
the single log in $F_m$, with no change to the profile
arguments. In (7) the error depends at most linearly on
the supremum of the third derivative. The first, second
and third derivatives of either profile and of $F_m$ are
respectively $O_b(1)$, $O_{b,g}(\epsilon^{-1})$ and
$O_{b,g}(\epsilon^{-2})$ by differentiation of the ramps.
Thus the two normalized operator errors in (6) are
$O_{b,g}(L^{-1/2}\epsilon^{-2})$ apiece, while the
approximated terms are $O_{b,g}(\epsilon^{-1})$. The
normalized positive measure in (8) has bounded mass on
$[0,R]$. Its error on the product of second derivatives
is $O_{b,g}(L^{-1/2}\epsilon^{-3})$ by the Lipschitz proof.
The substitution of $c$ costs $O_{b,g}(L^{-1}\epsilon^{-2})$.
Consequently (9) gives
$$
                L H_{A,B}=Q(A,B)+O_{b,g}(L^{-1/8})
$$
also on the diagonal. For the mixed transfer against $P$
the replacement of $\log v$ by $L$ costs at most
$O_{b,g}((1+|Q|)/L)$ in prime-pair units. The off-diagonal
choice has $Q=0$, and on the diagonal (10) gives
$$
 Q(A,A)=\frac{c+b}{2b\epsilon}\int_0^1 g(u)^2\,du+O_{b,g}(1)
$$
by $A''(x)=g((b-x)/\epsilon)/(x\epsilon)$ on the
transition interval. These bounds prove (13) with the
factor count unrestricted.

Finally (12) is uniform for $k\le\log L$ at large $X$.
In its proof $\nu L$ still tends to infinity, the product
$d$ is $Y$-rough, and the same sieve level works. All
nonempty bands have $2^{-j}L\ge\sqrt L$, so the harmonic
bound on the primes of $d$ is uniform too. For our $k$,
$k^2 32^k\sqrt\epsilon\ll(\log L)^2
L^{(\log 32)/100-1/16}=o(1)$. The entire discarded part
is $o(X/L^2)$ even in absolute value. This proves (13).
An [extension to two large factor counts](TWO_LARGE_COUNTS.md)
proves a signed asymptotic for the product of two such
differences and a transfer with different choices for low and
high factor counts.

[Lean](BitstringSieve/ProfileBias.lean) checks the finite
factorization, normalization and inequalities after the
integral bounds. The [exact tests](checks/test_profile_bias.py)
include the local signs, the square identity and the
polynomial example. The asymptotic and calculus arguments
remain outside Lean. Equation (3) isolates an explicit bias
in this approach to the fixed-gap problem. The original
prime-pair term remains unknown.
