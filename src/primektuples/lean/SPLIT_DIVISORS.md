# Both Möbius arguments above the previous square

There is extra room in the [inverse-sum argument](ROUGH_INVERSE.md#53-type-ii)
when we can choose how to factor one divisor. This note
uses that freedom on the part of (1) in that note where
**both** $d,e$ exceed $X^{0.571}$. There is no overlap
with the unequal ranges deleted there.

Here are two consequences at gap two. They are analytic
arguments outside Lean, using the same
[Deshouillers–Iwaniec estimate](https://arxiv.org/pdf/1706.04593#page=5)
and no November 2026 preprint.

1. In $X^{0.571}<d,e\le X^{0.59}$ one can discard
   every term for which **either** divisor has exactly
   one or two prime factors in $(X^{0.181},X^{0.229}]$.
   This changes the signed sum by $O_A(X/L^A)$ for
   every fixed $A>0$. There can be three such primes,
   and this assertion keeps that case.
2. On the same square one can instead confine the
   **discrepancy from the model** to a set where
   **neither** divisor has *any* divisor in
   $[X^{0.182},X^{0.228}]$, including composite ones.
   There is a computable subtraction in this version.
   Both results extend to squares with upper exponent
   arbitrarily close to $3/5$ from below, with the
   factor window shrinking towards exponent $1/5$.

[Section 6](#6-the-three-prime-exception-gives-a-nonzero-main-term)
computes a nonzero main term from the three-prime
exception in the first assertion. This term would be
lost if all prime counts in the window were treated
the same.

A [further calculation](QUARTER_FACTORS.md) isolates
three prime configurations on the smaller square
of exponents $(0.571,0.580]$ and gives another
expression using only short arithmetic coefficients.

## 1. The factor window

Write $l=0.571$, $l<U<3/5$, and put
$I=(X^l,X^U]$. Choose fixed constants
$$
     2U-1<\alpha<\beta<2-3U,\qquad 2\beta<l.                     \tag{1}
$$
Consider the sum on retained starts from
[Section 1](ROUGH_INVERSE.md#1-what-is-left-at-gap-two)
$$
 S(F,G)=\sum_{X<n\le2X}^{*}
  \sum_{\substack{d\mid n,\ e\mid n+2\\d,e\in I}}
       F(d)G(e)\log(n/d)\log((n+2)/e).
$$
All coefficients are supported on squarefree integers
without prime factors through $Y=\exp(\sqrt{\log X})$,
and are bounded by a fixed divisor power. Keep the
notation $L,V,M,\mathfrak S$ of the preceding note.
Define
$$
  H_F(t)=\sum_{d\in I}\frac{F(d)}d\log(t/d),\qquad
  Q(F,G)=\mathfrak S V^2\int_X^{2X}H_F(t)H_G(t+2)\,dt .
$$
Write $\simeq$ for errors $O_A(X/L^A)$ for every fixed
$A$. If $F$ has a separated factorization
$$
           F(d)=\sum_{ab=d} f(a)g(b),\qquad
           X^\alpha\le a\le X^\beta ,                            \tag{2}
$$
with divisor-bounded factors, then
$$
                         S(F,G)\simeq Q(F,G).                    \tag{3}
$$
The formula is only required on $I$, and may be
specified separately on a fixed number of subintervals.
One may also take a sum of such factorizations with
total absolute scalar coefficients $O(L^C)$ and uniform
divisor bounds. We allow (2) to fail on nonsquarefree
rough $d$, provided its right side is divisor bounded
there up to log powers and vanishes on nonrough inputs.
The same result holds on interchanging the sides.

To verify (3), follow [Sections 5 and 6](ROUGH_INVERSE.md#5-counting-with-an-extra-residue-class).
The squarefree error is negligible on rough starts.
In the harmonic model, nonsquarefree rough inputs cost
at most $L^{O(1)}\sum_{p>Y}1/p^2$ in the coefficient
by Euler products. Use (2) before the small-prime
expansion. There is only a Type II estimate, since
we already have the factors. For $D=X^x$, $E=X^y$
the frequency length has exponent $j=x+y-1$ up
to arbitrarily small losses. With $A=X^a$ the
length of the first factor, (12) of the previous
note saves a power if
$$
         j<a,\qquad 2j+a<\min(x,y),\qquad 2a\le x .
$$
Indeed $j\le2U-1$ and
$\min(x,y)-2j=2-x-y-\max(x,y)\ge 2-3U$.
The inequalities follow from (1), allowing for
dyadic rounding. The sieve markers have size
$X^{o(1)}$ and the remaining argument gives precisely
$Q$, removing coprimality from the model with the
same negligible cost as before.

## 2. A deletion with zero model term

Take $U=0.59$, $\alpha=0.181$, $\beta=0.229$.
More generally impose (1) and $4\alpha>U$.
Let $j(d)$ count the distinct primes in
$(X^\alpha,X^\beta]$ dividing $d$. It is at most
three. Then
$$
       \mathbf1_{j(d)\in\{1,2\}}=j(d)-\binom{j(d)}2 .
$$
Let $F(d)$ be $M(d)$ times this indicator. For the
term $j(d)$ in (2) take $a$ a prime of the window,
with $f(a)=-1$, and $g=M$. For $\binom{j(d)}2$
take the same $f$ and $g(b)=M(b)j(b)/2$.
Each formula is exact on squarefree inputs.

We have $H_F(t)\ll_A L^{-A}$. For a single distinguished
prime $p$ use the harmonic estimate
[(6) in the preceding note](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
on $d/p$ after dropping the coprimality with $p$.
For two distinguished primes $p<q$ use it on $d/(pq)$.
The lower endpoint is at least $X^{l-2\beta}$, a fixed
power by (1). In both cases $\log(t/d)$ is a constant
minus the log of the remaining variable, so both signed
harmonic bounds apply. Coprimality errors require a
repeated prime above $Y$ and the outer prime harmonic
sums are at most logarithmic. Thus (3) gives
$S(F,G)\simeq S(G,F)\simeq0$ for arbitrary permitted
$G$. Subtract the union by inclusion-exclusion:
$$
                  S(M,M)\simeq S(M-F,M-F).                       \tag{4}
$$
A third distinguished prime would allow the remaining
variable to be one. This is the reason for the precise
choice of indicator. For $U$ close to $3/5$, (1) and
$4\alpha>U$ hold on a sufficiently small open window
about $1/5$.

## 3. Covering arbitrary factors with slack

Let $0<2\epsilon<\beta-\alpha$. We construct a
set $\mathcal G$ of squarefree rough $d\in I$ such
that
$$
 \begin{aligned}
 \{\exists a\mid d:\ X^{\alpha+\epsilon}\le a\le X^{\beta-\epsilon}\}
    &\ \Longrightarrow\ d\in\mathcal G\\
    &\ \Longrightarrow\
       \{\exists a\mid d:\ X^\alpha\le a\le X^\beta\}.
 \end{aligned}                                                    \tag{5}
$$
In this display $d$ is understood to be in the given
squarefree rough domain. Moreover $M\mathbf1_{\mathcal G}$
has the separated form in Section 1. This last assertion
needs care because an integer can have many eligible
divisors.

Fix $0<\rho<\epsilon/4$. Call the primes exceeding
$X^\rho$ large. There are at most $J=\lceil U/\rho\rceil$
such primes in $d$. Partition their log exponents and
the exponent of $d$ into bins of width at most
$\delta=\epsilon/(4J+4)$. Fix a bin for $d$ and the
count of large primes in every prime bin. This gives
finitely many cells, with a bound independent of $X$.
In one cell consider each vector of counts of a
subcollection of those primes. Write $a_0$ for the
product of the subcollection, $b_0$ for the product
of the other large primes and $s_d=d/(a_0b_0)$.

Use only the bin endpoints to test whether
$$
  \text{upper bound for }\log a_0/L\le\beta,\qquad
  \text{lower bound for }\log(d/b_0)/L\ge\alpha .                 \tag{6}
$$
Use the sums of upper prime endpoints for products
and the lower endpoint for $d$ in the second test.
Take the first successful vector in a fixed order
for the whole cell. If there is none, omit the
cell from $\mathcal G$. Otherwise include it.
If $d$ has a divisor in the smaller window of (5),
the vector from its large prime factors passes (6)
because either bound loses at most $(J+1)\delta$.
Conversely a success guarantees $a_0\le X^\beta$
and $a_0s_d\ge X^\alpha$ for **every** assignment
of the indicated large primes.

Here is the separated sum for one successful cell.

* If $a_0\ge X^\alpha$, take $a=a_0$ and $b=b_0s_d$.
  There are no small primes on $a$.
* Otherwise multiply $a_0$ by the small primes of
  $s_d$ in increasing order until first reaching
  $X^\alpha$. Take this product for $a$, with
  $b=d/a$. Then $a<X^{\alpha+\rho}<X^\beta$.

In the second case the tests on $a$ itself require
at least one small prime, $a\ge X^\alpha$ and
$a/P<X^\alpha$, where $P$ is the largest small prime
of $a$. The only extra joint test is
$P< P'$ for the smallest small prime $P'$ of $b$,
taking $P'=\lfloor X^\rho\rfloor+1$ if absent.
This comparison separates at total absolute cost
$O(L)$ by the cyclic Fourier expansion of Section 4
of [the preceding note](ROUGH_INVERSE.md#4-decomposing-the-rough-möbius-sequence).
On each side impose the chosen large-prime counts
and take the coefficient $M$ of the whole factor.
For squarefree $d$ these two signs multiply to $M(d)$.
Each assignment contributes once. Divide by the
product over bins of the binomial counts of possible
assignments. That number is constant within the
cell. This proves the claimed representation. In
particular no assumption on a typical number of
smaller prime factors is involved.

## 4. The resulting discrepancy

Let $T=M\mathbf1_{I\setminus\mathcal G}$, and write
$\Delta(F,G)=S(F,G)-Q(F,G)$. Equations (3) and (5)
give
$$
        \boxed{S(M,M)\simeq S(T,T)-Q(T,T).}                       \tag{7}
$$
Indeed $Q(M,M)\simeq0$ by the harmonic estimate.
Expand $\Delta(M,M)$ into the four choices of
$\mathcal G$ or its complement on each side.
Each of the three with a good side is negligible by
(3). This proves (7). With $\epsilon=0.001$ in the
numerical example, the right side has no divisor
in $[X^{0.182},X^{0.228}]$ on either argument.
The model subtraction involves only two ordinary
one-variable harmonic sums. Its smallness has
**not** been assumed.

This is a restriction on the support of a discrepancy.
For example a prime $d$ of size $X^{0.58}$ has no
such divisor, and the same is true of a product of
two primes each of size $X^{0.29}$. Both types of
argument can still occur on each side. The estimate
also leaves the whole region above this square to
be investigated. Neither (4) nor (7) determines the
gap-two asymptotic.

## 5. An unequal rectangle reaching towards two thirds

One can also take
$$
          X^{0.49}<d\le X^{0.50},\qquad X^{0.599}<e\le X^{v},
          \qquad 0.599<v<2/3 .                                     \tag{8}
$$
This is outside the [first row of the previous deletion](ROUGH_INVERSE.md#1-what-is-left-at-gap-two).
Take
$$
        1/6<\alpha<\beta<\min(0.199,1.5-2v).
$$
For example $v=0.655$ permits $(\alpha,\beta)=(0.17,0.185)$.
One may discard the entire part of (8) on which **either**
argument has **any prime** in $(X^\alpha,X^\beta]$,
up to $O_A(X/L^A)$. The reverse orientation also holds.

Indeed Section 1 applies with different intervals for
$F,G$: the frequency exponent is at most $v-1/2<1/6$
and the upper limit on the factor exponent is at least
$2-0.50-2v$. Also $2\beta<0.49$. Thus either argument
can be the structured one. On $d$ there are at most
two window primes, since $3\alpha>0.50$, and both can
be distinguished leaving a variable of exponent
at least $0.49-2\beta>0$. On $e$ there are at most
three since $4\alpha>2/3$, and $0.599-3\beta>0$.
Consequently the full inclusion-exclusion has zero
model to arbitrary log accuracy on each side.
For the additional term $\binom{j(e)}3$ in the
structured sequence use a distinguished prime $p$
as the first variable and
$M(e/p)\binom{j(e/p)}2/3$ as the second coefficient,
with sign $-1$ on $p$. As in Section 2, the overlap
of the deletions on the two arguments is controlled
by taking the other sequence as arbitrary.

These deletions also combine with
[the whole-row tests](ROUGH_INVERSE.md#8-removing-whole-rows-regardless-of-the-other-divisor).
Discard the whole rows first. With the larger argument
structured, the coefficient on the smaller one is
arbitrary, so we can next remove all $e$ having a window
prime. The remaining $e$ sequence still has negligible
harmonic sum by subtraction. Finally on the $d$ side
the first whole-row test is just a size condition.
Every factor test in that table has upper exponent
at most $0.099<\alpha$. After distinguishing a window
prime $p$ of $d$, all such tests therefore depend
only on $d/p$ once the interval of $d$ is fixed.
Split at the finitely many size thresholds to make
this precise. Consequently (2) still holds on the
remaining $d$ rows having a window prime. Apply (3)
with $d$ structured. The model vanishes by the sum
on the $e$ side, regardless of the changed harmonic
sum on $d$. This proves the combined deletion.

The [finite checks](checks/test_split_divisors.py)
verify the numerical inequalities and the identity
of Section 2. They also enumerate all subcollections
of test lists of integer log exponents, including
multiple assignments in one bin and small primes
needed to cross the lower endpoint. They test the
multiplicities in Section 3. The analytic bound is outside
these tests.

## 6. The three-prime exception gives a nonzero main term

Return to the numerical square of Section 2, with
$(l,U,\alpha,\beta)=(0.571,0.59,0.181,0.229)$. Define
$$
      F_i(d)=M(d)\mathbf1_{j(d)=i},\qquad i=0,1,2,3.
$$
One can evaluate the signed contribution of the
**three-prime class against itself** without any
twin-prime assumption. The result is
$$
 \begin{aligned}
 S(F_3,F_3)&=\mathfrak S\, c^2 X+O(X/\sqrt L),\\
 S(F_3,F_0),\ S(F_0,F_3)&=-\mathfrak S\, c^2 X+O(X/\sqrt L),\\
 S(M,M)&=S(F_0,F_0)-\mathfrak S\, c^2 X+O(X/\sqrt L),
 \end{aligned}                                                    \tag{9}
$$
where $0.00600<c<0.00651$. Here $j$ counts only
window primes of the Möbius argument. The remaining
prime factors of that argument are unrestricted above
the roughness threshold. The first line is a **positive**
contribution of order $X$, even though restricting
just one argument to this class and leaving the other
one unrestricted gives zero to arbitrary log accuracy.
The final line does not assume separate cancellation
of $S(M,M)$.

### 6.1. The endpoint calculation

Let $f(w)\,dw$ be the image, under $w=x+y+z$, of
$$
         \frac{dx\,dy\,dz}{6xyz},\qquad
                   \alpha<x,y,z\le\beta .
$$
On $3\alpha<w\le U$ the upper bounds are automatic,
since $U-2\alpha<\beta$. In this range
$$
 f(w)=\int_{\alpha}^{w-2\alpha}
             \frac{\log((w-x-\alpha)/\alpha)}{3x(w-x)}\,dx,
                                                                    \tag{10}
$$
obtained by integrating $1/(y(w-x-y))$ first. Put
$f=0$ below $3\alpha$. The constant in (9) is
$$
   c=(1-U)f(U)-(1-l)f(l)+\int_l^U f(w)\,dw .                      \tag{11}
$$
The endpoint terms matter.

To see this, expand $\mathbf1_{j=3}=\binom j3$ and
write $d=pqr m$ with three distinguished primes.
The three signs give a minus sign. Dropping repeated
primes or intersections with $m$ in the harmonic
calculation costs $O_A(L^{-A})$ after normalization
since the primes exceed $X^\alpha$. For $X\le t\le3X$
write $\theta=\log(t)/L$ and
$$
     g_\theta(v)=\int_{l-v}^{U-v}(\theta-v-w)f(w)\,dw,
                         \qquad v\ge0 .
$$
The prime number theorem and partial summation give
$$
 V H_{F_3}(t)
      =-L V \sum_{m\ge1}\frac{M(m)}m
                    g_\theta(\log m/L)+O_A(L^{-A}).              \tag{12}
$$
Indeed for a prime of exponent in $(\alpha,\beta]$
the harmonic measure is $dx/x$ up to arbitrary log
accuracy on every subinterval. Replace one prime
sum at a time, keeping the other two coordinates
fixed or integrated. The allowed range in that
coordinate is an interval and the affine factor has
bounded variation. The other prime harmonic masses
are bounded, and the sum over $m$ costs at most a
logarithm in absolute value. The $1/6$ removes
the ordering of the three distinct primes.

Here $g_\theta$ has a bounded Lipschitz first derivative
on $[0,\infty)$ uniformly in $t$, and vanishes above
$U-3\alpha$. This follows from (10), or from the
simplex integral below. We claim
$$
          L V\sum_m\frac{M(m)}m g_\theta(\log m/L)
                         =-g_\theta'(0)+O(L^{-1/2}).              \tag{13}
$$
Use $M=\mu*\mathbf1_{P^+\le Y}$, as in
[the signed harmonic calculation](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation).
For the inner ordinary Möbius sum put
$B(t')=\sum_{b\le e^{t'}}\mu(b)/b$. The classical
Mertens estimate gives $\int_0^\infty(1+t')|B(t')|dt'<\infty$,
and $\int_0^\infty B(t')dt'=1$ by the signed log
moment. Partial summation gives, for any $v\ge0$,
$$
 L\sum_b\frac{\mu(b)}b g_\theta(v+\log b/L)
       =-\int_0^\infty B(t')g_\theta'(v+t'/L)\,dt'
       =-g_\theta'(v)+O(1/L).
$$
The smooth variable $a$ has probability weights $V/a$
and mean log exponent
$$
       \frac1L\sum_{p\le Y}\frac{\log p}{p-1}
                           \ll\frac{\log Y}L=L^{-1/2}.
$$
Averaging at $v=\log a/L$ proves (13). Differentiating
$g_\theta$ now gives
$$
                V H_{F_3}(t)=g_\theta'(0)+O(L^{-1/2})
                                  =-c+O(L^{-1/2}).
$$

The sequence $F_3$ has representation (2) using
$f(p)=-1$ on the window primes and the remaining
coefficient $M(b)\binom{j(b)}2/3$. Thus (3) gives
the first line of (9). The same calculation with
the other side unrestricted gives $S(F_3,M)\simeq
S(M,F_3)\simeq0$. The one- and two-prime union has
negligible correlation with any permitted other side
by Section 2. Subtracting these relations proves
the other two lines of (9).

### 6.2. A check on the sign and size

Put $r=w-3\alpha$. In (10) the underlying triangle
has area $r^2/2$ in $x,y$ coordinates. On it
$\alpha^2(w-2\alpha)\le xyz\le(w/3)^3$. The lower
bound follows by expanding the three nonnegative
increments over $\alpha$ and the upper by AM–GM.
Consequently
$$
       \frac{r^2}{12(w/3)^3}\le f(w)
                           \le\frac{r^2}{12\alpha^2(w-2\alpha)} .
$$
Both bounding functions increase on $[l,U]$ by
differentiation. Bound the integral in (11) between
$U-l$ times the lower bound at $l$ and $U-l$ times
the upper bound at $U$, and use the endpoint bounds
with their respective signs. This gives the stated
strict bounds on $c$ using rational arithmetic.
[The check](checks/test_split_divisors.py) includes
these inequalities. Direct numerical integration of
(10) and (11) gives $c\approx0.0062091473$, hence
$c^2\approx0.0000385535$. Only the inequalities are
needed to conclude that the bias is nonzero.

## 7. A main term inside every fixed admissible pattern

The same numerical constant occurs in the
[general remainder](ROUGH_INVERSE.md#2-a-comparison-on-one-scale-for-general-patterns)
for every admissible pattern $H$ with $k\ge2$ offsets.
Fix
$$
                 0<\gamma<1/8000 .
$$
In (4) of that note take the largest two divisors
in $(X^{0.571},X^{0.59}]$ and require the product
$Z$ of all other divisors to be at most $X^\gamma$.
The two positions are unique and the product
conditions of the remainder hold automatically.
Use the same signed log weights and the same rough
squarefree starts as there. Let $T_{33}$ be the sum
where each of the largest two has exactly three
window primes, and $T_{00}$ the sum where neither
has any. Let $T_{\rm box}$ have no window restriction
in this same region. Then
$$
 \begin{aligned}
    T_{33}&=\binom{k}{2}\mathfrak S(H)c^2 X+O_H(X/\sqrt L),\\
    T_{\rm box}&=T_{00}-\binom{k}{2}\mathfrak S(H)c^2 X
                                               +O_H(X/\sqrt L).
 \end{aligned}                                                    \tag{14}
$$
The implied constants may depend on the fixed $\gamma$.
This is a statement about one part of the remainder.
No estimate for $T_{\rm box}$ itself follows from it.

For the proof fix the unordered pair of positions,
ordered internally by offset for the calculation.
Use the [extra congruence](ROUGH_INVERSE.md#6-application-to-the-determinant-and-to-larger-tuples)
from the other divisors and small-prime markers, of
modulus $z\le X^{\gamma+o(1)}$. In the proof of (3)
only the Type II conditions are needed. With
$g=\log z/L$ they become
$$
       x+y-1+4g<a,\qquad
       2(x+y-1)+a+8g<\min(x,y).
$$
They follow from
$0.18+4\gamma<0.181$ and
$0.229+8\gamma<0.23$. Thus the power saving relative
to $X/z$ still holds, uniformly in the remaining
divisors. Their summed counting errors cost at most
a fixed log power times that saving, as before.

In the integrated model the small-prime density is
$\mathfrak S(H)V^k(1+O_H(1/Y))$. The other $k-2$
divisors with $Z\le X^\gamma$ supply
$V^{-(k-2)}$ up to any log saving: extend their box
to $3X$ in every coordinate, then in the discarded
region take the first divisor above
$X^{\gamma/(2k)}$ and use the signed harmonic estimate
on its interval. For $k=2$ this is the empty product.
So the two chosen positions have exactly the model
of Section 6 with $\mathfrak S(H)$ in place of
$\mathfrak S$. The bounded offset translations in
$t$ preserve all estimates. Applying (9) on each
pair proves (14) by disjointness.
