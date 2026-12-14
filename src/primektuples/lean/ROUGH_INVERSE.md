# Using the factorization of the Möbius weight beyond the square root

There is more cancellation inside the
[large-divisor region left by the preceding calculation](CENTRAL_DIVISORS.md#7-the-main-unresolved-part).
The new input is that **one of the two sequences is a
sifted Möbius function**. Treating both sequences as arbitrary
loses range here.

For the determinant $ce-ad=2$ I can remove **both** Möbius
arguments through $X^\sigma$ for every $\sigma<4/7$.
This includes the part where **both** are larger than
$X^{0.532}$ but no larger than $X^{0.571}$. One can also
remove unequal rectangles and allow extra congruences for
larger patterns. I obtain these estimates on one scale,
with errors smaller than any prescribed logarithmic power.

The argument uses the classical Deshouillers–Iwaniec
estimate for incomplete Kloosterman sums and the basic
factorization idea of [Conrey, proof of Lemma 8](https://www.maths.dur.ac.uk/users/herbert.gangl/morethan2_5.PDF#page=22).
The restrictions from small primes, the extra congruences
and the application to proper divisors are treated below.
The main estimate through $4/7$ is independent of the
November 2026 preprint used in the preceding note.
Section 9 retains an additional conclusion using that
preprint. These are mathematical arguments for review.
[The Lean file](BitstringSieve/RoughInverse.lean) checks the
convolution identity, the support of the two factors in it
and the exponent comparisons. The analytic estimates and
the application to the conjecture are outside Lean.

A [further factorization test](SPLIT_DIVISORS.md)
handles selected parts of the sum when both arguments
reach $X^{0.59}$, or the larger one reaches $X^{0.655}$
with the smaller one at most $X^{0.50}$.
A [change at the largest divisor](DOMINANT_DIVISOR.md)
also treats the unbounded ranges. For gap two the
[two-sided version](TWO_COMPOSITE_DIVISORS.md)
reduces the full remainder to two composite arguments.

## 1. What is left at gap two?

Use natural logs and put
$$
      L=\log X,\qquad Y=\exp(\sqrt L),\qquad r=0.49 .
$$
For $X<ad\le 2X$ sum
$$
  \mu(d)\mu(e)\log a\log c,\qquad
      ce-ad=2,\quad d,e>X^r,\quad a,c>1,                         \tag{1}
$$
where $acde$ is squarefree with no prime factor through $Y$.
Write $m=\min(d,e)$, $M=\max(d,e)$. Delete **all** the
terms in the following table.

| Exponent $\log m/L$ | Delete when $M$ is at most |
| --- | ---: |
| $(0.49,0.50]$ | $X^{0.599}$ |
| $(0.50,0.51]$ | $X^{0.595}$ |
| $(0.51,0.52]$ | $X^{0.591}$ |
| $(0.52,0.532]$ | $X^{0.587}$ |
| $(0.532,0.55]$ | $X^{0.579}$ |
| $(0.55,0.56]$ | $X^{0.575}$ |
| $(0.56,0.571]$ | $X^{0.571}$ |

If $m>X^{0.571}$ the table deletes nothing. Call the
remaining signed sum $T(X)$. With $P$ the indicator of
primes and $\mathfrak S$ the singular series for $\{0,2\}$,
the result is
$$
 \boxed{\sum_{X<n\le2X}P(n)P(n+2)\log n\log(n+2)
         =\mathfrak S X + T(X)+O_A(X/L^A)}                       \tag{2}
$$
for **every fixed $A>0$**. In particular
$T(X)=o(X)$ is equivalent to `HardyLittlewood {0,2}`.
For this equivalence the log weights are $L^2(1+O(1/L))$
on the interval, and the dyadic and prefix asymptotics
are equivalent by subtraction and dyadic summation.

The deletion follows from this stronger assertion.
Restrict $d,e$ in (1) to intervals with exponents between
$r$ and $u,v$ respectively, where
$$
         5u+2v<4,\qquad 2u+5v<4 .                               \tag{3}
$$
The sum is $O_A(X/L^A)$, **even with an arbitrary
multiplier of modulus at most one on either one of
$d,e$**. Thus it also bounds the sum of absolute row
sums, with one divisor fixed at a time. This does
not allow changing the sign of each individual term.
To use the assertion take the square up to $X^{0.571}$
first. In each remaining row remove a rectangle with
one divisor in that row and the other above $X^{0.571}$
up to the indicated ceiling, in both orientations.

The main arithmetic problem persists when the two
divisors grow still larger. If both exceed $X^{0.571}$
then $a,c\le3X^{0.429}$. These shorter lengths do not
make $\mu(d)$ and $\mu(e)$ independent.

## 2. A comparison on one scale for general patterns

We give details of the reduction because the order
of limits in [the earlier proof](PROPER_PRODUCTS.md)
alone would not justify (2). Let $H$ be a fixed
admissible set of $k\ge2$ nonnegative offsets, put
$m_i=n+i$ and $D(n)=\prod_i m_i$. Retain starts with
$D(n)$ squarefree and $P^-(D(n))>Y$.
Use the weight
$$
              \prod_i \mu(d_i)\log(m_i/d_i),\qquad d_i\mid m_i,
$$
and let $\mathcal T_H(X)$ denote its sum on the
retained starts in $X<n\le 2X$ subject to
$$
        \prod_i d_i>X^{2r},\qquad
        \prod_{j\ne i} d_j>X^r\quad\text{for every }i.           \tag{4}
$$
Then
$$
 \sum_{X<n\le2X}\prod_i P(m_i)\log m_i
     =\mathfrak S(H)X+\mathcal T_H(X)+O_{H,A}(X/L^A).             \tag{5}
$$
Here and below $\prod_i P(m_i)\log m_i$ means the
product of the $k$ log-weighted prime indicators.
For $k=2$ the first product inequality is redundant.

### 2.1. Elementary error bounds for the sieve

In this section a negligible error means $O_{H,A}(X/L^A)$
for every $A$. Sums over starts may carry any fixed
divisor power and any fixed power of $L$ when estimating
the following two exceptional sets. Indeed
$\sum_{n\asymp X}\tau(D(n))^C\ll_{C,H} XL^{O_{C,H}(1)}$
by Hölder, submultiplicativity and the divisor moment
bound. For integer $b\ge1$ the latter follows from
$\sum_{n\le3X}\tau(n)^b\le3X\prod_{p\le3X}
(1+\sum_{j\ge1}(j+1)^b/p^j)$.

First one may drop the squarefree condition on rough
starts after any unrestricted divisor positions have
been collapsed to prime indicators. Distinct members
cannot share primes above $Y$ for large $X$, and the
union of squares within one member has size
$O_H(X/Y+\sqrt X)$. Use Cauchy with the moment bound.

Second, put $J=\lfloor L^{1/4}\rfloor$ and replace
the roughness indicator by
$$
        U(n)=\sum_{\substack{z\mid D(n),\ P^+(z)\le Y\\
                              \omega(z)\le J}}\mu(z)
$$
including $z=1$. The change vanishes unless at least
$J$ distinct small primes hit $D(n)$, and is bounded
by $1+\tau(D(n))$. The exceptional count is at most
$$
 \frac X{J!}\left(k\sum_{p\le Y}1/p\right)^J
                  +O((kY)^J) .
$$
Indeed, for each set of $J$ primes, choose one of at
most $k$ roots per prime and count the resulting
progression. This is negligible even after Cauchy.
Every divisor in the replacement is at most
$Y^J=X^{o(1)}$. In the model of independent uniform
residues the error in probability also saves any
log power by the next binomial moment. This remains
true when conditioning on a unit at one specified
position, using hit probabilities bounded by $2k/p$.
We always explicitly restrict the other selected
divisors to primes above $Y$ before this replacement.

### 2.2. The signed harmonic calculation

Write $R(n)=\mathbf1_{P^-(n)>Y}$, including $R(1)=1$,
$M(n)=\mu(n)R(n)$ and $V=\prod_{p\le Y}(1-1/p)$.
For every fixed $t_0>0$, uniformly for
$X^{t_0}\le Z\le 3X$ and $X\le x\le 3X$,
$$
 \begin{aligned}
 \sum_{d\le Z}\frac{M(d)}d &\ll_{A,t_0} L^{-A},\\
 \sum_{d\le Z}\frac{M(d)}d\log(x/d)
                &= V^{-1}+O_{A,t_0}(L^{-A}).                    \tag{6}
 \end{aligned}
$$
To see this use the exact Dirichlet convolution
$M=\mu*\mathbf1_{P^+\le Y}$ including the unit.
The unsigned harmonic mass of the smooth variable
above $X^{t_0/2}$ is at most
$$
 e^{-t_0\sqrt L/2}
      \prod_{p\le Y}(1-p^{-1+1/\log Y})^{-1}
                  \ll e^{-t_0\sqrt L/2} L^{O(1)}
$$
by $p^{1/\log Y}\le \exp(1)$ and the prime harmonic
sum. Below that threshold the inner Möbius sum extends
through at least $X^{t_0/2}$. The
[classical Mertens estimate](https://arxiv.org/abs/2208.06141)
and partial summation give arbitrary logarithmic
accuracy for $\sum \mu(j)/j=0$ and
$\sum \mu(j)\log j/j=-1$, the value and negative
derivative of $1/\zeta$ at one. Thus only the total
smooth harmonic mass $V^{-1}$ remains in the second
line. In particular both sums over an interval with
lower endpoint at least $X^{t_0}$ have arbitrary log
saving.

### 2.3. The known part of the partition

Use [the exact finite partition](PROPER_PRODUCTS.md#2-a-finite-partition).
Without (4), Möbius inversion gives the left side of
(5) since all prime tuples survive, and retained members
are squarefree. The terms besides $\mathcal T_H$ are

* the region $\prod_i d_i\le X^{2r}$,
* for each $i$, the region $\prod_{j\ne i}d_j\le X^r$
  with $d_i$ unrestricted, minus its intersection
  with the first region.

Any two of the unrestricted regions intersect inside
the first one. Collapse an unrestricted position to
$P(m_i)\log m_i$ before applying Section 2.1. Write
$\epsilon=1$ when this has been done and $0$ otherwise.
There are $k-\epsilon$ active divisor positions.

In these regions count starts after expanding $U$.
The modulus is at most $X^{2r+o(1)}$ for $\epsilon=0$,
or $X^{r+o(1)}$ for $\epsilon=1$. The first case uses
ordinary progression counts, the second
[Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf)
for the remaining prime. We may use the log-weighted prime
version with the maximum over endpoints, discarding
prime powers at cost $O(X^{1/2+r+o(1)})$ in total.
All rounding or distribution errors are negligible.
Indeed multiplicities per modulus are bounded by
$\tau(q)^{O_H(1)}$ by assigning each prime a role.
In the prime case use Cauchy with the unweighted
theorem and the trivial error $O(XL/\varphi(q))$,
as in [the earlier distribution estimate](COMPOSITE_TUPLES.md#3-distribution-and-residue-counts-for-6).
All logs and partial summation costs are bounded
by fixed log powers.

The model is integrated over $X<t\le2X$ with the
remaining log factors $\log((t+i)/d_i)$. A prescribed
prime $p>Y$ in one divisor costs $1/(p-\epsilon)$.
Ignore repeated primes between divisor positions and
replace this density by $1/p$, at negligible cost
since either error costs
$L^{O_H(1)}\sum_{p>Y}p^{-2}$ in the coefficient.
There are no collisions among the offset residues
at such primes. The small-prime factor is
$$
      \prod_{p\le Y}\frac{1-\nu_p(H)/p}{(1-1/p)^\epsilon}
       =\mathfrak S(H)V^{k-\epsilon}(1+O_H(1/Y))
$$
up to the sieve error, where $\nu_p(H)$ counts the
distinct offset residues. The denominator reflects
conditioning the prime position to be a unit.

The signed divisor sums give $V^{-(k-\epsilon)}$
up to arbitrary log savings. Indeed first extend to
the box $d_i\le 3X$ and apply (6) separately. To
bound the difference from a region, note that outside
it some active divisor exceeds $X^{r/(2k)}$.
Partition by the first such divisor in a fixed order.
With all others fixed, failure of the product bounds
cuts an interval in this variable, possibly empty.
Use (6) there and bound the other harmonic sums by
fixed log powers. This gives the singular series
times $X$ for every known region and proves (5).

## 3. The inverse-sum input

The advantage of knowing the arithmetic coefficient
is visible after Poisson summation. We use the
following form of the Deshouillers–Iwaniec estimate,
as in [Pratt and Robles, Lemma 2.1](https://arxiv.org/pdf/1706.04593#page=5)
with multiplier one. For $A,B,N,V_0\ge1$ and
$|c(a,j)|\le1$ it gives
$$
 \begin{aligned}
 &\sum_{\substack{b\le B,\ l\le V_0\\(b,l)=1}}
 \left|\sum_{\substack{a\le A,\ j\le N\\(a,l)=1}}
                 c(a,j)\,\mathrm e(j\overline{ab}/l)\right|\\
 &\quad\ll (ABNV_0)^{1/2+o(1)}
       \left((BV_0)^{1/2}+(A+N)^{1/4}
       \big[BV_0(N+A)(V_0+A^2)+A^2B^2N\big]^{1/4}\right).
                                                                    \tag{7}
 \end{aligned}
$$
Here $\mathrm e(t)=\exp(2\pi i t)$, bars denote
multiplicative inverses, and all indices are positive.
The $o(1)$ notation allows any fixed positive power
loss, taken sufficiently small after fixing strict
exponent margins. See also
[Conrey, Lemma 9](https://www.maths.dur.ac.uk/users/herbert.gangl/morethan2_5.PDF#page=23).
The outer absolute values permit arbitrary bounded
coefficients of $b,l$. The inner coefficients must
be independent of $b,l$. The distinction matters
for the sharp cutoffs below.

For an unweighted interval $I$ of length at most $T$
we also use
$$
 \left|\sum_{a\in I,\ (a,l)=1}\mathrm e(c\bar a/l)\right|
    \ll l^{o(1)}(1+T/l)\sqrt{l(c,l)} .                           \tag{8}
$$
This follows by splitting into complete periods and
one interval, expanding that interval in additive
characters (total normalized coefficient mass $O(\log(2l))$),
and using [the Weil bound](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf)
for complete Kloosterman sums. It also holds with
a fixed number of subintervals.

## 4. Decomposing the rough Möbius sequence

Multiplication in this section denotes Dirichlet
convolution, with identity $\mathbf1_{\{1\}}$ written
as $1$. Since the roughness indicator is completely
multiplicative, $MR=1$. For any real $W>1$ set
$$
       B_0(n)=M(n)\mathbf1_{n\le W},\qquad C=1-B_0 R .
$$
The following identity is exact:
$$
           M=M C^2 +2 B_0-R B_0^2,\qquad C(n)=0\quad(n\le W).
                                                                    \tag{9}
$$
Expand and use $MR=1$. This is the Vaughan identity
for the reciprocal series on the restricted prime
set. [Lean](BitstringSieve/RoughInverse.lean) checks
it in the ring of arithmetic functions, with the
product of the excluded primes as the sieve modulus.

Work at $d\asymp D$ where $D=X^x$, $x>2/5$.
Choose $W=X^w$ with $0<w\le x/4$. We will always
have $w$ bounded away from zero. The $2B_0$ term
is absent. Up to logarithmically many separations
we get the following two forms for the divisor $d$.

* **Type II.** Write $d=ab$ with $a\asymp A$,
  $b\asymp B$, $AB\asymp D$, $W\ll A\ll\sqrt D$.
  There are separate coefficients on $a,b$ bounded
  by $X^{o(1)}$.
* **Type I.** Write $d=a l'$ with $a\le W$, a
  divisor-bounded coefficient on $a$, and $l'$ free
  in an interval of length $O(D/a)$.

Here is the separation in detail. For $M C^2$ put
the two $C$ variables into dyadic intervals and
take the variable in the shorter dyadic range for
$a$. Its lower bound follows from the vanishing
in (9). Group the other two variables into $b$.
For $R B_0^2$ let $f$ be the product of the two
$B_0$ variables. If $f\ge W$, use $a=f\le W^2$
in Type II and leave $R$ on $b$.

If $f<W$, expand $R(d/f)$ by inclusion-exclusion
among primes through $Y$. Write the selected
squarefree divisor in increasing prime order.
Those products $h$ with $fh<W$ give free terms
of Type I with $a=fh$. For every other product
stop at the first prefix $h$ with $fh\ge W$.
Then $W\le a=fh<W Y\le\sqrt D$ for large $X$.
For a fixed prefix, summing over all possible
remaining primes gives exactly
$$
             \mathbf1_{P^+_{\le Y}(b)\le P^+(h)},\qquad b=d/(fh),
$$
where $P^+_{\le Y}(b)$ is the largest prime divisor
of $b$ through $Y$, or one if there is none. In
fact the remaining prime choices are precisely the
prime divisors of $b$ strictly above $P^+(h)$ and
at most $Y$. No coprimality between the prefix and
$b$ needs to be imposed.

Separate this comparison on a cyclic group of
length larger than $2Y+2$ by Fourier expansion
of the interval of nonnegative differences.
The total absolute coefficient mass is $O(\log(2Y))$
by the geometric sum. One phase is absorbed into
the prefix coefficient before summing over $fh=a$,
the other depends only on $b$. This gives Type II.
The prefix condition uses only $f,h$, and the
coefficient counts throughout are bounded by fixed
divisor powers. This treatment of $R$ is needed
because a variable still constrained to be rough
is not free in (8).

## 5. Counting with an extra residue class

Here is the arithmetic estimate used for the deletion.
Consider a fixed nonzero shift $h$, $d\asymp D=X^x$,
$e\asymp E=X^y$, and an extra class $n\equiv t\bmod z$.
Use $d\mid n$, $e\mid n+h$. Require $(de,z)=1$,
$(e,h)=1$ and give the pair coefficient $M(d)\beta_e$,
where $|\beta_e|\le X^{o(1)}$. We may take any interval
of $d$ depending on $e$ and any interval of starts
inside $[X-O(1),2X+O(1)]$.

For some $\epsilon>0$ the sum of these coefficients
times the count of starts equals the sum with the
count replaced by
$$
          \frac{\text{interval length}}{dez}\mathbf1_{(d,e)=1}
$$
up to $O(X^{1-\epsilon}/z)$, in either of these ranges:

1. $z=X^{o(1)}$, $x,y>2/5$ and (3) at $x,y$.
2. $z\le X^\gamma$, $2/5<x,y\le\sigma$, $\gamma\ge0$,
   $7\sigma+16\gamma<4$.

As usual we keep fixed positive margins from the
strict boundaries. The same estimate allows either
divisor to be the one with the prescribed form $M$
by translating the start and reversing the shift.
It permits factors $\log d,\log e,\log n,\log(n+h)$
by partial summation, slightly reducing $\epsilon$.

### 5.1. Reduction to inverse phases

If $(d,e)>1$ the count vanishes, since $(e,h)=1$.
Otherwise write $n=da$. The two residues on $a$
combine modulo $ez$. As in
[the earlier Poisson calculation](CENTRAL_DIVISORS.md#81-the-inverse-sum-with-the-extra-congruence),
smooth the interval endpoints over width $X^{1-\kappa}$.
The error on the arithmetic side is
$O((1+X^{1-\kappa}/z)X^{o(1)})$ by counting starts
in the fixed progression and using divisor bounds.
The smoothed model costs the same or less to restore.
Choose $\kappa>0$ sufficiently small after fixing
the other exponent margins.

The zero frequency is the claimed model term with
smoothed length. With a smooth indicator $F(n/X)$,
the other terms have prefactor $X/(dez)$, transform
$\widehat F(jX/(dez))$ and phase
$$
    \mathrm e(-hj\overline{dz}/e)\,
    \mathrm e(tj\overline{de}/z).                                \tag{10}
$$
Repeated integration by parts allows
$0<|j|\le H_0=X^{2\kappa}DEz/X$. If $H_0<1$
there is no remaining term. Write $H_0$ as $H_*$ below.

After extracting $X/(DEz)$, partial summation
in $d/D,e/E,|j|/H_*$ costs $O(X^{6\kappa})$ by
the scaled derivative argument in
[Section 2.2](CENTRAL_DIVISORS.md#22-the-exponents).
Indeed the transform argument is $X^{2\kappa}$
times a function with bounded mixed derivatives
on this box, and the transform derivatives are
bounded by fixed absolute moments. Consequently
we need cancellation by a fixed power in the
remaining sum of phases, **relative to $DE$**.
There are $O(DEH_*)$ terms before cancellation.
All estimates below allow partial ranges in these
three variables.

### 5.2. Type I

Put $d=a l'$ as in Section 4. For fixed $e,a,j$
the phase (10) is an inverse phase in $l'$ modulo
$ez$. The gcd of its numerator with $e$ equals
$(j,e)$ since $(e,h)=1$ and all the other multipliers
are units modulo $e$. Bound the gcd with $z$ by $z$.
For $(a,ez)>1$ omit the term. The restrictions on $d$
give an ordinary interval on $l'$. By (8) the bound
for this interval is
$$
       X^{o(1)} z\sqrt{E(j,e)}
                 \left(1+\frac D{aEz}\right).
$$
For each $e$, $\sum_{j\le H_*}(j,e)^{1/2}
\le H_*\sum_{b\mid e}b^{-1/2}$. Summing over
$a<W,e,j$ and dividing by $DE$ therefore costs
$$
        X^{o(1)} H_*
             \left(\frac{Wz\sqrt E}D+\frac1{\sqrt E}\right).      \tag{11}
$$

### 5.3. Type II

Now $d=ab$ with $AB\asymp D$ and $W\ll A\ll\sqrt D$.
Use the Fourier expansion on multiplicative characters
from [the extra-congruence argument](CENTRAL_DIVISORS.md#81-the-inverse-sum-with-the-extra-congruence).
In detail, split $j$ according to $f=(j,z)$ and expand
$\mathrm e(t u/(z/f))$ on the units at
$u=(j/f)\overline{abe}\bmod z/f$. This contributes
separate character factors on $a,b,e,j$ at total
cost $\le\sqrt z\,\tau(z)$ by Parseval. At modulus
one use the constant one. Coprimality with $z$ also
separates. For the first phase insert the index
$b'=bz$ and pad its sequence by zeroes up to length
$O(Bz)$. The frequency indices are the multiples
$|hj|$ through $O_h(H_*)$. Treat signs separately.

Any interval constraint on $d=ab$ for fixed $b,e$
is an interval constraint on $a$. Expand its indicator
in the additive group of length $\lceil 3A\rceil+2$
on a dyadic block $a\le2A$. For centered frequency $i$
the coefficient is $O(1/(1+|i|))$ uniformly in
$b,e$. Absorb this coefficient on the **outside**
of the absolute values in (7), with the corresponding
additive character of $a$ on the inside. This costs
only a log factor. The inner coefficient in (7) now
has precisely the allowed dependence.

Take $N\asymp_h H_*$, $V_0\asymp E$, and $Bz$ in
place of $B$ up to constants. Assume $H_*\ll A$.
The bracket inside the fourth root in (7) is
$$
 \ll Bz E A(E+A^2)+A^2(Bz)^2 H_*
 \ll Dz E\max(Dz,E).
$$
Here $A^2\ll D$ and $H_*\ll E$ in the ranges used
below. Substituting into (7), including the character
cost, and dividing by $DE$ gives
$$
       X^{o(1)} z^{3/2}
           \left(\sqrt{H_*/A}+
                  \left(\frac{H_*^2 A}{\min(D,E)}\right)^{1/4}
           \right).                                             \tag{12}
$$
Using $\min(D,E)$ instead of $\min(Dz,E)$ weakens
the bound harmlessly.

### 5.4. Choosing the cutoff

Write $g=\log z/L$ and $j_0=x+y+g-1$. Ignore the
arbitrarily small loss from $\kappa$ for the moment.
At $W=X^w$ sufficient strict conditions for (11)
and (12) are
$$
 \begin{aligned}
 j_0+w+g+y/2 &< x,& j_0&< y/2,\\
 j_0+3g &< w,& 2j_0+x/2+6g &<\min(x,y).
 \end{aligned}                                                   \tag{13}
$$
For $z=X^{o(1)}$, first take $g=0$. Choose
$$
        \max(0,x+y-1)<w<\min(x/4,1-3y/2).
$$
The interval is nonempty by $x>2/5$ and (3).
The other inequalities in (13) follow by linear
combinations of (3). For instance $3x+4y<4$ is
a convex combination of the two bounds.
For the second range take $w=x/4$. The largest
left sides after rearranging (13) occur by putting
$x=y=\sigma$. In the last bound split the minimum
into two inequalities before doing so. All follow
from $7\sigma+16\gamma<4$. These implications are
verified in Lean. Strict margins let us absorb the
$O(\kappa)$ losses, all $o(1)$ exponents, and rounding
dyadic lengths. The assumptions $H_*\ll A,E$ used
above follow as well. This completes the counting
estimate.

## 6. Application to the determinant and to larger tuples

For $k=2$ apply Section 5 with the intervals of Section 1.
More generally, for any fixed $H$ one can remove from (4)
the entire region where the two largest divisors $d,e$
are both at most $X^\sigma$ and the product $Z$ of the
other divisors is at most $X^\gamma$, provided
$$
     \sigma\ge1/2,\qquad \gamma\ge0,\qquad 7\sigma+16\gamma<4.
                                                                    \tag{14}
$$
This includes $(\sigma,\gamma)=(0.55,0.009)$ and
$(0.57,0.0006)$. The error is again $O_{H,A}(X/L^A)$.
It remains so with an arbitrary bounded multiplier
depending on all divisors except one of the chosen two.

Indeed (4) implies $d,e>X^{r-\gamma}$, where
$\gamma<1/32$. The chosen pair of positions is unique,
since every other divisor is at most $Z$. Fix these two
positions in either orientation and fix all the remaining
divisors. Now (4) just requires $dZ,eZ>X^r$ and
$deZ>X^{2r}$, as $de>X^r$. For fixed $e$ this is
an interval restriction on $d$.

Invoke Section 2.1 keeping all the divisors rough.
For each squarefree small-prime marker $z_0$ in $U$
and each of its root choices, the remaining positions
give one progression modulo $z=Zz_0$ by CRT. Here
the rough divisors at different positions must be
pairwise coprime since $Y$ exceeds all offset
differences. In particular incompatible lists can
be discarded. Translate the first chosen member
to the start variable of Section 5. The other member
is at a fixed nonzero shift $h$, with $(e,h)=1$.
Coprimality with $z$ is exactly the required
restriction on $d,e$.

Apply Section 5 on dyadic blocks, using the strict
margins to accommodate $z_0\le X^{o(1)}$. Logarithms
of all the members can be handled by partial summation.
For a compatible tuple the model is
$$
       \frac1{dez}\int_X^{2X}\prod_{i\in H}
                             \log((t+i)/d_i)\,dt
$$
times the Möbius signs, sieve coefficient and any
multiplier. Summing the counting errors costs at most
$X^{1-\epsilon} L^{O_H(1)}$ by the harmonic sums over
the remaining divisors and the markers with their
root choices. In the model remove the coprimality
conditions between rough divisors at negligible cost
as in Section 2.3. Now (6) on the interval for $d$
gives arbitrary log saving for each fixed $e,t$ and
list of other divisors. This proves (14) and the
assertion about rectangles in Section 1. Identifying
$d,e$ with the two divisors in (5) at gap two proves
(2), since a cofactor equal to one has zero log.

## 7. Two separate sign cancellations on the large cofactors

On retained starts write $[F,G]=\sum F(n)G(n+2)$ and
$P_*(m)=P(m)\log m$. For $1/2<\sigma<4/7$ put
$$
 A_\sigma(m)=\sum_{\substack{d\mid m\\d\le X^\sigma}}
                      \mu(d)\log(m/d),\qquad
 G_\sigma(m)=-\sum_{\substack{a\mid m\\a<m/X^\sigma}}
                      \mu(a)\log a .
$$
Abbreviate these to $A,G$. Complementary divisors give
$A=P_*+\mu G$ pointwise, with $\mu G$ denoting ordinary
multiplication. In particular the part of (1) with
**both** $d,e>X^\sigma$ equals
$\mathcal C_\sigma=[\mu G,\mu G]$ exactly.

Write $\simeq$ for equality up to $O_B(X/L^B)$ for
every fixed $B>0$. Then
$$
 [G,G]\simeq[P_*,G]\simeq[G,P_*]\simeq
 [A,G]\simeq[G,A]\simeq[A,A]\simeq\mathfrak S X .                 \tag{15}
$$
Indeed $G$ uses divisors at most $3X^{1-\sigma}$,
so ordinary progression counts and Bombieri–Vinogradov
give the first three evaluations as in Section 2.3.
For the last three, split at $X^{2/5+\xi}$
with $0<\xi<3/5-\sigma$. If either divisor is below
the split, their product is at most $3X^{2/5+\xi+\sigma}$
and ordinary counting suffices. For the other blocks
apply Section 5, with room in all strict inequalities.
The signed harmonic sums for either $A$ or $G$ are
$V^{-1}$ up to arbitrary log savings by (6).

To justify the moving endpoint of $G$, cut the start
interval into $O(L^b)$ intervals of length at most
$X/L^b$, freezing that endpoint at the left. Within
one interval at most $O(1+X^{1-\sigma}/L^b)$ possible
$a\asymp X^{1-\sigma}$ change status. Each divides
the relevant member at most $O(1+X^\sigma/L^b)$ times
there. The total exceptional count is therefore
$O(X/L^b+X^\sigma+X^{1-\sigma}+L^b)$. Take $b$ large
in terms of $B$ and use the divisor moments of Section 2.1.
All model evaluations are uniform in the frozen endpoint.
The accumulated counting errors allow any fixed $b$.

Subtracting in (15) proves
$$
           [\mu G,G]\simeq[G,\mu G]\simeq0 .
$$
For each $\alpha,\beta\in\{-1,1\}$ this leaves just
one undetermined coefficient in the four signed sums:
$$
 \sum_{\substack{n\ {\rm retained}\\
        \mu(n)=\alpha,\ \mu(n+2)=\beta}}G(n)G(n+2)
       \simeq \tfrac14(\mathfrak S X+\alpha\beta\mathcal C_\sigma).
                                                                    \tag{16}
$$
This follows by expanding the two sign indicators.
The weights can be signed. For $\sigma=0.571$,
$\mathcal C_\sigma$ is one part of $T(X)$ in (2).
The other part has unequal ranges. Evaluating (16)
alone would leave that part to handle.

## 8. Removing whole rows regardless of the other divisor

There is a second use for the absolute values in (7).
It removes terms **even when the other Möbius argument
is far above $X^{4/7}$**. It uses
[Maynard's fixed residue theorem, Theorem 1.1](https://arxiv.org/pdf/2006.06572#page=3)
and no November 2026 preprint.

In the sum $T(X)$ remaining after Section 1 remove
every term satisfying either of the following tests
for the smaller divisor $m=\min(d,e)$:

* $m\le \sqrt X/Y^{\log L}$.
* For **any** row of this table, $m\le X^u$ and
  $m$ has a divisor $f$ with $X^\alpha\le f\le X^\beta$.

| $u$ | $\alpha$ | $\beta$ |
| ---: | ---: | ---: |
| 0.5000 | 0.001 | 0.099 |
| 0.5100 | 0.021 | 0.085 |
| 0.5200 | 0.041 | 0.071 |
| 0.5230 | 0.047 | 0.062 |
| 0.5238 | 0.04765 | 0.04775 |

Equation (2) still holds with the smaller remainder.
More generally any fixed finite list is allowed if
$0<\alpha\le\beta\le u$ and
$$
          2u-\alpha<1,\qquad 7u+5\beta<4,\qquad
          19u+\beta<10,\qquad u\le0.532 .                         \tag{17}
$$
This allows $u$ arbitrarily close to $11/21$ from
below. No assertion here requires a factor in the
cofactor or in the member on the other side.

### 8.1. Why the unbounded tail can be subtracted

Orient the start so the smaller divisor is $d\mid n$.
Fix a row of Section 1 with second entry $v$. The
undeleted terms at each such $d$ have exactly $e>X^v$.
Let $\mathcal D$ be the set of $d$ to remove in this
row. Assign overlaps of tests to the first successful
test. This partition depends only on $d$. For arbitrary
$|\xi_d|\le1$ let
$$
       F(n)=\sum_{d\mid n,\ d\in\mathcal D}
                          \xi_d M(d)\log(n/d).
$$
Use brackets on retained starts as in Section 7, with
the relevant orientation. By Möbius inversion the
sum to remove, with these row multipliers, is exactly
$$
                         [F,P_*]-[F,A_v].                         \tag{18}
$$
Here $A_v$ uses the formula of Section 7 without
requiring $v<4/7$. Both terms have the **same**
model up to arbitrary log savings, even though
neither model need vanish separately.

For the prime term of (18) use the
[block weights and one-factor errors](CENTERED_DIVISORS.md#31-the-cost-of-the-sieve-at-a-prescribed-depth)
at depth $b=(\log L)/2$. Its relative model error is $\ll\exp(-c b\log b)$,
saving every power of $L$. For the first test all
markers $z\le Y^b$ give $dz\le\sqrt X/Y^b$. For the second
test one can use the same markers, with $z=X^{o(1)}$.
In the prime term of (18) the other member must be
odd, so sieve only odd primes on $n$. After expansion
the prime runs in the fixed class $2$ (or $-2$) modulo
$dz$, and the modulus determines the rough $d$ and
the small-prime $z$ uniquely. For the first test use
Bombieri–Vinogradov. For the second, put $q_1=f$,
$q_2=dz/f$ in Maynard's theorem. For $a=\log f/L$
the three exponent bounds needed up to $o(1)$ are
$2u-a<1$, $7u+5a<4$ and $19u+a<10$. Use (17),
select one such factor per modulus, and take dyadic
blocks with the fixed positive margins, as in
[the mixed estimate](CENTERED_DIVISORS.md#33-the-first-k-bands).
This proves the required distribution bounds with
any fixed log saving. Apply them also to the error
products with unsigned coefficients. Their relative
sieve error costs only a polynomial log factor.

Put $W=\prod_{2<p\le Y}(1-1/(p-1))$, the probability
of passing the small-prime test given a prime on the
other side. Thus the model for $[F,P_*]$ is
$$
           W\int_X^{2X}\sum_{d\in\mathcal D}
                   \frac{\xi_d M(d)}{d}\log(t/d)\,dt.             \tag{19}
$$
We used partial summation, the prime number theorem
and $1/\varphi(d)=1/d+O(L^{O(1)}/(dY))$. A translation
by two does not affect the stated precision.

For $[F,A_v]$ use Section 2.1 as written there.
The outer $d$ has an arbitrary coefficient and $e$
has the structured coefficient $M(e)$. The upper
endpoints of this row satisfy (3). Treat $e\le X^{0.4005}$
by ordinary progression counts and use Section 5 with
$e$ structured on all higher blocks. The model now
has small-prime density $VW$, and the $e$ sum gives
$V^{-1}$ by (6). Removing the coprimality between
$d,e$ costs a negligible error as in Section 6.
This gives (19) again, proving (18) negligible
**after taking the sum of absolute row sums**.
The two orientations are disjoint here since
$d\le X^{0.532}<X^{0.571}<e$.

### 8.2. One interval at the square root without any factor test

There is also a deletion at a weaker precision. For
**any** $D=X^{1/2+o(1)}$ one can remove every remaining
$m\in(D,2D]$ at cost $o(X)$ in (2), even taking absolute
values around the individual row sums. Indeed split
at the row boundaries and apply (18) to the remaining
set. The [localized mixed estimate](CENTERED_DIVISORS.md#34-individual-rough-divisors-in-a-dyadic-interval)
gives (19) at this precision. To see the log weight
explicitly, on this interval $\log(n/d)=\log(X/D)+O(1)$.
The constant multiplies $o(X/L)$ in the discrepancy
estimate there and the bounded remainder costs
$O(X/L)$ in both the arithmetic sum and the model.
The second term of (18) is still evaluated as before.
This works for any fixed number of such intervals.
It supplies no uniform rate for adding a growing
number of errors of order $o(X)$.

## 9. An optional deletion when one side has a small prime

There is also a way to keep the separate result from
[Section 5 of the previous note](CENTRAL_DIVISORS.md#5-one-argument-beyond-the-rectangles)
on this scale. This section alone uses
[Pascadi, Corollary 1.4](https://arxiv.org/pdf/2611.34917#page=3)
as stated. I have not independently verified that preprint's
spectral estimates.

In either orientation suppose the smaller Möbius argument
$e$ lies in one of the first four rows of Section 1,
with exponent ceiling $u$, and $d>X^v$ where $v$ is
the second entry of that row. One may additionally
delete terms where $n=ad$ has a prime factor at most
$X^\eta$, if
$$
             \eta>0,\qquad 389u+468\eta<207 .
$$
For the four rows one may use $0.026,0.018,0.01,0.0001$
respectively. Apply this to the original full intervals
of Section 1 as an **alternative** to Section 8. The
last harmonic cancellation in this section would need
a new argument for arbitrary subsets of $e$. This
deletion changes (2) by $O_A(X/L^A)$.
It places a condition on the **whole member** $ad$.

To check the change of scale, write $n=pm$ for each
prime $Y<p\le X^\eta$ dividing $n$, keeping $m$
squarefree and rough. For $p\nmid m$ divide by one
plus the number of such primes dividing $m$. The
factor to average this way is now
$$
  \sum_{\substack{\ell\mid m\\\ell>X^v}}\mu(\ell)
        \big(\log p+\log(m/\ell)\big)
   -\sum_{\substack{\ell\mid m\\p\ell>X^v}}\mu(\ell)\log(m/\ell).
$$
Allowing $p\mid m$ costs a negligible error by Section 2.1.
Use prime intervals of relative width $\le L^{-b}$,
freezing $p$ at the lower endpoint in $p\ell>X^v$.
A changed term requires a divisor in
$(X^v,(1+L^{-b})X^v]$. Counting multiples gives
$O(X/L^b+X^v+X^{1-v})$ affected starts. As in Section 7
choose $b$ sufficiently large. In the other log write
$\log((n+2)/e)=\log p+\log m-\log e+O(1/X)$.
The error costs a fixed log power in total.

We now have divisor-bounded convolutions times fixed
log powers. On dividing out these powers the prime
coefficients are cut prime indicators with a possible
factor $\log p/L$. The
[distribution argument](CENTRAL_DIVISORS.md#52-the-distribution-input)
applies unchanged since even the shortest dyadic
prime scale is at least $Y/2$, and the exponent
condition has strict margin. Translations in the
reversed orientation cost only boundedly many
starts. Sieve the second member by Section 2.1,
using odd primes only. The odd progression modulus
$q=ez$ determines the small-prime marker $z$ and the
rough $e$ uniquely. Its size is at most $X^{u+o(1)}$.
Use the distribution estimate for these moduli with
residue $-2$ or $2$ and absorb the polynomial number
of log factors and subdivisions.

In the resulting model $n$ is automatically coprime
to $z$. Replacing $1/\varphi(e)$ by $1/e$ and removing
$(n,e)=1$ are harmless. Indeed $e/\varphi(e)=
1+O(L^{O(1)}/Y)$, and for each $n$ the harmonic
mass of $e$ sharing a prime above $Y$ with it is
$O(L^{O(1)}/Y)$ by summing over primes dividing $n$.
The total absolute weight on $n$ is $O(XL^{O(1)})$
by the divisor moments. Finally (6) kills the sum
over $e$ to any log power. This proves the claimed
additional deletion.

## 10. Checks and the remaining problem

The [finite checks](checks/test_rough_inverse.py)
test (9), the first crossing rule including repeated
prime factors, the CRT phases, the thresholds and
the exact sign expansion before estimating its
coefficients. The [calculation](checks/rough_inverse.py)
and [raw values](checks/rough_inverse.csv) use the
actual gap two and $\sigma=0.571$. For example at
$X=10^7$ the four sums in (16), divided by $X$, are
about $0.0214,0.0530,0.0513,0.1132$ in the order
$--,-+,+-,++$. Even the individual sign margins
are far from their predicted limits at this size.
The data check the decomposition and give no
asymptotic error bound.

A [different choice of logarithm](CENTERED_DIVISORS.md)
allows the two mixed prime terms and the ordinary
divisor term to be evaluated together. It leaves a
single parity correlation with no unequal ranges
to add back. Its cancellation remains open.
