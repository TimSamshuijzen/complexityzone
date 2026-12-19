# Cancellation in part of the four-factor sum at gap two

The [following calculation](ROUGH_INVERSE.md) extends
the square range to every fixed exponent below $4/7$
using the arithmetic of one of the two sequences.
It also gives an alternative treatment of unequal
ranges and the higher-dimensional extension.

This note evaluates part of the [remaining determinant sum](PROPER_PRODUCTS.md#11-the-actual-gap-two).
There are two estimates. Both apply at the fixed shift two.

* When both Möbius arguments are at most $X^\sigma$, for
  **any $\sigma<207/389$**, the sum cancels on the required
  scale. This holds even with absolute values around the
  row sums at individual first divisors. We can make one
  range longer if the other is shorter.
* When one argument is much larger, we get cancellation
  subject to a small prime factor on its side of the
  equation. For example, when the other argument is
  at most $X^{0.52}$, one can retain just the cases
  where the integer on the larger side has no prime
  factor through $X^{0.01}$.

The input beyond the square root is
[Pascadi, *Sums of Kloosterman fractions and applications*](https://arxiv.org/abs/2611.34917),
a November 2026 preprint. I use its Corollaries 4.10
and 1.4 as stated. I have not independently verified
the spectral estimates in that paper. The applications
below are mathematical arguments outside Lean.

## Input ledger

* **Proved in Lean.** The finite exponent and sieve inequalities
  in [CentralDivisors](BitstringSieve/CentralDivisors.lean) and the
  [exact dyadic identity](transfer/TupleTransfer/SignedDivisors.lean).
* **External preprint.** [Pascadi, arXiv:2611.34917v1](https://arxiv.org/abs/2611.34917v1),
  25 November 2026. The two precise inputs are recorded below.
  Their use does not certify their proofs.
* **Argued in this note.** The transfers to (2)–(4) and the range
  deletions, using the paper estimates cited in the corresponding sections.
* **Proposed and unproved.** The surviving signed correlation in (1).
  [The designated hypothesis](transfer/PAIR_RESULTS.md#3-one-open-estimate-for-gap-two)
  keeps the full $0.49$ tail and the complementary error explicit.

For Corollary 4.10 take arbitrary complex sequences of lengths $N,N,A$
with positive integer lengths. At $\theta=7/64$ the absolute value of
$\sum_{m,n\le N,(m,n)=1}\sum_{a\le A}\alpha_m\beta_n\nu_a
\mathrm e(a\bar m/n)$ is bounded by the product of their Euclidean
norms times
$$
 N^{1+o(1)}\sqrt A\left(
 N^{-1/12}A^{-1/3}+N^{-25/286}A^{-79/286}
 +N^{-3/28}A^{-79/700}+\sqrt A/N\right)
$$
up to an absolute factor. Section 2.2 weakens the last term.

For Corollary 1.4 let $M,N\ge2$, $MN/2\le x\le4MN$,
$\exp((\log x)^\epsilon)\le N$, $1\le|a|\le x^{175/389}$,
$1\le Q\le x^{207/389-\epsilon}N^{-468/389}$ and $a$ integral.
On $m\sim M,n\sim N$ assume $|\alpha_m|\le\tau_k(m)$,
$|\beta_n|\le\tau_k(n)$ for fixed $k\ge1$. Write $\sum^*$ for
these two dyadic restrictions and $x<mn\le2x$. Then for every $B>0$
$$
 \sum_{\substack{q\sim Q\\(q,a)=1}}
 \left|\sum^*_{mn\equiv a\bmod q}\alpha_m\beta_n
 -\frac1{\varphi(q)}\sum^*_{(mn,q)=1}\alpha_m\beta_n\right|
 \ll_{k,\epsilon,B} x(\log x)^{-B}.
$$
Here the short sequence must satisfy the paper's Section 5.2
Siegel–Walfisz condition. For some fixed $k_0\ge1$, every $B>0$,
$y\ge2$, $s\ge1$ and $1\le|b|<r$, $(b,r)=1$, the discrepancy between
the sum of $\beta_n$ on $n\sim y$, $n\equiv b\bmod r$, $(n,s)=1$
and $1/\varphi(r)$ times the sum on $n\sim y$, $(n,rs)=1$ is
$O_B(\tau_{k_0}(s)y(\log y)^{-B})$.

## 1. The reduced sum

Put $L=\log X$, $Y=X^{1/s}$ and fix $r=0.49$. Use
the following unnormalized sum:
$$
     \sum \mu(d)\mu(e)\log a\log c,\quad ce-ad=2,\quad
     X<ad\le2X,\quad d,e>X^r,\quad a,c>1,                       \tag{1}
$$
where $acde$ is squarefree with no prime factor
through $Y$. The target is zero after division by $X$,
first taking a limit superior of the absolute value as
$X\to\infty$ at fixed $s$, then letting $s\to\infty$.
This is equivalent to `HardyLittlewood {0,2}` by
[the proper product estimate](PROPER_PRODUCTS.md#1-statement),
taking $q=2r$, $b=0.005$. The condition $de>X^q$
is automatic. A fixed $r$ works since $s\min(r,b)$
still tends to infinity.

Here is a **smaller sum with the very same target**.
Write $m=\min(d,e)$, $M=\max(d,e)$, and let $n_M$
be the integer $ad$ or $ce$ carrying $M$. If
$m>X^{0.532}$ retain the term. Otherwise use the
unique row of this table for $\log m/L$:

| Exponent of $m$ | Require $M$ above | Require $P^-(n_M)$ above | Eventual bound on $\Omega(n_M)$ |
| --- | ---: | ---: | ---: |
| $(0.49,0.50]$ | $X^{0.538}$ | $X^{0.026}$ | 38 |
| $(0.50,0.51]$ | $X^{0.536}$ | $X^{0.018}$ | 55 |
| $(0.51,0.52]$ | $X^{0.534}$ | $X^{0.010}$ | 100 |
| $(0.52,0.53]$ | $X^{0.5325}$ | $X^{0.0017}$ | 588 |
| $(0.53,0.532]$ | $X^{0.532}$ | $X^{0.0001}$ | 10,000 |

Here $P^-$ denotes the least prime factor and $\Omega$
counts prime factors with multiplicity. Both requirements
in the relevant row must hold. The last column follows
from $n_M\le3X$ and is independent of $s$.

In particular the remaining sum **always** has
$M>X^{0.532}$. I do not have cancellation when both
arguments are above that threshold, or on all the
remaining unequal ranges.

### 1.1. The two estimates used in the table

Call a sum negligible if it vanishes in the two-limit
test for (1). We prove the following, with positive
constants independent of $s$. We take $r\le u\le v<1$.

**Rectangles.** For $X^r<d\le X^u$, $X^r<e\le X^v$,
the sum is negligible if
$$
          2u+13v<8,\qquad 64u+325v<207.                        \tag{2}
$$
Either range may be shortened to an interval. Furthermore
one may take the sum of absolute values over $d$ **after**
summing $e,a,c$ for each $d$. This also works with $e$
as the outer variable. The two inequalities follow by
padding to the larger length in the inverse-sum estimate.

**A small prime on the other side.** Suppose
$X^r<e\le X^u$, $d>X^v$ and
$$
          P^-(ad)\le X^\eta,\qquad 389u+468\eta<207,\qquad
          \eta>0 .                                              \tag{3}
$$
This sum is negligible, also with the $e$ range shortened
to an interval. Interchanging the two sides gives the
same result. This time we use cancellation across $e$.

To apply these statements, remove the entire square
$d,e\le X^{0.532}$ by (2). For each row let $u$ be its
upper endpoint, $v$ and $\eta$ the two threshold exponents.
Remove the rectangle where the smaller argument lies in
that row and the larger lies in $(X^{0.532},X^v]$,
using (2) in each orientation. Finally remove the part
above $X^v$ with the small prime from (3). These regions
are disjoint. The finite inequalities are checked in
[CentralDivisors.lean](BitstringSieve/CentralDivisors.lean).

## 2. A counting estimate with two unrestricted sequences

For odd $l$ and positive $m$, let $C_{m,l}$ count
$X<n\le2X$ with $m\mid n$, $l\mid n+2$. We also allow
$m$ odd and $l$ arbitrary. For $0<U\le V<1$ satisfying
(2) with $U,V$ in place of $u,v$, and coefficients
bounded by a fixed divisor power, we have
$$
 \sum_{m\le X^U,\ l\le X^V}\alpha_m\beta_l
       \left(C_{m,l}-\frac{X\mathbf1_{(m,l)=1}}{ml}\right)
                 \ll X^{1-\epsilon}                             \tag{4}
$$
for some $\epsilon>0$. At least one of the sequences
is supported on odd integers, so noncoprime pairs
cannot contribute. The lengths can be interchanged,
and the shift may be $-2$ with the interval translated
by a bounded amount. The same proof allows either
orientation of the lengths without changing the shift.

### 2.1. Frequencies of the residue condition

Use dyadic blocks $m\asymp D$, $l\asymp E$, and
$N=\lceil 2\max(D,E)\rceil$. Smooth the interval in
$n/X$ over width $X^{-\kappa}$ for a sufficiently
small fixed $\kappa>0$. Thus the smooth function $f$
is supported in $[1/2,3]$ and $f^{(i)}\ll_i X^{i\kappa}$.
The error is $O(X^{1-\kappa+o(1)})$ by counting
divisors at the two members in the boundary intervals.
The same error covers the change of mass in the model
term since $\sum 1/(ml)\ll L^2$.

For a coprime pair use $n=ma$ and
$a\equiv -2\overline m\bmod l$. With
$\mathrm e(t)=\exp(2\pi i t)$, Poisson summation gives
$$
      \frac X{ml}\sum_{h\in\mathbb Z}
          \widehat f\left(\frac{hX}{ml}\right)
                       \mathrm e(-2h\overline m/l).
$$
The zero frequency gives the smoothed model term.
By repeated integration by parts keep only
$0<|h|\le H_0=X^{2\kappa}DE/X$, with negligible error
after all summations. This includes the case $H_0<1$
when no frequency remains. More explicitly
$|\widehat f(y)|\ll_j (X^\kappa/|y|)^j$ and the
omitted arguments have $|y|\gg X^{2\kappa}$.

### 2.2. The exponents

Use [Pascadi, Corollary 4.10](https://arxiv.org/pdf/2611.34917#page=45)
with the admissible spectral parameter $7/64$.
For lengths bounded by $N,N,A$ the trilinear sum
with phase $\mathrm e(h\overline m/l)$ over coprime
$m,l$ is bounded, apart from $N^{o(1)}$, by the
product of the three Euclidean norms times
$$
        N\sqrt A\sum_{(\alpha,\beta)}N^{-\alpha} A^{-\beta},
 \quad (\alpha,\beta)\in
 \left\{(1/12,1/3),(25/286,79/286),(3/28,79/700),(1/2,-1/2)\right\}.
$$
We have weakened the final term to $\sqrt{A/N}$ inside
the sum. Take $A=\lceil 2H_0\rceil$ when $H_0\ge1$,
use only the even numerator indices, and treat positive
and negative signs separately.

To separate the transform and the prefactor, apply
partial summation in $m,l,|h|$ on the scaled box
$[1,2]^2\times[0,1]$ using the coordinates
$m/D,l/E,|h|/H_0$. After extracting $X/(DE)$ the
remaining function and the mixed derivatives using
each coordinate at most once are $O(X^{6\kappa})$.
Indeed the argument of $\widehat f$ is a smooth
function times $X^{2\kappa}$ with bounded derivatives
after removing that power, and $\widehat f$ has
bounded derivatives of every fixed order. Restriction
to subintervals only decreases the norm bounds.
The product of norms is at most $(DEH_0)^{1/2}X^{o(1)}$.
After division by $X$, each resulting bound is
$$
     X^{O(\kappa)+o(1)}
       N^{1-\alpha}(DE)^{1/2-\beta}X^{-(1-\beta)} .               \tag{5}
$$
All powers of $N,DE$ here are positive. Thus $X^V$
and $X^{U+V}$ are permissible upper bounds up to
constants. The first two required inequalities are
precisely (2). The third is $271U+896V<621$,
implied by three times the second since $U\le V$.
The last is $2U+3V<3$, implied by the first and
$U\le V$. Choose $\kappa$ small in terms of these
strict margins, then sum the dyadic blocks. This
proves (4). In the square case the binding inequality
is $389V<207$.

## 3. Sieve weights that preserve the separation

We need to enforce the lower bound $Y$ on prime
factors. In particular we cannot assume that the free
cofactors in (1) are already rough when applying (4).
Here is a short construction of the necessary upper
weights and error terms.

Fix any small constant $\delta>0$. Divide the primes
through $Y$ into nonempty blocks
$$
          Y^{2^{-j-1}}<p\le Y^{2^{-j}},\qquad j\ge0 .
$$
For each block on each side count its hits $B$, the
number of block primes dividing that member. Test
the prime 2 on only the first member since the gap
is two. Put $h_j=2\lfloor\delta s/8\rfloor+2j$ and
take
$$
   U_j(B)=\sum_{i=0}^{h_j}(-1)^i\binom Bi,\qquad
   E_j(B)=\binom B{h_j+1}.
$$
For $B>0$ the first sum is $\binom{B-1}{h_j}$, so
$0\le U_j-\mathbf1_{B=0}\le E_j$. Thus the product
of upper factors majorizes the true test, and the
difference is at most the sum of products replacing
one upper factor by its $E_j$. This follows by
telescoping and nonnegativity. These statements are
`block` and `one_bad` in Lean.

On either side, every product in this prescription
expands into divisibility conditions with coefficients
of modulus at most one. A chosen squarefree divisor
specifies its unique subset in every block. All
such divisors are at most $X^\delta$ for large $s$
since
$$
       \sum_{j\ge0}(h_j+1)2^{-j}
            =4\lfloor\delta s/8\rfloor+6\le\delta s .
$$
The number of blocks is $O(\log L)$ for fixed $s$.

We use two probability models, both independent over
different primes.

* In (4) take $n$ uniform modulo each small prime.
  At an odd prime the two hits are mutually exclusive,
  each of probability $1/p$. The hit at 2 has
  probability $1/2$.
* For (3), $n=ad$ already avoids all these primes.
  Use $n$ uniform on the units and sieve only $n+2$.
  The hit probability for odd $p$ is $1/(p-1)$, with
  no hit at 2. This also applies with shift $-2$.

In both models the expected sum of the one-factor
error products above is at most
$$
       V\exp(-c_\delta s\log s)                                  \tag{6}
$$
for sufficiently large $s$, with $c_\delta>0$. Here
$V$ is the probability of passing all the small-prime
tests in the respective model.

To verify (6), the sum of hit probabilities in any
block on either side is bounded by an absolute
constant $K$ by the prime harmonic sum. The exact
probability of passing both sides of any block is
bounded below by an absolute positive constant since
no prime has total hit probability greater than $2/3$.
For any side we have
$\mathbb E\binom Bj\le K^j/j!$ by expanding subsets.
For two sides the expectation of the product of their
binomials is bounded by the product of these bounds,
since common primes are forbidden and distinct primes
are independent. Consequently within block $j$ the
expectations of an error factor times the opposite
upper factor, or of the excess of the upper product
over the true test, are
$O(K^{h_j+1}/(h_j+1)!)$ after increasing $K$.
For example one may bound the opposite upper factor
by $1+E_j$. Divide by the block's exact pass probability,
multiply over independent blocks and sum the resulting
factorial bounds. This gives (6), since $h_j$ increases
by two per block. The one-side calculation is the same
with the other test omitted. The argument also gives
$\mathbb E\prod U_j=V(1+O(\exp(-c_\delta s\log s)))$,
including all active sides in the product.

## 4. Cancellation on the rectangles

Normalize both logs by $L$ for the proof, so that
the target scale is $X/L^2$. One may first drop
squarefreeness of the two integers and replace each
normalized log by
$$
          f(d)=1-\log d/L,\qquad f(e)=1-\log e/L
$$
respectively. These changes cost $o_s(X/L^2)$. As in
[the original partition](PROPER_PRODUCTS.md#2-a-finite-partition),
rough starts number $O(s^{O(1)}X/L^2)$ for large
$X$ at fixed $s$, by the upper sieve. Each has
$O_s(1)$ divisor choices and changing a log costs
$O(1/L)$. Square divisors with base above $Y$ occur
at $O(X/Y+\sqrt X)$ starts. To avoid any endpoint
convention one can include $a=1$ or $c=1$ before the
replacement since their original weight is zero.

In the stated rectangle take
$$
     A_d=\xi_d\mu(d)f(d),\qquad B_e=\mu(e)f(e)
$$
on the selected intervals of divisors free of primes
through $Y$, zero elsewhere. Here $|\xi_d|\le1$ is
arbitrary. The explicit restriction on the divisors
is exact on rough starts. Choose $\delta>0$ so that
(2) still holds at $u+\delta,v+\delta$.

Insert the upper factors from Section 3 on both
integers. After expanding, the combined divisors in
(4) are $m=d z_1,l=e z_2$, with $z_i$ supported
on primes through $Y$. The coefficients separate
by side. Tuples where $(d,e)>1$ or $(z_1,z_2)>1$
give zero since the second combined divisor is odd.
The coprimality test in (4) otherwise imposes no
additional condition between large and small primes.
Summing the model terms therefore gives
$$
     X\left(\mathbb E\prod U_j\right)
          \sum_{(d,e)=1}\frac{A_d B_e}{de}
           + O(X^{1-\epsilon})                                   \tag{7}
$$
for the upper-weighted sum. The small-prime probability
law here is the first model of Section 3, since each
coprime pair $z_1,z_2$ has probability $1/(z_1z_2)$.

To bound the cost of the replacement, apply (4)
again to the error products from Section 3 **with
$|A_d|,|B_e|$**. The errors in (4) remain negligible
over $O(\log L)$ terms. The two harmonic masses
$\sum |A_d|/d,\sum |B_e|/e$ are $O(s)$ by the Euler
product over $Y<p\le X$. By (6), we may replace the
upper product in (7) by the true restriction and
its expectation by
$$
        V=\tfrac12\prod_{2<p\le Y}(1-2/p)\ll s^2/L^2
$$
at total cost $O(s^4\exp(-c_\delta s\log s)X/L^2)$
plus $o_s(X/L^2)$. Removing $(d,e)=1$ in the model
costs $o_s(X/L^2)$ by the harmonic mass of common
primes, bounded by $O(s^2\sum_{p>Y}p^{-2})$ in the
double sum.

The key cancellation now takes place solely in
$\sum B_e/e$. By the [Dickman calculation](PROPER_PRODUCTS.md#4-evaluating-the-limiting-measure)
its limit, for an exponent interval $(w,v]$ in the
specified range, is
$$
      \int_{ws}^{vs}(1-t/s)\rho'(t)\,dt .
$$
Its absolute value is at most $\rho(rs)$, which is
$\exp(-\Omega(s\log s))$ by the elementary factorial
bound for $\rho$. The same bound in the limit holds
uniformly for subintervals. For example, subdivide
$[rs,vs]$ finely at fixed $s$ and control endpoint
errors by the limiting **unsigned** divisor measure
from the same finite convolution expansion with all
plus signs. It has no atom away from zero.

This proves the rectangle assertion uniformly in
$\xi_d$. Choosing the signs of the actual row sums
gives the claimed sum of absolute values. Putting the
arbitrary coefficients on $e$ instead proves the other
orientation. The argument does not allow completely
arbitrary coefficients depending on the pair $(d,e)$.

## 5. One argument beyond the rectangles

Consider (3), again dividing by $L^2$. Put $n=ad$
and use
$$
     W(n)=\mathbf1_{\substack{n\ {\rm squarefree}\\Y<P^-(n)\le X^\eta}}
                  \sum_{d\mid n,\ d>X^v}\mu(d)f(d).
$$
The second side is $\sum_{e\mid n+2}B_e$ restricted
to $n+2$ free of primes through $Y$, with $B_e$ as
in Section 4 on the chosen interval through $X^u$.
We keep squarefreeness in $W$ and may omit it on the
other member as before. We will apply a progression
estimate to $W$. This requires a short convolution
variable with suitable distribution. The mere fact
that $d$ is large would not suffice.

### 5.1. Separating a small prime

Write $\mathcal P=(Y,X^\eta]\cap\{\text{primes}\}$.
For fixed $\eta$ take $s$ sufficiently large. On the
support of $W$, sum over $p\mid n$, $p\in\mathcal P$,
writing $n=mp$ and inserting the reciprocal of the
number of choices. For $p\nmid m$ it is
$$
            b_m=(1+\#\{p'\mid m:p'\in\mathcal P\})^{-1}.
$$
For squarefree $m$ with $P^-(m)>Y$, the expression to
multiply by $b_m$ in this convolution is exactly
$$
    \sum_{l\mid m,\ l>X^v}\mu(l)f(l)
        -\sum_{l\mid m,\ pl>X^v}\mu(l)
                            \left(f(l)-\frac{\log p}L\right).     \tag{8}
$$
This distinguishes $p\nmid d$ and $p\mid d$. In
particular it accounts for a small prime of either the
Möbius argument or the cofactor.

For use in the progression theorem, partition the
$p$ range into intervals with ratio at most $1+L^{-5}$
inside dyadic ranges. In the condition $pl>X^v$ use
the lower endpoint of the interval in place of $p$.
The difference requires a divisor of $n$ between
$X^v$ and $(1+L^{-5})X^v$. Counting multiples bounds
the number of affected integers by
$O(X/L^5+X^v+X^{1-v})$. Also allow $p\mid m$ in the
resulting convolution, affecting $O(X/Y+\sqrt X)$
integers. These changes are made **before** relaxing
the roughness restriction on $n+2$, so both costs
are $o_s(X/L^2)$ even after summing the divisor
weights. Each integer still has only $O_s(1)$ choices
because both $m$ and $p$ avoid primes through $Y$.

Denote the modified weight by $W_*$. It is a sum
of $L^{O(1)}$ dyadic convolutions $\alpha_m\beta_p$
with $X<mp\le2X$, where $\alpha$ is divisor bounded
and $\beta$ is a prime interval indicator, possibly
multiplied by $\log p/L$. We keep $m$ squarefree and
rough. Replacing the separated coefficients by absolute
values term by term gives a nonnegative majorant $W_+$
with exactly the same convolution description and
$$
          \sum_{X<n\le2X}W_+(n)\ll C^s s X/L.                    \tag{9}
$$
Indeed for a single integer the sum is at most
$C^s$ because there are $O(s)$ prime choices, each
in one interval, and at most $2^{O(s)}$ divisor
choices. Apply the one-dimensional upper sieve at
$Y$ to count the eligible integers. The construction
of Section 3 on one integer also gives this upper
bound by counting multiples with $O(X^\delta)$
rounding cost.

### 5.2. The distribution input

Use [Pascadi, Corollary 1.4](https://arxiv.org/pdf/2611.34917#page=3)
and [the precise condition in Section 5.2](https://arxiv.org/pdf/2611.34917#page=47).
In a dyadic box with prime variable of length $N$
the input allows moduli up to
$$
            X^{207/389-\epsilon}N^{-468/389}
$$
at fixed nonzero residue $\pm2$. The lower bound
$N\ge\exp((\log X)^\epsilon)$ holds for fixed $s$
and sufficiently small $\epsilon>0$. Nonempty boxes
satisfy the required comparisons between $X$ and
the product of the two dyadic lengths. The bound
on the longer coefficient by a fixed divisor function
follows directly by separating the sums in (8).

For clarity, the short coefficient satisfies the
Siegel–Walfisz condition uniformly even after cutting
the prime interval. For moduli through any fixed
logarithmic power use the [classical Siegel–Walfisz
theorem](https://wrap.warwick.ac.uk/id/eprint/193926/1/WRAP_Theses_Szabo_2024.pdf#page=26)
at both endpoints and partial summation for the log.
For larger moduli the trivial progression count
and $1/\varphi(r)\ll r^{-1/2}$ suffice upon taking
that logarithmic power large enough in terms of the
requested saving. An extra coprimality condition with
an integer $b$ removes at most $\omega(b)\le\tau(b)$
primes, as permitted in that condition.

Choose $\delta,\epsilon>0$ sufficiently small that
$389(u+\delta+\epsilon)+468\eta<207$. By summing
the dyadic estimates we have, for $W'=W_*,W_+$,
$$
  \sum_{\substack{q\le X^{u+\delta}\\(q,2)=1}}
   \left|\sum_{\substack{X<n\le2X\\n\equiv-2\bmod q}} W'(n)
      -\frac1{\varphi(q)}
          \sum_{\substack{X<n\le2X\\(n,q)=1}} W'(n)\right|
                       \ll_{s,A} X/L^A                            \tag{10}
$$
for every $A$. All the polynomial log costs have
been absorbed by increasing the input saving.
For the reversed orientation the endpoints are
translated by two. One can use the same interval
and discard the bounded number of changed starts
in the original rough sum.

### 5.3. Completing the second side

Use Section 3 on $n+2$ with odd primes only. After
expansion the modulus is $q=ez$ with $z$ supported
on primes through $Y$ and $e$ supported above $Y$.
In particular $q$ determines $e,z$ uniquely and
the coefficient is bounded by one. Apply (10)
both to the upper sum and to the one-factor errors,
using $W_+$ and $|B_e|$ for the latter. Coprimality
with $z$ is automatic for $n$ on the support. The
condition $(n,e)=1$ in the main term may be dropped
at cost $o_s(X/L^2)$. In fact $n$ has $O(s)$ prime
factors, all above $Y$, and
$$
     \sum_{e\le X,\ (e,n)>1}1/\varphi(e)\ll_s L^{O(1)}/Y
$$
by summing over those factors. The extra $z$ sum
costs only another fixed log power, even in absolute
value.

Consequently the model expression for the true sum is
$$
     \left(\sum_{X<n\le2X}W_*(n)\right)
       \prod_{2<p\le Y}\left(1-\frac1{p-1}\right)
              \sum_e\frac{B_e}{\varphi(e)} .                       \tag{11}
$$
Indeed $1/\varphi(z)$ is precisely the divisibility
probability of $z\mid n+2$ in the second model.
The cost of restoring the true sieve instead of the
upper product in (11) is at most
$$
  O\left(C^s s^3 e^{-c_\delta s\log s} X/L^2\right)+o_s(X/L^2)
$$
by (6), (9), $\sum |B_e|/\varphi(e)\ll s$ and
$\prod_{2<p\le Y}(1-1/(p-1))\ll s/L$.
Finally $1/\varphi(e)$ is $(1+O_s(1/Y))/e$ here.
The same Dickman bound as in Section 4 applies to
the signed sum in (11). Its decay absorbs $C^s s^2$
from the other factors on the normalized scale.
This proves (3).

## 6. Numerical and formal checks

[The program](checks/central_divisors.py) enumerates
the squarefree rough pairs, then all eligible proper
divisors on both sides, using exact integer threshold
comparisons. It records the two orientations together.
Here are raw sums on $10^7<n\le2\cdot10^7$ with
$s=12$, rounded to whole units. Negative and positive
terms are both included.

| Part | Terms | Signed sum | Sum of absolute values |
| --- | ---: | ---: | ---: |
| Square through $X^{0.532}$ | 48,400 | 4,716 | 3,311,269 |
| Extra rectangles | 7,115 | 4,175 | 471,984 |
| Removed by (3) | 0 | 0 | 0 |
| Smaller divisor in table, retained | 955,390 | −60,272 | 36,087,498 |
| Both divisors above $X^{0.532}$ | 4,758,284 | −78,652 | 100,725,718 |
| Total | 5,769,189 | −130,033 | 140,596,470 |

In the square the sum of absolute row sums is about
345,503, and the sum of absolute column sums is about
343,282. The [archive](checks/central_divisors.csv)
includes two smaller endpoints and $s=8$ as well.
These are finite diagnostics. Neither value of $s$
is large enough to probe (3). Even $X^{0.026}<2$
in the table. The program does not estimate the
limiting size of the remainder.

[The tests](checks/test_central_divisors.py) separately
check the inverse residue, block bounds, thresholds,
direct enumeration and (8) with a wider interval of
small primes, as well as the additional CRT phase and
ranges in Section 8. [Lean](BitstringSieve/CentralDivisors.lean)
checks the finite block bounds, the telescoping
inequality, character cost given Parseval, exponent
calculations and a two-range
algebraic split. Equations (4) and (10), the analytic
applications and the limiting assertion are outside
Lean.

## 7. The main unresolved part

In the last line before the total, **both** $d,e$
are above $X^{0.532}$. Even a very small factor of
one member no longer gives room in (10) for the other
divisor as modulus. In this part $a,c\le3X^{0.468}$.
It is tempting to switch both variables and use (4)
on $a,c$. The coefficients $\mu(n/a)$ and
$\mu((n+2)/c)$ still vary along each resulting
progression. They cannot be treated as coefficients
on $a,c$ in (4). The signed correlation of those two
quotients is a remaining arithmetic question.

## 8. Extension to every fixed admissible pattern

The rectangular argument has a further consequence
for the original $k$-tuple problem. We can save a
power in the counting estimate even with an **extra
prescribed congruence**, at the cost of a smaller
range for the two largest divisors.

Use the [proper product sum](PROPER_PRODUCTS.md#1-statement)
for $H$, $k\ge2$, with $r=0.49$, $q=2r$, $b=0.005$.
Write $d,e$ for the two largest chosen divisors, and
$z$ for the product of **all the others**. For fixed
$\sigma\ge1/2$, $\gamma\ge0$ satisfying
$$
             15\sigma+25\gamma<8,\qquad
             389\sigma+611\gamma<207,                           \tag{12}
$$
one may delete the whole region
$$
              \max(d,e)\le X^\sigma,\qquad z\le X^\gamma          \tag{13}
$$
without changing the test for the conjecture. The
deleted sum tends to zero on the scale $X/L^k$ in
the order of limits of (1). In fact one can take
absolute values after fixing the indices of these
two divisors, the tuple of all other divisors, and
one of the two divisors $d,e$, provided that one sums
over the other divisor **and** all starts before
taking the absolute value.

For example, one can use all of the following rows
at once. Sort by $z$ and keep the largest available
upper exponent for $d,e$.

| $\sigma$ | $\gamma$ |
| ---: | ---: |
| 0.500 | 0.01990 |
| 0.510 | 0.01390 |
| 0.520 | 0.00770 |
| 0.530 | 0.00135 |
| 0.532 | 0.00008 |

When $z=1$ the same assertion applies to every
$\sigma<207/389$. For $k>2$ this includes simultaneous
roughness requirements at the other positions even
when their selected divisors are one. Section 5's
additional removal via the small prime has only
been established here for two positions.

### 8.1. The inverse sum with the extra congruence

Consider $m\mid n$, $l\mid n+h$ at a fixed nonzero
integer $h$, and require $n\equiv t\bmod w$. Here
$m,l$ avoid prime divisors of $h$ and are individually
coprime to $w$. We may take the interval translated
by a bounded amount. The analogue of (4) with
$m,l\le X^\sigma$, main term
$X\mathbf1_{(m,l)=1}/(mlw)$ and error
$O(X^{1-\epsilon}/w)$ holds uniformly in $t,w$
for $w\le X^\gamma$ under (12). The conditions
on $m,l$ can be put in the individual coefficients.

For a coprime pair use $n=ma$. The congruences for
$a$ combine by CRT modulo $lw$. With Fourier index
$j\ne0$, its phase factors exactly as
$$
        \mathrm e\left(-\frac{hj\overline{mw}}{l}\right)
        \mathrm e\left(\frac{tj\overline{ml}}{w}\right).        \tag{14}
$$
As in Section 2, smooth over width $X^{1-\kappa}$.
The arithmetic boundary cost is now
$O((1+X^{1-\kappa}/w)X^{o(1)})$ by counting starts
in the fixed progression first. The model cost
also gains $1/w$. Take $\kappa$ small so these
errors fit the stated estimate.

On the same dyadic blocks as before, put
$$
    H_0=X^{2\kappa}DEw/X,\qquad
    N=\lceil 2\max(Dw,E)\rceil .
$$
The first phase in (14) has indices $mw,l,hj$.
Padding the first sequence with zeroes from $m$ to
the index $mw$ leaves its Euclidean norm unchanged.
For the second phase split according to $f=(j,w)$,
$w'=w/f$, $j'=j/f$. For $w'>1$, expand
$\mathrm e(t x/w')$ in multiplicative characters on
the units modulo $w'$, with $x=j'\overline{ml}$.
Each character separates into a factor on each of
$j,m,l$. The normalized Fourier coefficients have
sum of squares of absolute values one by orthogonality,
so their total absolute value is at most
$\sqrt{\varphi(w')}\le\sqrt w$. At $w'=1$ use the
constant one. The restriction on $j$ is a condition
on the numerator sequence alone. Summing over $f$
costs $w^{o(1)}$ in addition to the $\sqrt w$.

Applying the trilinear estimate as in Section 2
now gives, **relative to $X/w$**, the bound
$$
    X^{O(\kappa)+o(1)}
       N^{1-\alpha}(DE)^{1/2-\beta}
       w^{3/2-\beta}X^{-(1-\beta)} .                             \tag{15}
$$
In detail the prefactor is $X/(DEw)$, the product
of norms is at most $(DEH_0)^{1/2}X^{o(1)}$ and the
additional character cost is at most $\sqrt w X^{o(1)}$.
The transform has the same scaled derivative estimates
because its argument is now $jX/(mlw)$. Using
$N\ll X^{\sigma+\gamma}$, $DE\ll X^{2\sigma}$ in
(15) requires
$$
      (2-\alpha-2\beta)\sigma
        +(5/2-\alpha-\beta)\gamma<1-\beta .
$$
Conditions (12) are precisely the first two
inequalities. They imply the other two for
$\gamma\ge0$. This proves the claimed extension.

One can also restrict $l$ to **any interval depending
on $m$**, still with a power saving. On the cyclic
group of length $\lceil X^\sigma\rceil+1$, the normalized
additive Fourier coefficients of any interval are
bounded by $O(1/(1+|j|))$ for centered frequency $j$,
by the geometric sum. For each frequency put the
interval coefficient on $m$ and the additive character
on $l$. After scaling out this uniform bound, the
two sequences are still independently divisor bounded.
The total cost is logarithmic. This argument also
applies to the model term.

### 8.2. Applying the estimate to the tuple

Fix the positions of $d,e$ without ordering them,
and the other divisors with product $z$. The
[remaining-region conditions](PROPER_PRODUCTS.md#1-statement)
reduce to
$$
           dz>X^r,\qquad ez>X^r,\qquad dez>X^{2r}.             \tag{16}
$$
Indeed $d,e>X^{r-\gamma}$ and $\gamma<0.02$ by
(12). Thus they are strictly larger than all the
other divisors. Omitting any of those others leaves
at least $de>X^r$. In particular the distinguished
pair of positions is unique, and for fixed $d,z$
the constraints on $e$ form just one interval.

Normalize the log factors exactly as in Section 4.
The errors are $o_s(X/L^k)$ by the fixed-pattern
upper sieve and the square-divisor estimate. Use only
selected divisors free of primes through $Y$, removing
incompatible pairs of divisors. Different positions
cannot share any prime above $Y$ for large $X$.
In particular the fixed list gives a single residue
modulo $z$.

In the block construction of Section 3 now count
one hit per prime dividing **any** of the $k$ members.
The hit probability in the uniform model is
$\nu_p(H)/p$ with $\nu_p(H)$ distinct roots.
The same proof of (6) holds with constants depending
on $H$. Indeed admissibility guarantees a positive
lower bound for the pass probability in each block,
and the block sum of hit probabilities is $O_H(1)$.
A divisibility product $b'$ in the upper or error
expansion specifies at most $k^{\omega(b')}$ root
assignments. Choose $\delta>0$ so that (12) still
holds with $\gamma+\delta$. For each assignment
use Section 8.1 with
$$
                     w=zb'\le X^{\gamma+\delta},
$$
shifting the first distinguished member to the
variable $n$. The residue depends only on the fixed
list and the chosen small-prime roots. The remaining
two divisor ranges meet (16) via the variable
interval just proved. Summing the counting errors
costs at most a fixed log power times $X^{1-\epsilon}$,
since the weights from summing $1/(zb')$ with the
assignment multiplicities and divisor lists are
bounded by divisor powers.

In the model this leaves the usual small-prime pass
density $O_H((s/L)^k)$ times $X$ times the harmonic
sum of the large divisors with their signed coefficients.
Here too, any coincidences at primes above $Y$ can be
discarded at cost $o_s(X/L^k)$ in the final estimate,
by the bound on $\sum_{p>Y}p^{-2}$. The normalized
sieving errors cost at most $s^{O_H(1)}
\exp(-c_{H,\delta}s\log s)$ in the inner limit
superior, since each divisor costs $O(s)$ in
absolute harmonic mass. Finally the sum over $e$
for fixed $d,z$ has limiting absolute value at most
$\rho((r-\gamma)s)$, uniformly in its endpoint as
in Section 4. Every other divisor can be bounded
absolutely at this stage. This proves (13), including
the stronger absolute value assertion by allowing
an arbitrary bounded multiplier on $d$ for each
fixed list. It also permits any subrange of $z$,
as used to combine the table.
