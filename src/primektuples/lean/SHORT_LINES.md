# Cancellation on short determinant lines

Fix the actual gap $h=2$ or $-2$. In the [conductor-1080 problem](SINGLE_TWIST.md#1-the-test)
one wants to bound an absolute sum over row primes $p$. Factoring
$n=\ell s$ and $pn+h=rt$ leaves the equation
$$
                 rt-p\ell s=h .
$$
For fixed $p,\ell,r$ with a contributing solution, the values
of $pn$ on the unrestricted line are spaced $D=p\ell r$ apart. Once $D>X$ there
is at most one solution. Even a perfect sign change halfway
through a period gives no cancellation inside such a line.

The result here removes **every line with $D\le X^{1+\theta}$**
for any fixed $0<\theta<1/38$, with a power saving on their
combined signed contribution. The absolute value is taken in
each row before summing over $p$. For $r$ below the square root
by a fixed power a second estimate reaches further. Both results
apply to the exact divisor weights below. They leave a sum on
single-solution lines with $st<X^{1-\theta}$.

The key is to retain the frequency of the periodic test when
completing the sum over $s$. Its zero mode vanishes. The other
modes lead to fractions with a modular inverse, for which a
trilinear estimate applies even with arbitrary phases on the rows.

## 1. Statement

Use the [retained rows](SINGLE_TWIST.md#1-the-test) with
$P=p_N$, $X=P^2$, $L=\log X$, $L^{-A}\le1-\alpha\le1/10$ and
fixed $F>24$. Thus $X^{0.43}<p<P$, $n\in I_p$ implies
$n\ge p$, $X/L^F\le x=pn<X$ and $b=x+h<X$. Treat the two signs of
$h$ separately. Put $M=1080$ and let
$$
 \Omega_p=\{a\bmod M:(a(pa+h),M)=1\}.
$$
Allow **any** functions $g_p$ of period $M$ with
$$
 |g_p|\le1,\qquad g_p=0\text{ off }\Omega_p,\qquad
                  \sum_{a\bmod M}g_p(a)=0 .
$$
For example $g_p(n)=\mathbf1_{\Omega_p}(n)\chi_{0,2,2}(n)$
satisfies this by the [half-period sign change](SINGLE_TWIST.md#21-a-common-exact-cancellation).
Write $T_p(g)=\sum_{n\in I_p,\ n,b\ {\rm prime}}g_p(n)$.

Fix any $J>0$ and then $B$ sufficiently large. Use
$$
 Y_p=\left\lfloor\sqrt{X/p}/L^B\right\rfloor,\qquad
 U_p=\begin{cases}
 \lfloor P/(pL^B)\rfloor & p\le P/L^{2B},\\
 0 & p>P/L^{2B}.
 \end{cases}
$$
The second case denotes the edge. For $1\le C<z$, $d\mid z$,
define
$$
 c_C(d)=\sum_{\substack{a\mid d\\a\le C}}\mu(a)\Lambda(d/a),\qquad
 w_C(z,d)=\mathbf1_{d>C}\,
        \frac{c_C(d)-\mathbf1_{d=z}\Lambda(z)}{\log z}.
                                                               \tag{1}
$$
Use $w_0(z,d)=w_1(z,d)-\mathbf1_{d=1}$ on the edge. Here $\mu$
is the Möbius function and $\Lambda$ the von Mangoldt function.
For a condition $\mathcal R$ on $p,\ell,r$ write
$$
 S_p(\mathcal R,g)=
 \sum_{n\in I_p}g_p(n)
 \sum_{\substack{\ell\mid n,\ r\mid b\\\mathcal R}}
                   w_{U_p}(n,\ell)\,w_{Y_p}(b,r).
$$
Use three regions, with $D=p\ell r$ and fixed
$0<\theta<1/38$, $0<\gamma<1/20$.
$$
\begin{aligned}
 \mathcal L &: D\le X,\\
 \mathcal C &: X<D\le X^{1+\theta},\\
 \mathcal E &: D>X^{1+\theta},\quad r\le X^{1/2-\gamma},
                       \quad D\le X^{1-\gamma}\sqrt{\min(p,r)} .
\end{aligned}                                                    \tag{2}
$$
Denote the complement of their union by $\mathcal T$.

**Theorem.** There is $\sigma>0$ for which
$$
 \boxed{\quad \sum_p |S_p(\mathcal R,g)|\ll X^{1-\sigma}
       \qquad(\mathcal R=\mathcal L,\mathcal C,\mathcal E).\quad} \tag{3}
$$
Consequently
$$
 \boxed{\quad
   \sum_p |T_p(g)-S_p(\mathcal T,g)|\ll_J X L^{-J}.\quad}        \tag{4}
$$
These are uniform in the tests. The positive exponent can depend
on the fixed parameters. The first estimate concerns the divisor
sum itself. The weaker error in (4) comes from transferring the
primality tests.

For instance if $r$ has size $X^{0.30}$ then (2) reaches
$D=X^{1.15-\gamma}$ up to constant factors. On every remaining
line with a solution,
$$
             st=\frac{x b}{D}<X^{1-\theta}.
$$
One still has to prove $\sum_p|S_p(\mathcal T,g)|=o(Z)$ for
the desired test, where
$Z\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2$.
Taking $J>A+2$ makes (4) an equivalence at this scale.

### 1.1 All the classes at once

Let $N_p(a)$ count hits in $a\in\Omega_p$, and let $V_p(a)$
sum the weights on $\mathcal T$ in the same class, without a
phase or a primality restriction. Denote the means on $\Omega_p$
by bars. Then (4) gives
$$
 \sum_p\sum_{a\in\Omega_p}
 |(N_p(a)-\bar N_p)-(V_p(a)-\bar V_p)|\ll_J XL^{-J}.            \tag{5}
$$
Indeed, on each allowed set take half the sign of the discrepancy
minus half the mean of these signs. This is an allowed test and
its pairing with $N_p-V_p$ is half the inner sum. The same proof
applies for any fixed modulus divisible by 6 with the corresponding
allowed sets. In particular all the
[18 primitive twists for the binary and ternary interaction](BINARY_TERNARY.md#21-reduction-to-18-primitive-twists)
are covered since they reverse under translation by $M/2$.
The common row mean is absent from (5). Even complete control of
the centered counts would leave the size of that mean open.

## 2. Why these weights occur

For $z>C\ge1$ put $A_C(z)=\sum_{a\mid z,\ a\le C}\mu(a)$.
Write $\lambda(z)=\Lambda(z)/\log z$ for $z>1$. We have
$$
 \sum_{d\mid z}w_C(z,d)=A_C(z)-\lambda(z),\qquad
 \sum_{d\mid z}w_0(z,d)=-\lambda(z).                            \tag{6}
$$
In fact
$$
 \sum_{d\mid z} c_C(d)=\sum_{a\mid z,\ a\le C}\mu(a)\log(z/a),
 \qquad
 c_C(d)=-\mu(d)\log d\quad(d\le C).
$$
The first identity uses $\sum_{j\mid u}\Lambda(j)=\log u$.
For the second, $\mu*\Lambda=-\mu\log$ with pointwise product
on the right. Indeed multiplying $\mu*\mathbf 1$ by $\log$
gives zero, so $(\mu\log)*\mathbf 1=-\mu*\log=-\Lambda$
by the product rule. Convolve with $\mu$ to get the identity.
Subtract the small $d$ and then $\Lambda(z)$ to get (6).
In particular the full divisor has
weight zero on a prime. We also have $|c_C(d)|\le\log d$.

This expansion groups terms of
[the four-factor sum (10)](SINGLE_TWIST.md#33-an-explicit-sum-over-the-factorizations)
so that one variable on each side is free. For example in
$H_C(u,v)=C_C(u)+A_C(u)\Lambda(v)$ with $u,v>C$, the first
term fixes $d=u$. In the second term open $A_C(u)$ and fix
$d=av$, $a\mid u$, $a\le C$. The unfixed factor is $u/a$.
For $d>C$ the two kinds of coefficient together give $c_C(d)$
when the complementary size restrictions are automatic. In
general (6) gives the regrouping after summation, including the
full-divisor correction. The step in (2) uses the **grouped**
divisors on both sides.

### 2.1 Transfer including the edge

With $A_0=0$ the product in (6) is
$(A_{U_p}(n)-\lambda(n))(A_{Y_p}(b)-\lambda(b))$ on every row.
By [the two transfers](SINGLE_TWIST.md#31-a-transfer-in-each-row),
$$
       \sum_p|T_p(g)-S_p({\rm all},g)|\ll_J XL^{-J}.            \tag{7}
$$
Here are the details that allow the more general $g_p$.

* In the term with $n$ prime and $A_{Y_p}(b)$, each small
  divisor $d$ of $b$ and each allowed class of $n$ give one
  reduced progression modulo $Md$. The prime-counting main term
  cancels upon summing $g_p$ over the classes. The
  [maximal Bombieri–Vinogradov bound](ALIGNMENT.md#21-a-common-truncation-argument)
  at $2X/p$ bounds the errors over $d$ by $(X/p)L^{-J-2}$ up
  to a constant for sufficiently large $B$.
* In the term with $b$ prime and $A_{U_p}(n)$ use the same
  argument at $2X$ over $Mpa$ with $a\le U_p$ and $a\mid n$.
  Each such modulus determines $p$ by its largest prime factor.
  This term is absent on the edge.
* With two small divisors the nonempty progressions have step
  $ad$ coprime to $M$, since both arguments are units and
  $(n,b)=1$. Complete periods cancel, costing
  $O(M\sum_p U_pY_p)\ll X^{0.855}$ in total.
* Replacing either prime indicator by $\lambda$ costs a power
  saving by [the higher-power counts](SINGLE_TWIST.md#33-an-explicit-sum-over-the-factorizations).
  The remaining coefficients cost at most $X^\epsilon$ by the
  divisor bound for any fixed $\epsilon>0$.

These three small-divisor terms are exactly the errors obtained
by expanding the product. On the edge the sign is implemented
by $w_0$, including the separate term at $\ell=1$. This avoids
any assumption about progressions with moduli at the square root.

## 3. From solutions to modular inverses

On the support of the weights we have, for sufficiently large $X$,
$$
 m=p\ell\gg X^{1/2}/L^{2B},\qquad r>Y_p\ge X^{0.24}.             \tag{8}
$$
Indeed in the interior $\ell>U_p$, and on the edge $p$ already
suffices. In (2) both divisors are proper. In $\mathcal L,\mathcal C$
we have $m\le X^{1+\theta-0.24}$ and $r\ll X^{1/2+\theta}L^{2B}$.
In $\mathcal E$ we have $m\le X^{1-\gamma}/\sqrt r$ and
$r\le X^{1/2-\gamma}$. In each case $m<x$ and $r<b$ by a power
margin. Thus the subtractions in (1) at the full divisor vanish
in the proof of (3).

If either $\ell$ or $r$ shares a factor with $M$ the contribution
is zero. A common factor of $m,r$ must divide $h$ and both are
odd. Hence we can impose $(M m,r)=1$ and $(\ell,M)=1$.
For fixed $p,\ell,r$ the remaining variable satisfies
$$
 s\equiv-h\bar m\bmod r,\qquad
 x=ms,\qquad f(s)=g_p(\ell s).
$$
Here and below a bar inside a modular formula denotes inversion.
The function $f$ has period $M$ and mean zero. The change in
$x$ between consecutive solutions before the other restrictions
is $mr=D$.

### 3.1 Separation of the cutoffs

Multiply row $p$ by an arbitrary complex scalar of modulus at
most one and sum. Choosing the scalar to undo the phase of
$S_p$ proves the absolute row bound from this linear estimate.
Split $p,\ell,r$ into dyadic intervals with respective scales
$Q,V,R$ and write
$$
                     D_0=QVR,\qquad H=\max(QV,R).
$$
A scale $V=1$ is allowed. All powers of logarithms and fixed
divisor functions can be absorbed in $X^\epsilon$ below.

In each box the coefficients in $p,\ell,r$ can be separated
at cost $X^\epsilon$, apart from the coprimality with $r$, the
periodic test, and the smooth weight in $x$ handled below.
Here is a precise justification.

1. For a comparison of two integer indices between $0$ and
   $X^{O(1)}$, expand the indicator of their difference being
   nonnegative on a cyclic group longer than twice the range.
   The sum of the absolute Fourier coefficients is $O(\log X)$
   by the geometric series. This separates $r>Y_p$, $\ell>U_p$
   and the cutoff $a\le U_p$ inside $c_{U_p}(\ell)$, as well as
   its analogue in $c_{Y_p}(r)$. The inner coefficients remaining
   after separation are bounded by $\sum_{j\mid d}\Lambda(j)=\log d$.
   The edge is split off first with its two terms in $w_0$.
2. Each product cutoff is a comparison of an integer monomial
   with a constant. For example the last condition in (2) amounts
   to $p\ell^2r^2\le X^{2-2\gamma}$ and
   $p^2\ell^2 r\le X^{2-2\gamma}$. Replace a real upper bound
   by its integer part plus $1/2$ and take logs. In a polynomial
   range the distance to the nearest possible log of an integer
   is at least an inverse power of $X$. Round the individual
   logs to a sufficiently fine inverse-power grid. The same
   Fourier expansion on the sum of their integer indices now
   gives separate factors, with no change in membership.
3. Split $\ell$ into classes modulo $M$. Then $f$ may depend
   on $p$ but no longer varies with $\ell$ inside a class.
   The remaining factors $1/\log n$ and $1/\log b$ are smooth
   functions of $x/X$ with $p$ a parameter. Omit the first
   factor for the edge term $-1$.

These operations require only a fixed number of expansions.
Thus one can work with separate coefficients bounded by one,
paying $X^\epsilon$ for their norms and recombination. In
particular one cannot choose a separate sign for each triple.

### 3.2 Completion and the missing zero mode

Choose a small fixed $\rho>0$. Boxes with $D_0<X^{1-\rho}$
cost $O(X^{1-\rho+\epsilon})$ together. For each triple, complete
periods in the progression of $s$ cancel since $(r,M)=1$.
Partial summation handles the two decreasing reciprocal logs,
and there are $O(D_0)$ triples per box.

Otherwise smooth the window in $x/X$ over distance $X^{-\rho}$
at each endpoint, keeping the reciprocal logs. Convolution of
the interval indicator with a smooth compactly supported kernel
of this width works even on shorter rows. Write $W_p$ for the
resulting smooth weight, supported in $[1/(2L^F),2]$, with
derivatives of order $j$ bounded by $O_j(X^{j\rho}L^{O_j(1)})$.
Here $W_p$ is a cutoff function, distinct from the row mass in
the preceding study. Per row only $O(X^{1-\rho}/p+1)$ values
of $n$ are affected. Counting the divisor choices of $n,b$
shows that the total error is $O(X^{1-\rho+\epsilon})$ for
$\rho<1/4$. The same bound works if charged per box.

Put $e_q(y)=\exp(2\pi i y/q)$ and
$\widehat W_p(y)=\int W_p(z)\exp(-2\pi i yz)\,dz$. Completing
modulo $Mr$ by Poisson summation gives
$$
\begin{aligned}
 &\sum_{s\equiv-h\bar m\bmod r} f(s)W_p(ms/X)\\
 &\quad=\frac{X}{mr}\sum_{k\ne0}
       \widehat W_p\left(\frac{kX}{Mmr}\right)
       F_p(k\bar r)\,
       e_r\left(-hk\overline{M m}\right),\\
 &\hspace{35mm} F_p(j)=\frac1M\sum_{a\bmod M} f(a)e_M(ja).
\end{aligned}                                                    \tag{9}
$$
Indeed, the lift of $s=a\bmod M$ and $s=-h\bar m\bmod r$
contributes the product of the two indicated additive characters
by the Chinese remainder theorem. The factor $1/M$ is in $F_p$.
The term $k=0$ vanishes exactly. This is where centering over
the allowed classes matters.

For the original $\chi_{0,2,2}$ there is a stronger check.
A nonzero term requires
$$
                      k\ \text{odd},\qquad hk+2mr\equiv0\bmod3.
                                                               \tag{10}
$$
Translation of $s$ by 540 reverses $f$. Translation by 360
multiplies it by $\omega^{2m/h}$, with $\omega=e_3(1)$ and the
exponent read modulo 3. Indeed $ms\equiv h\bmod3$ on the allowed
set. The ratio of the two arguments of the character is
$1+9/s\bmod27$, and $2^6\equiv1+9\bmod27$ has character value
$\omega^2$ under the factor at 27. The other two local factors
are unchanged. Applying both translations to $F_p(k\bar r)$
gives (10). The estimates below only require the missing zero.

### 3.3 Separating the Fourier weight

By integration by parts the frequencies beyond
$X^{2\rho}D_0/X$ cost less than any prescribed negative power of
$X$, taking sufficiently many derivatives. Split the remaining
nonzero frequencies by sign and dyadic size $K$. Thus
$$
                 1\le K\ll X^{2\rho}D_0/X.                    \tag{11}
$$
Splitting $k,r$ modulo $M$ makes $F_p(k\bar r)$ a bounded
coefficient of $p$. To separate the transform, set
$y=(|k|/K)(Q/p)(V/\ell)(R/r)$ and
$c=\pm KX/(M D_0)$. Multiply $\widehat W_p(cy)$ by a fixed
smooth function equal to one throughout the possible compact
range of $y$ in $(0,\infty)$. Fourier inversion in $\log y$
expresses this as an integral of powers $y^{i\tau}$ with
coefficients depending on $p$. Two integrations by parts bound
the coefficients uniformly by
$$
             O\left(\frac{1+X^{4\rho}}{1+\tau^2}\right).
$$
Indeed the first two derivatives of $\widehat W_p$ are bounded
by fixed moments of $|W_p|$, and $|c|\ll X^{2\rho}$. The powers
of $y$ separate into four factors of modulus one. Also
$D_0/(mr)$ separates with bounded factors.

It therefore suffices to estimate, with arbitrary coefficients
of modulus at most one,
$$
 \mathcal B=\sum_{\substack{p\asymp Q,\ \ell\asymp V,\ r\asymp R\\
                           (M p\ell,r)=1}}
 \sum_{k\asymp K} a_p b_\ell c_r d_k\,
                  e_r\left(\pm hk\overline{M p\ell}\right).
                                                               \tag{12}
$$
Here $k>0$ and all the ranges are dyadic. Primality of $p$ can
be included in $a_p$. The cost in the original problem, **divided
by $X$**, is bounded by the supremum of
$|\mathcal B|/D_0$ times $O(X^{4\rho+\epsilon})$, in addition
to the endpoint and truncation errors.

## 4. Two estimates for the nonzero modes

### 4.1 Comparable moduli

Group $M p\ell$ into one variable and keep $r$ and $k$ separate.
The grouped coefficients are bounded by the divisor function.
Using a fixed number of dyadic subdivisions if necessary, the
product of the three Euclidean norms is
$O_\epsilon((D_0K)^{1/2}X^\epsilon)$.
Apply [Bettin and Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769#page=2)
with the fixed multiplier $\pm h$ and ranges comparable to
$M QV,R,K$. The factor $(1+O(K/D_0))^{1/2}$ is bounded. Their
two terms give
$$
 \frac{|\mathcal B|}{D_0}\ll_\epsilon X^\epsilon
 \left(D_0^{-3/20}K^{17/20}H^{1/4}
            +D_0^{-1/8}K H^{1/8}\right).                       \tag{13}
$$
This uses the average over the numerator $k$ in that theorem.

In $\mathcal L$ and $\mathcal C$ take boxes with
$R\ge X^{1/2-\xi}$, for a sufficiently small fixed $\xi>0$.
Here $D_0\ll X^{1+\theta}$ and by (8)
$H\ll X^{1/2+\theta+\xi}$ for large $X$. With (11), the two
terms on the right, apart from $X^{O(\rho)+\epsilon}$, are
$$
 \frac{D_0^{14/20}H^{1/4}}{X^{17/20}}
       \ll X^{-1/40+19\theta/20+\xi/4},\qquad
 \frac{D_0^{7/8}H^{1/8}}{X}
       \ll X^{-1/16+\theta+\xi/8}.
$$
Both exponents are negative when $\theta<1/38$ and $\xi$
is small enough. No saving at equality is asserted.

One can also read off a finer sufficient condition for individual
boxes. For any fixed $\eta>0$ it suffices to have
$D_0^{14}H^5\le X^{17-\eta}$ and $D_0^7H\le X^{8-\eta}$
in boxes where both divisors are proper and (8) holds. For $QV\asymp R$ these
allow $D_0$ up to any fixed exponent below $34/33$.

### 4.2 Smaller partner moduli

We now exploit the separate factors $p$ and $\ell$. For **each**
$r$ coprime to $M$, let $B_r$ be the sum over $p,\ell,k$ in
(12) without $c_r$. Then
$$
 \frac{|B_r|}{QVK}\ll_\epsilon X^\epsilon
 \left(\frac1Q+\frac1r+\frac1{VK}+\frac r{QVK}\right)^{1/2}.
                                                               \tag{14}
$$
In particular $r$ can be composite.

For the proof group the row coefficients by $\bar p\bmod r$.
Their sum of squared magnitudes over the classes is at most
$O(Q(1+Q/r))$ by counting representatives. Group the remaining
coefficients by $k\bar\ell\bmod r$. Their squared norm is at
most the number of collisions
$$
                     k\ell'\equiv k'\ell\bmod r.
$$
Both products have size $O(KV)$. There are
$O(KV(1+KV/r))$ ordered pairs of such integers satisfying
the congruence, and each product has at most $O_\epsilon(X^\epsilon)$
factorizations. The two grouped vectors are paired by the
unnormalized finite Fourier matrix with multiplier
$\pm h\bar M$, a unit. Its operator norm is $\sqrt r$ by
orthogonality. Multiplying the three bounds proves (14).
Keeping $k$ inside this count is important when $V$ is small.

Summing trivially over $r$ and using (11), we obtain
$$
\begin{aligned}
 \frac{|\mathcal B|^2}{D_0^2}
 &\ll_\epsilon X^\epsilon
 \left(\frac{K^2}{Q}+\frac{K^2}{R}+
             \frac K V+\frac{KR}{QV}\right)\\
 &\ll_\epsilon X^{4\rho+\epsilon}
 \left(\frac{D_0^2}{X^2\min(Q,R)}+\frac{QR}{X}+\frac{R^2}{X}\right).
\end{aligned}                                                    \tag{15}
$$
For the remaining boxes of $\mathcal L,\mathcal C$ we have
$R<X^{1/2-\xi}$, $Q\ll X^{1/2}$ and
$\min(Q,R)\gg X^{0.24}$. The three terms in parentheses are
$O(X^{2\theta-0.24}+X^{-\xi}+X^{-2\xi})$ together.
For $\mathcal E$ they are $O(X^{-2\gamma}+X^{-\gamma})$
by the two cutoffs in (2). The implicit constants allow boxes
meeting the boundaries, because membership was imposed exactly
before separation.

Fix $\xi$ as in Section 4.1, then choose $\rho$ sufficiently
small compared with the strict savings in (13) and (15).
Finally take $\epsilon$ sufficiently small compared with $\rho$.
All the frequency and dyadic losses, including the factor after
(12), are absorbed with a power to spare. The endpoints and
small boxes also save a power. This proves (3). Subtracting the
three regions from (7) proves (4).

### 4.3 A further range using a recent preprint

This refinement is independent of the proof of (3). Using
[Dong, Robles and Zeindler, Theorem 1.1, version 3](https://arxiv.org/pdf/2601.00292v3#page=2),
one may also remove from $\mathcal T$ the region
$$
             D^6\max(p\ell,r)^{15}\le X^{14-\eta}             \tag{16}
$$
for any fixed $\eta>0$. This saves a power on its signed sum
and so preserves (4). In particular when $p\ell\asymp r\asymp X^\beta$
it reaches every fixed $\beta<14/27$. The preprint is an
additional input only for this refinement.

To check the hypotheses, $D>X$ here. Thus (16) gives
$D\le X^{28/27}$ since $\max(p\ell,r)\ge\sqrt D$, and
$\max(p\ell,r)\le X^{8/15}$. The divisors are proper and the
cutoffs separate as before, using the two monomial inequalities
for the maximum. On any meeting box $H\gg\sqrt X$, so the
numerator scale $2K\ll X^{1/27+2\rho}$ in (11) is smaller than
the required tenth power of the longer modulus scale for small
enough $\rho$. Put the factor $|h|=2$ into the numerator,
with coefficients zero on odd indices, and conjugate for a
negative sign. With the same norm bound as in Section 4.1
the preprint gives
$$
 \frac{|\mathcal B|}{D_0}\ll_\epsilon
 X^\epsilon D_0^{-1/2} H^{15/16}K^{7/8}
 \ll_\epsilon X^{2\rho+\epsilon}
       \left(\frac{D_0^6 H^{15}}{X^{14}}\right)^{1/16}.
$$
Choose $\rho,\epsilon$ small enough to absorb all losses using
the strict margin in (16). This estimate does not uniformly
improve (13) on unequal scales.

## 5. What the finite rows show

The [counter](checks/short_lines.py) and [archive](checks/short_lines.csv)
use the same prime-square windows as the
[previous experiment](SINGLE_TWIST.md#5-numerical-check-at-gap-two)
at $\alpha=0.99$ and $p>43$, without the asymptotic lower product
or row length restrictions. Set $\theta=1/50$, $\gamma=1/100$.
Take $U=0$ for $p>P/2$ and otherwise use the preceding finite
$U=\min(\lfloor P/p\rfloor,\lfloor(p-1)^{1/3}\rfloor)$.
As before
$Y=\min(\lfloor\sqrt{X/p}\rfloor,\lfloor(p^2-3)^{1/3}\rfloor)$. These cutoffs give nonempty
examples. They omit the large log losses of the transfer.

For $P=31607$, there are 3386 rows in each orientation.
The table compares the sum of absolute weights of all individual
terms on allowed inputs to the sum of absolute **row sums**
with $\chi_{0,2,2}$, rounded to the nearest unit.

| Region | CP weight | CP row sum | PC weight | PC row sum |
| --- | ---: | ---: | ---: | ---: |
| $\mathcal L$ | 393561 | 16295 | 393251 | 16711 |
| $\mathcal C$ | 42001 | 5278 | 42300 | 5274 |
| $\mathcal E$ | 131703 | 10709 | 131865 | 10859 |
| $\mathcal T$ | 1351739 | 17620 | 1352260 | 17412 |

In $\mathcal C$ and $\mathcal E$ each occupied line gives
just one term. The reduction in magnitude there must come
from combining different lines in the same row. The individual
weights already include all the terms grouped in (1).

At this endpoint the CP prime twist has absolute row sum
12377. The sum of absolute differences between the prime twist
and the full divisor sum is 27042, and between the prime twist
and the tail alone it is 21798. Thus the finite transfer
errors exceed the statistic under study. The table checks the
decomposition and does not measure an asymptotic exponent.

[The tests](checks/test_short_lines.py) compare (1) with
direct factorization, recompute region membership by exact
integer powers, and check the two signs in (9) on Gaussians
as well as (10) across complete periods. They verify the
prime quotient formula (17) on examples and compare the
row counts, hits and absolute prime twists with the
previous archive.

[MixedShortLines.lean](BitstringSieve/MixedShortLines.lean)
proves the divisor identities using Mathlib's von Mangoldt
function, the edge algebra, uniqueness given the step, the
complementary product bound, finite frequency and collision
identities, uniqueness of the large prime, and the exponent
arithmetic. The analytic estimates
and their assembly are in this note, outside Lean.

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/short_lines.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 6. The remaining correlation

For a fixed $p,\ell,r$ in $\mathcal T$ with $(p\ell,r)=1$,
the only possible $s$ is the representative of
$-h\overline{p\ell}\bmod r$ in the permitted interval. In
fact $p\ell s<X<D$ forces $1\le s<r X^{-\theta}$. Thus the
problem now involves the low end of the modular inverse
distribution with the arithmetic coefficients in (1). When
$r$ is much smaller than $P$, (15) identifies the first
difficulty as $D/X$ approaching $\sqrt{\min(p,r)}$. For
comparable $p\ell,r$ it is the first term of (13).

### 6.1 Two distinguished prime factors near the boundary

There is a further simplification in the comparable range.
Take $p\ge X^{0.49}$ and $m=p\ell\asymp r\asymp X^\beta$,
say $17/33\le\beta\le0.53$. Set $C=\max(1,U_p)$.
Then $\ell>C^2$ and $r>Y_p^2$ by a power margin. Indeed
$C\le P/p$, $Y_p^2\le X/p$, and both ratios are
$\gg X^{\beta-1}p$. Thus the quotients in $c_C(\ell)$
and $c_{Y_p}(r)$ exceed $\sqrt\ell$ and $\sqrt r$ respectively.
In fact
$$
       \frac{\ell}{C}\gg X^{\beta-1/2},\qquad
       \frac{r}{Y_p}\gg X^{\beta-0.255}.
$$
Both divisors are proper and $\ell>1$, so neither the
full-divisor correction nor the extra edge term occurs.

Quotients which are higher prime powers cost a power saving
even with absolute values. For $T\ge2$,
$$
     \sum_{q\ {\rm prime},\ j\ge2,\ T<q^j\le X}\frac1{q^j}
               \ll L/\sqrt T .
$$
For each exponent count possible bases dyadically in $q^j$.
For the first quotient count multiples in $n\le X/p$ and sum
over $p$. For the second count multiples in $b\le X$ and use
that $b-h$ has at most two prime factors above $X^{0.43}$.
The other divisor choices cost $X^\epsilon$.

After this removal **at most one prime quotient on each side**
can contribute for a given $\ell,r$, since two distinct primes
larger than the square root cannot both divide an integer.
Consequently in this range the surviving coefficient is exactly
$$
 \frac{\mu(a)\mu(c)\log v\log e}{\log n\log b},
 \qquad
 \ell=av,\quad r=ce,\quad a\le C,\quad c\le Y_p,
 \quad v,e\ {\rm prime}.                                      \tag{17}
$$
It is zero if either representation is absent. On edge rows
$a=1$ so $\ell$ itself must be prime. The next case I would
isolate is $p\ell\asymp r$ just past $X^{14/27}$ with (17).
The trilinear bounds group $p$ and $\ell$ and give up their
separate arithmetic structure. The collision estimate keeps
them separate but takes absolute values over $r$. Keeping
the average over $r$ while using the factor $p$ and the
distinguished prime $v$ is a specific remaining challenge.
The rest of the tail, including its full-divisor corrections,
also remains open.

The [following study](DISTINGUISHED_PRIMES.md) now controls (17)
through all fixed comparable exponents below $8/15$. It keeps
separate absolute values for $p,\ell,c$ and obtains a counting
formula for fixed classes of $v,e$. It also extends the uniform
step estimate to any fixed $0<\delta<1/18$ in $D\le X^{1+\delta}$.
