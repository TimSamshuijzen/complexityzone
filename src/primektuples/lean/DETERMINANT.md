# Products of four primes and a prescribed determinant

The [two-block study](TWO_BLOCK.md) left a cofactor test at gap two.
Writing out both factorizations gives

$$
 c=pq,\qquad b=rs=c+\eta h,\qquad
 \eta=1\ \text{(CP)},\quad \eta=-1\ \text{(PC)}.
$$

Here $p\le q$, $r<s$, and the original question has $h=2$.
There are four prime **variables**, two on each side. This differs
from the four-block term $E_4$, where the partner alone has four
distinct prime factors.

Two consequences of this formulation are developed below.

* At **gap two**, center both cofactor tests on the same arithmetic
  progression. We evaluate the three comparison sums in Section 2.
  In the stated ranges only a product of two centered tests remains.
  We have no proof that this last sum cancels.
* For **almost every even gap**, Section 3 gives an asymptotic for
  the four-prime contribution with an explicit correction depending
  on the prime divisors of the gap. It gives the corresponding result
  for the full two-block contribution too. The mean-square estimate
  controls the number of exceptions. It cannot certify $h=2$.

The asymptotics are arguments on paper. [Lean](BitstringSieve/MixedDeterminant.lean)
checks the determinant progression, the local factor calculation
and the algebraic reductions.

## 1. Trial convention and normalization

Keep exactly the [original mixed trials](MIXED.md), separately in
each orientation. Thus $p_n^2\le a+2<p_{n+1}^2$, $3\le n<N$,
$c=a$ for CP and $c=a+2$ for PC. The integer $c$ is composite and
its least prime factor exceeds $p_n^\alpha$. For varying $h$ the
window and the threshold on $c$ stay fixed. Only $b$ moves. Count
zero for $b\le1$ and allow the shifted partner to cross windows.
Put

$$
 \begin{gathered}
 P=p_N,\quad X=P^2,\quad L=\log X,\quad
 L^{-A}\le\delta=1-\alpha\le1/10,\quad
 \lambda=\log((2-\alpha)/\alpha),\\
 R=\sum_{\rm trials}\frac1{\log(c+2\eta)}
   \sim\frac{\lambda X}{L^2},\qquad
 \mathfrak S=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right),
 \quad Z=\mathfrak S\lambda X/L^2 .
 \end{gathered}
$$

Here $A>0$ is fixed and $\ell$ denotes a prime. In particular $R$
is independent of $h$. We use $D_h$ for the sum of $2\log r/\log b$
on trials where $b=rs$ is a product of distinct primes. Write
$D_h(u,v)$ when $u<\log r/\log b\le v$, $0<u<v<1/2$. In $E_2(h)$
allow two coprime whole prime powers in place of $r,s$, preserving
the order and weight. Small initial trials where $c$ might have
more than two prime factors are included in these definitions.

We use the following consequences of [MIXED.md, Sections 2–3](MIXED.md).
For any prescribed log saving one may drop $c<Y=X/L^F$ with $F$
sufficiently large. On the retained trials $c=pq$ with primes
$X^{0.43}<p\le q<X^{0.57}$. Up to errors $O_J(X/L^J)$ for any
prescribed $J$, the region is

$$
 Y\le c<X,\qquad c^{\alpha/2}<p\le\sqrt c.
$$

A geometric grid of ratio $1+L^{-B}$ gives a union of
$L^{O(B)}$ rectangles, losing $O(XL^{1-B})$ integer pairs at
boundaries. On this grid the unweighted density in $c$ is
$m(c)=\lambda/\log c$. This follows by the change of variables
$t=pq,\ y=\log p/\log t$ and integration of $dy/(y(1-y))$.
The prime number theorem in small progressions gives arbitrary
log saving even after summing over the rectangles. Constants in
what follows may depend on $A,u,v$ and the requested savings.

## 2. What the determinant gives at gap two

### 2.1 Two tests on one line

Allow $q,s$ to range over positive **integers**, retaining primes
$p,r$ and the size restrictions above including $u<\log r/\log b\le v$.
The determinant forces $p\ne r$ once the primes exceed two. Given
one solution $(q_0,s_0)$ the others lie on

$$
 q=q_0+rk,\qquad s=s_0+pk,\qquad k\in\mathbb Z .
$$

Indeed $p(q-q_0)=r(s-s_0)$ and $(p,r)=1$. Equivalently
$q\equiv-2\eta p^{-1}\pmod r$. Increasing $k$ increases $c$ by $pr$.
For any odd $\ell\nmid pr$ the two zeros of $q,s$ modulo $\ell$
are distinct, since a common zero would imply $\ell\mid 2$.
At two they coincide.

Let $W$ be an even primorial, $W\le L$, and put

$$
 P_0(t)=\mathbf1_{t\ {\rm prime}},\qquad
 g(t)=\frac{W}{\varphi(W)}\frac{\mathbf1_{(t,W)=1}}{\log t},\qquad
 \mathfrak S_W=2\prod_{\substack{\ell\mid W\\\ell>2}}\left(1-\frac1{(\ell-1)^2}\right).
$$

Take $g(1)=0$. Write $D(F,G)$ for the weighted determinant sum
on this enlarged region with factors $F(q)G(s)$. The weight
is always $2\log r/\log b$. Set $I(u,v)=2\log((1-u)/(1-v))$.
The decomposition

$$
 D(P_0,P_0)=D(P_0,g)+D(g,P_0)-D(g,g)
               +D(P_0-g,P_0-g) \tag{1}
$$

is exact on any common region. In particular the directly centered
summand has both signs, even though all four original variables are
positive.

### 2.2 Evaluation of the three comparison sums

For every fixed interior interval and $W\le L$,

$$
 \begin{aligned}
 D(g,g),\ D(P_0,g)&=\mathfrak S_W R I(u,v)+O_J(X/L^J),\\
 D(g,P_0)&=\mathfrak S_W R I(u,v)
                    +O\left(\frac{X\log L}{L^3}\right).
 \end{aligned} \tag{2}
$$

In the first line each sum has the displayed main term. Take $F$
in the lower cutoff $Y$ sufficiently large for each requested $J$.
For the second line the error improves to $O_J(X/L^J)$ if

$$
  v<101/630\qquad\text{or}\qquad u>55/112. \tag{3}
$$

Here are details. In the retained range $p,r$ are coprime to $W$.
With $p,r$ fixed, the allowed $c$ form one interval intersected with
one residue class modulo $pr$. In each period of $W$ parameter
steps exactly

$$
 A_W=\prod_{\ell\mid W}(\ell-\nu_\ell),
 \qquad \nu_2=1,\quad \nu_\ell=2\ (\ell>2)
$$

have both cofactors units. Hence the continuous main term for
$D(g,g)$ is

$$
 \mathfrak S_W\sum_{p,r}\frac1{pr}\int_{\text{allowed }t}
 \frac{2\log r}{\log(t+2\eta)}
 \frac{dt}{\log(t/p)\log((t+2\eta)/r)} . \tag{4}
$$

The prefactor is $A_W W/\varphi(W)^2$. Partial summation costs
$L^{O(1)}$ per pair, giving a power saving since there are at most
$O(X^{1/2+v})$ pairs. The diagonal $p=r$ can be inserted in (4)
with negligible error by the sum of $1/p^2$ for $p>X^{0.43}$.
At fixed $t$ replace the prime sums by integrals using the prime
number theorem with arbitrary log saving. The $p$ integral is
$\lambda/\log t$. The $r$ integral is
$I(u,v)/\log(t+2\eta)$ by setting $x=\log r/\log(t+2\eta)$.
This gives the first comparison with $R$.

For $D(P_0,g)$ impose $r\mid b$ and expand coprimality of $s$ with
$W$ by inclusion-exclusion. Only odd divisors $e\mid W$ matter
because $b$ is odd. The condition $er\mid pq+2\eta$ has mean
$1/\varphi(er)$ by the mixed rectangle estimate, since $er\ll LX^v$.
Consequently the multiplier is

$$
 \frac W{\varphi(W)}\sum_{e\mid W/2}\frac{\mu(e)}{\varphi(er)}
   =\frac{\mathfrak S_W}{r-1}.
$$

Replacing $r-1$ by $r$ in the denominator costs a power saving.
Integrating the two prime coordinates of $c$ gives the same
continuous integral as (4) after prime summation.

For $D(g,P_0)$ reverse the roles. On prime rectangles for $r,s$
the modulus is $ep$, with residue $2\eta$, and the main multiplier
is $\mathfrak S_W/(p-1)$. The same large sieve proof applies to
these rectangles through modulus $\sqrt X/L^{C}$ for suitable
$C$. Both lengths are between fixed positive powers of $X$ and
$X^{1-\kappa}$ for some $\kappa>0$ depending on $u,v$. In the proof
of [MIXED.md, Section 3](MIXED.md) replace the lower exponent $0.43$
by any sufficiently small such $\kappa$. Thus we get (4) up to
$p\le\sqrt X/L^{C+1}$.

For clarity, in either application freeze the weights and sandwich
the moving boundaries on cells of sufficiently fine logarithmic mesh.
All restrictions on the other small prime are intersections of
intervals with endpoints given by fixed powers of the product, or
powers with exponent $\alpha/2$. The boundary estimate follows
by integrating their relative thickness, or summing $1/n$ over
such a boundary interval of relative length $O(L^{-B})$, which
costs $O(L^{-B}+X^{-\kappa})$. The hyperbolic product boundaries
are treated as in Section 1. Use upper and lower cells separately
for each $e$, before the signed subtraction. The grid and $e$-sum
cost only powers of $L$, and each modulus has bounded multiplicity
here since the large prime is greater than $W$. Choose $C$ after
the grid. This justifies using the rectangle estimates with the
weights and domains in (4).

For larger $p$ in $D(g,P_0)$ the two unit restrictions select
$A_W$ reduced classes for $s$ modulo $pW$. For each class the
[Brun–Titchmarsh inequality, Ford, Theorem 2.7](https://ford126.web.illinois.edu/sieve2023.pdf#page=22)
gives $O_{v}(X/(r\varphi(pW)L))$ primes, since $X/(rpW)$ exceeds
a fixed power of $X$. Multiply by $O(W/(\varphi(W)L))$ for $g(q)$.
Using $A_W W/\varphi(W)^2=\mathfrak S_W$ gives $O_v(X/(prL^2))$
per pair. The sum of $1/r$ is bounded, and for
$\sqrt X/L^{C+1}<p\le\sqrt X$ the sum of $1/p$ is $O_C(\log L/L)$.
The corresponding part of (4) has the same upper bound. This proves
the second line of (2).

To get (3), one needs the distribution of $rs$ for moduli $ep$
within log factors of $\sqrt X$, at the **fixed** residue $2\eta$.
There are two applicable dispersion estimates. Let $T$ be the
product of the dyadic scales of $r,s$ and $Q$ the scale of $ep$,
so $Q=T^{1/2+o(1)}$. All margins below are fixed.

* For $v<101/630$ apply [Fouvry–Radziwiłł, Corollary 1.1(iii)](https://arxiv.org/pdf/1811.08672#page=3)
  with the shorter scale $N$ that of $r$. It lies between
  $\exp((\log T)^\epsilon)$ and $T^{101/630-\epsilon}$, and
  $Q\le T^{53/105-\epsilon}$ for small enough $\epsilon>0$.
  The product restriction in that result is handled by splitting
  the dyadic rectangle into the two product ranges $(T,2T]$,
  $(2T,4T]$ using the lower-open convention for dyadic intervals.
* For $u>55/112$ apply [Fouvry–Radziwiłł, Theorem 1.1 on narrow Type II sums](https://arxiv.org/pdf/1812.00562#page=3)
  with $N$ now the **longer** scale, that of $s$. We have
  $1/2<1-v\le\log N/\log T+o(1)\le1-u+o(1)<57/112$.
  This puts $Q$ between $N^{56/23}T^{-17/23+\epsilon}$ and
  $NT^{-\epsilon}$ for sufficiently small $\epsilon>0$.

The sequences are prime indicators restricted to subintervals of
dyadic blocks. The required Siegel–Walfisz property follows by
subtraction of endpoints for small moduli, trivial counting for
larger moduli, and deleting the prime divisors of the auxiliary
coprimality parameter at cost at most its divisor count. The
estimates sum absolute discrepancies over moduli, allowing the
subset $ep$. In their main terms $(rs,ep)=1$ is automatic away
from primes shared with $ep$. Here both $r,s$ exceed $W$, and
in this last range $r<p<s$ for large $X$. Thus the full comparison
uses the same main term, proving (3).

### 2.3 The remaining fixed-gap test

Let $W$ be the largest primorial $\le L$. Suppose either

$$
 \delta L/\log L\longrightarrow\infty
 \qquad\text{or the interval satisfies (3).}
$$

Then (1) and (2) give

$$
 \boxed{\quad
 \frac{D_2(u,v)}{\mathfrak S R}\longrightarrow I(u,v)
 \quad\Longleftrightarrow\quad
 \frac{D(P_0-g,P_0-g)}{\mathfrak S R}\longrightarrow0 .
 \quad} \tag{5}
$$

The discrepancy between the exact trial region and the retained
one in $D(P_0,P_0)$ is negligible by Section 1. When $\delta L/\log L$
diverges, use (5)'s decomposition on $(\epsilon,1/2-\epsilon]$
and the edge bounds of [TWO_BLOCK.md, Section 3](TWO_BLOCK.md).
The full $2\log 2$ limit at gap two is then equivalent to

$$
 \lim_{\epsilon\downarrow0}\limsup_{X\to\infty}
 \frac{|D(P_0-g,P_0-g)|}{Z}=0
$$

with that interval understood. This does not require separate
cancellation on every smaller interval. For thinner strips in the
middle range of exponents the error in (2) need not be $o(Z)$.
For fixed $W$, the centering leaves a known local bias of
$(1-\mathfrak S_W/\mathfrak S) I(u,v)$ on the normalized scale
if the proposed limit holds.

## 3. Individual gaps outside a small exceptional set

For positive even $h$ define

$$
 \mathfrak S(h)=\mathfrak S
       \prod_{\substack{\ell\mid h\\\ell>2}}\frac{\ell-1}{\ell-2},
 \qquad
 B_h(t)=\sum_{\substack{d=\ell^j<\sqrt t\\(\ell,h)=1,\ j\ge1}}
 \frac{2\log d}{d\log(t/d)}\frac{\ell-1}{\ell-2},\qquad
 B_{h,X}=\frac1R\sum_{\rm trials}\frac{B_h(c+2\eta)}{\log(c+2\eta)}.
$$

Write $B^{(1)}$ for the restriction $j=1$. The argument of the size
estimate is the **original partner**, so it requires no enumeration
at the new gaps. The two effects of $\ell\mid h$ are visible in
different places. The singular series increases and the entire
family $d=\ell^j$ disappears from $B_h$.

**Mean-square result.** Fix $\tau>0$ and $J>0$. There is $K$
depending on the fixed parameters such that for
$\sqrt X L^K\le H\le X^{1-\tau}$,

$$
 \frac1H\sum_{\substack{2\le h\le H\\2\mid h}}
 \bigg(
   |D_h-\mathfrak S(h)R B^{(1)}_{h,X}|^2+
   |E_2(h)-\mathfrak S(h)R B_{h,X}|^2
 \bigg)
 \ll_{J,\tau} X^2 L^{-J}. \tag{6}
$$

For a fixed interior interval one can take a **shorter range of gaps**,
$X^v L^K\le H\le X^{1-\tau}$, with

$$
 \frac1H\sum_{\substack{2\le h\le H\\2\mid h}}
  |D_h(u,v)-\mathfrak S(h) R I(u,v)|^2
 \ll_{J,\tau,u,v} X^2 L^{-J}. \tag{7}
$$

In particular for $1/4<x\le2/5$, where $x=\log r/\log b$, the
exponent here is $2/5$ up to log powers. These statements treat
each sign separately. For any prescribed $B>0$, increasing $J$
and then $K$ gives errors $\le Z L^{-B}$ for all but $O(H/L^B)$ gaps.
The parameter $K$ is not asserted independent of the requested saving.

Writing $C,C_{\rm pow}$ as in [TWO_BLOCK.md, Section 2](TWO_BLOCK.md),
define

$$
 C(h)= C-\sum_{\substack{\ell\mid h\\\ell>2}}
             \frac{\ell\log\ell}{(\ell-1)(\ell-2)},\qquad
 C_1(h)=C-C_{\rm pow}-\sum_{\substack{\ell\mid h\\\ell>2}}
             \frac{(\ell-1)\log\ell}{\ell(\ell-2)}.
$$

Thus outside the exceptional set in (6), for sufficiently large $J$,

$$
 \begin{aligned}
 \frac{E_2(h)}{\mathfrak S(h)R}
   &=2\log 2+\frac{2C(h)}L+O_A((\log L)^2/L^2),\\
 \frac{D_h}{\mathfrak S(h)R}
   &=2\log 2+\frac{2C_1(h)}L+O_A((\log L)^2/L^2).
 \end{aligned} \tag{8}
$$

Indeed remove all powers of the indicated primes in the earlier
size calculation, or just their first powers for $C_1$. Expanding
$1/\log(t/d)$ once costs at most a constant times
$L^{-2}\sum_{\ell\mid h}(\log\ell)^2/\ell$ including the higher
powers, for $t\ge Y/2$. This is $O((\log L)^2/L^2)$ by splitting
at $L^2$ and using $\sum_{\ell\mid h}\log\ell\le L$. The same
bound covers extending the removed masses beyond $\sqrt t$ by
using $\log d\ge(\log t)/2$ there. Replacing $\log t$ by $L$ in
the correction costs the same order. For example $C(2)\simeq0.44842$
whereas $C(6)=C(2)-(3/2)\log3\simeq-1.19950$. These are coefficients
of the model at two specified gaps. Equation (8) alone does not
select either gap.

### 3.1 A comparison family with the gap-two model

There is a way to remove the variation of the main term without
imposing a long list of congruences. Take gaps $h=2l$ for primes
$H/4<l\le H/2$ in the range of (6), and let $\langle\cdot\rangle$
be the arithmetic mean over those primes. For large $X$ each
$l>P=\sqrt X$, so

$$
 B_{2l,X}=B_{2,X},\qquad B^{(1)}_{2l,X}=B^{(1)}_{2,X},\qquad
 \mathfrak S(2l)=\mathfrak S(1+O(1/H)).
$$

Indeed $l$ cannot be the base of any smaller block of an original
partner. The prime number theorem gives $\asymp H/\log H$ choices.
Cauchy–Schwarz in (6) therefore costs only $O(\sqrt L)$ in the
root mean square. For any requested $B$ and suitable $K$ we obtain

$$
 \langle |D_{2l}-\mathfrak S R B^{(1)}_{2,X}|\rangle+
 \langle |E_2(2l)-\mathfrak S R B_{2,X}|\rangle
       \ll_B Z L^{-B}.
$$

In particular the fixed-gap question is equivalent to

$$
 \frac{D_2}{\mathfrak S R}\longrightarrow 2\log 2
 \quad\Longleftrightarrow\quad
 \langle |D_2-D_{2l}|\rangle=o(Z).
$$

The two sides agree as tests by the triangle inequality and the
known limit of the size model. The same holds for $E_2$. For the
interval statement (7) the argument already works in its shorter
range of $H$, since only the singular series needs comparison.
These equivalences give a benchmark at other determinants. They
leave the discrepancy at determinant two to be bounded.

The [short-shift continuation](SHORT_SHIFTS.md) estimates the signed
mean for prime shifts down to $X^{2/15+\varepsilon}$ by counting
hits at each partner. At gap two it localizes the discrepancy to
comparisons within the same short interval and residue class.

## 4. Proof of the mean-square results

The point of using the determinant is that either side supplies
a bilinear exponential sum. For (6) use $pq$, whose shorter factor
is at most $\sqrt X$. For (7) use $rs$, whose shorter factor is
at most $(2X)^v$. This changes the threshold for $H$.

The method is related to [Evans, *Correlations of Almost Primes*](https://arxiv.org/abs/2102.12297).
Her principal short-shift result restricts one factor differently.
We give the local Fourier estimate needed here, using the
prime Dirichlet polynomial bound from [Matomäki, Radziwiłł and Tao,
Section 2.4](https://arxiv.org/pdf/1707.01315#page=19).
No shifted-prime conjecture is used.

### 4.1 A local Fourier estimate

Use $e(t)=\exp(2\pi it)$ and $\widehat f(\theta)=\sum_n f(n)e(n\theta)$
on $\mathbb R/\mathbb Z$. Let $\mathcal M$ be the union of the arcs

$$
 |\theta-a/k|\le Q/X,\qquad k\le Q=L^B,\quad (a,k)=1,
$$

and $\mathcal m$ its complement. Consider a rectangle

$$
 S(\theta)=\sum_{m\in I}\sum_{n\in J_0}
       \mathbf1_{m\ {\rm prime}}\mathbf1_{n\ {\rm prime}} e(mn\theta),
$$

where $I\subset[M,2M]$, $J_0\subset[N,2N]$,
$X^\kappa\ll M,N$, and $X/L^{F+2}\le U=MN\le 4X$.
For any $D>0$, with $B,K$ sufficiently large and $H\ge M L^K$,

$$
 \sup_{\theta_0}\int_{\substack{\theta\in\mathcal m\\
                  \|\theta-\theta_0\|\le1/H}}
             |S(\theta)|^2\,d\theta \ll_D U L^{-D}. \tag{9}
$$

Here $\|\cdot\|$ denotes distance to the nearest integer. Approximate
$\theta_0$ by a reduced $a/k$ with $k\le H/L^E$ and
$|\theta_0-a/k|\le 2L^E/(kH)$ using Dirichlet approximation, with
$E$ large compared with $D$ and $K$ larger still. Choose the integer
cutoff $\lfloor H/L^E\rfloor$, so the error is also at most $1/k^2$.

**Large denominator, $k>L^E$.** Apply Cauchy–Schwarz in $m$ and
extend that outer sum to all integers in $I$. Majorize the integration
window by a constant times
$(\sin(\pi H\beta/2)/(\pi H\beta/2))^2$ on the line,
$\beta=\theta-\theta_0$. Its Fourier transform is triangular,
supported in $[-H/2,H/2]$. On expanding the inner square the difference
$j=n-n'$ has $|j|\le H/M$. The triangular weight in $m$ has bounded
variation after taking out $O(1/H)$. Summing the resulting geometric
progression in $m$ bounds the integral by

$$
 \ll\frac{MN}{H}\left(M+
       \sum_{1\le j\le H/M}\min(M,\|j\theta_0\|^{-1})\right)
 \ll \frac U H \left(M+\frac H k+
                   (H/M+k)\log(2k)\right).
$$

For the second inequality split into blocks of length $\lfloor k/2\rfloor$.
Within each, the fractional parts are separated by at least $1/(2k)$,
so one term costs $M$ and the others $O(k\log(2k))$ together.
This proves (9) in this case.

**Small denominator, $k\le L^E$.** Write $\theta=a/k+\beta$.
Here $Q/X<|\beta|\le 3L^E/H$. Split both variables into classes
modulo $k$ so the rational phase is constant, paying at most $k^4$
in the squared estimate. For one pair of classes let
$A(t)=\sum_m m^{it}$ and $B_0(t)=\sum_n n^{it}$ over the respective
prime sets. Set $\gamma=U\beta$,
$T_0=UQ/X$ and $T_1=3UL^E/H$. If $T_0>T_1$ there is nothing to bound.

Choose a fixed smooth $\psi$ supported on $[1/2,5]$, equal to one
on $[1,4]$. Mellin inversion gives the sum on this pair of classes as

$$
 \frac1{2\pi}\int_{\mathbb R}
    A(t)B_0(t)U^{-it}
    \left(\int_0^\infty \psi(z)e(\gamma z)z^{-it}\frac{dz}{z}\right)dt .
$$

For $T_0\le|\gamma|\le T_1$ the inner kernel is
$O_j((|\gamma|+|t|)^{-j})$ outside
$c_0T_0\le |t|\le C_0T_1$, for fixed sufficiently small and
large positive constants $c_0,C_0$. This follows by repeated integration
by parts in $\log z$, since the phase derivative is $2\pi\gamma z-t$.
The discarded contribution to the squared integral in $\beta$ is
$O_j(U T_0^{3-2j})$ using $|A B_0|\ll U$ and integrating first in
$t$, then in $\gamma$. On the retained $t$ range apply Plancherel
first in $\gamma$, then in $\log z$. The factor $\psi(z)/z$ has
compact support away from zero. The squared integral in $\beta$ is
therefore bounded by a constant times

$$
 \frac1U\int_{c_0T_0\le |t|\le C_0T_1}|A(t)B_0(t)|^2\,dt .
$$

For any prescribed $D'$ we have $|A(t)|\ll M L^{-D'}$ here.
Indeed [Matomäki–Radziwiłł–Tao, (29) and Lemmas 2.6–2.7](https://arxiv.org/pdf/1707.01315#page=19)
give the estimate for $\Lambda$ in each class with the factor
$m^{-1/2+it}$, once $|t|$ exceeds a sufficiently large log power
and stays below a fixed power of $M$. Remove higher powers and use
partial summation. The lower threshold holds by choosing $B$ large
after $E,D',F$, since $T_0\ge L^{B-F-2}$. The upper one holds
since $M$ exceeds a fixed power of $X$. Also $T_1\ll N$ because
$H\ge M L^K$. Expanding the square and using
$|\log(n/n')|\gg |n-n'|/N$ gives
$\int_{|t|\le C_0T_1}|B_0(t)|^2dt\ll N^2 L$. This proves (9)
after taking $D'$ and the integration-by-parts order large enough.

### 4.2 From rectangles to determinants

Let $f(c)$ be the trial indicator restricted to $Y\le c<X$, and
let $a(b)$ be the partner weight under consideration restricted to
$Y/2\le b\le 2X$. The omitted trials cost $O(Y+1)$ per gap since
$H\le X^{1-\tau}$. All these functions are bounded by one.

For (6) apply (9) to $\widehat f$. For (7) apply it to
$\widehat a$ for the interval weight. In both cases the grid argument
of Section 1 applies. For $a$ the slope endpoints are fixed and
the weight varies by $O(L^{-B_1})$ in each cell of ratio $1+L^{-B_1}$.
Each admissible prime product is represented at most twice even
before imposing the order. The squared $\ell^2$ error is thus
$O(XL^{1-B_1})$, absorbed by Parseval. Take this mesh first,
then $D$ large enough to sum the polynomially many rectangle bounds,
then $E,B,K$ in (9). This proves the same estimate with right side
$X L^{-D_1}$ for any desired $D_1$ for the chosen transform.

To see why this gives a mean square, let $V(\theta)=\sum_{|h|\le H}
v_h e(h\theta)$ with $\sum|v_h|^2=1$. Divide the circle into intervals
of length comparable to $1/H$ and at most $1/H$. Then

$$
 \sum_I\sup_I |V|^2\ll H\int|V|^2+\int|V V'|\ll H
$$

by the fundamental theorem of calculus and Parseval. If $S$ denotes
the chosen transform and $T$ the other, the minor arc integral paired
against $V$ is bounded in absolute value by

$$
 \left(\int |T|^2\right)^{1/2}
 \left(\int_{\mathcal m}|S|^2 |V|^2\right)^{1/2}
 \ll (H X^2 L^{-D_1})^{1/2}.
$$

Duality gives the required bound on the sum of squares of the minor
arc errors. Conjugation or reversing the sign of the shifts has no
effect. In our convention the correlation is the integral of
$\widehat f(\theta)\overline{\widehat a(\theta)}e(\eta h\theta)$.

### 4.3 The rational arcs

For $\theta=a_0/k+\beta$ in $\mathcal M$, let
$m(t)=\mathbf1_{[Y,X)}(t)\lambda/\log t$. Then for arbitrary $D_2$,

$$
 \widehat f(\theta)=\frac{\mu(k)}{\varphi(k)}\widehat m(\beta)
             +O(X L^{-D_2}). \tag{10}
$$

The transform on the right is a sum over integers. On a new grid,
as fine as required after $B$ has been fixed, use Siegel–Walfisz
on both factors. Their product is uniform on the units modulo $k$.
Averaging the primitive phase over those units gives $\mu(k)/\varphi(k)$.
The variation of $e(\beta t)$ costs $O(1+Q)$ in partial summation.
The change of variables in Section 1 gives the stated density,
and replacing its integral by a sum costs only log powers. This
argument also applies to the interval weight $a$ in (7), with
density $n(t)=\mathbf1_{[Y/2,2X]}(t) I(u,v)/\log t$, since the
slope integral is $2\int_u^v dx/(1-x)$. For these formulas define
the densities to be zero off the specified ranges.

Write $c_k(t)=\sum_{a_0\bmod k}^*e(a_0t/k)$ for the Ramanujan sum.
For (7), multiply the two approximations and integrate. The combined
arc length is $O(Q^3/X)$ so (10) can be used to arbitrary log
accuracy. The $\beta$ integral of the product of the two density
transforms may be extended to the full circle at cost $O(X/Q)$
per denominator before the arithmetic weights, since each transform
is $O(\min(X,\|\beta\|^{-1}))$. Thus the main term is

$$
 \sum_{k\le Q}\frac{\mu(k)^2 c_k(h)}{\varphi(k)^2}
       \sum_t m(t)n(t+\eta h).
$$

The sum of the absolute bounds for the arithmetic weights is
$\ll\sum_{k\le Q}1/\varphi(k)\ll (\log(2Q))^2$.
The inner sum is $R I(u,v)$ to the desired accuracy by Section 1
and $H/Y\ll X^{-\tau}L^F$. The infinite series is $\mathfrak S(h)$
for even $h$, with the tail estimate given below.

For (6) only approximate $\widehat f$. In the main term of (10)
extend each translated density transform to the full circle.
Here the other factor is an arbitrary bounded sequence on $[1,2X]$,
so we detail the error. The arcs of radius $1/(3Q^2)$ around
the fractions are disjoint. On those arcs, beyond radius $Q/X$,
the sum of squared $L^2$ norms of the translated tails weighted
by $\mu(k)/\varphi(k)$ is
$\ll (X/Q)\sum_{k\le Q}1/\varphi(k)$. Outside its own enlarged
arc each individual transform is $O(Q^2)$, so their weighted sum
there, counting only the terms outside their own arcs, is $O(Q^3)$
pointwise. Cauchy–Schwarz against $\widehat a$ gives an error
$\ll X\log(2Q)/\sqrt Q+\sqrt X Q^3$ per gap. Taking $B$ large
makes this sufficient. Fourier inversion now gives

$$
 \sum_b a(b)m(b-\eta h)
      \sum_{k\le Q}\frac{\mu(k)}{\varphi(k)} c_k(b-\eta h). \tag{11}
$$

### 4.4 The factor at a prime dividing the smaller block

Replace $m(b-\eta h)$ by $m(b)$ in (11), costing $O((H+1)Q)$
by bounded variation. The partner is odd for even $h$ on the
actual trials. Therefore choose $a$ supported on odd integers
from the start in (6). Discard the larger block being a higher
power. There are $O(X^{3/4})$ such partners on summing the dyadic
estimate of [TWO_BLOCK.md, Section 3.2](TWO_BLOCK.md), and the
Ramanujan polynomial is $O(Q)$.

Write $b=ds$ with $d=\ell^j$ odd and $s>d$ prime, taking $j=1$
for the four-prime sum. The prime $s$ is automatically coprime to
$d$ and exceeds $\sqrt Y$. For each $d$, Siegel–Walfisz and partial
summation in $s$ replace the prime count by its integral with factor
$1/\log s$, averaging the Ramanujan sum over $s$ a unit modulo $k$.
All endpoints are at most $X/d$ and the sum of $1/d$ costs at
most $O(L)$. Thus arbitrary log saving remains after the $k$-sum.
On changing variables to $t=ds$, (11) becomes, to that accuracy,

$$
 \sum_d \int_{\substack{Y\le t<X\\ t>d^2}}
       \frac{\lambda}{\log t}\frac{2\log d}{\log t}
          \frac{dt}{d\log(t/d)}\,F_{Q,d}(h),
 \quad
 F_{Q,d}(h)=\sum_{k\le Q}\frac{\mu(k)}{\varphi(k)^2}
                \sum_{s\bmod k}^{*}c_k(ds-\eta h).
$$

The coefficient is multiplicative in $k$. At a prime $l$ the full
Euler factor is

$$
 \begin{cases}
  1+c_l(h)/(l-1)^2,&l\nmid d,\\
  1-c_l(h)/(l-1),&l\mid d.
 \end{cases}
$$

Indeed $c_l(t)=l\mathbf1_{l\mid t}-1$. Equivalently the factor is
$l/(l-1)^2$ times the number of nonzero residues $s$ with
$ds\ne\eta h\bmod l$. If $l\nmid dh$ that count is $l-2$.
If $l$ divides exactly one of $d,h$ the count is $l-1$, and
if it divides both the count is zero. This last case explains
the omission from $B_h$. For even $h$ the infinite product is

$$
 F_{\infty,d}(h)=\mathfrak S(h)\,
              \mathbf1_{\ell\nmid h}\frac{\ell-1}{\ell-2}.
$$

**Tail bound.** Both this completion and the one in (7) are valid
in root mean square with error $O(Q^{-1/2})$, uniformly in the
single prime base of $d$. To see this, multiply each absolute
coefficient by $\sqrt k$ and factor the resulting series. At primes
other than $\ell$ its product is bounded by

$$
 C\prod_{l\mid h}(1+C/\sqrt l),
$$

using convergence of $\sum_l l^{-3/2}$. At $\ell$ the new factor
is $\ll 1+\sqrt\ell\,\mathbf1_{\ell\mid h}$. The square of this
upper bound has bounded average over $1\le h\le H$. Indeed expand
as a sum over squarefree divisors of $h$, with nonnegative
coefficients, and use frequency at most $1/m$ for $m\mid h$.
The product of mean bounds converges by $\sum_l l^{-3/2}<\infty$,
with at most one exceptional factor $O(1)$ from $\ell$. Apply the
triangle inequality in mean square over $d$ with the integral
weights, whose sum is $O(XL)$ even trivially. Increasing $B$ absorbs
all losses. In (7) omit the exceptional factor.

The completed integral in (6) is now
$\mathfrak S(h)\int_Y^X \lambda B_h(t)\,dt/\log^2 t$ or its
$j=1$ version. This is $\mathfrak S(h)R B_{h,X}$ to arbitrary
prescribed log accuracy. In detail the weight $B_h(t)/\log t$
has variation $O(L)$ uniformly in $h$ on the retained range by
summing the variation of each term, including its jump at $d^2$.
Use the uniform trial estimate up to each endpoint and partial
summation, moving the argument by the original offset of two at
bounded variation cost. The initial range costs $O(Y)$ before the
singular factor, and $\mathfrak S(h)\ll L^{O(1)}$ by the prime
harmonic sum. This proves (6) and (7).

The order of choices is important. Choose $F$ for the final error,
then the mesh for the minor arc estimate, its saving $D$, the
denominator threshold exponent $E$, and finally $B,K$. The rational
arc and prime progression calculations can request fresh arbitrary
log savings after these choices. None requires increasing $F$ to
absorb $Q$ times the initial range, since the initial trials were
discarded before the Fourier expansion.

## 5. Numerical tests

All runs use $\alpha=0.99$ and truncate the constant $\mathfrak S$
through one million, as in the two-block study.

### 5.1 Fixed gap two

The [line counter](checks/determinant_lines.py) fixes the two
smaller primes $p,r$, solves for $q$ modulo $r$ and walks the
progression in Section 2. It uses the exact prime-square cutoff on
$p$, including the early windows. It checks $r^4>b$ and $r^5\le b^2$
by integer comparisons, giving the interval $1/4<x\le2/5$.
For $P=100003$ the [results](checks/determinant_lines.csv) are

| Side | Integer cofactor pairs | Both prime | $D(P_0,P_0)/(\mathfrak S R)$ |
| :--- | ---: | ---: | ---: |
| CP | 46,161,268 | 369,679 | 0.435649 |
| PC | 46,162,839 | 371,405 | 0.437689 |

For finite $W$, put $M_W=D(P_0,g)+D(g,P_0)-D(g,g)$.
The raw centered sum is $D(P_0,P_0)-M_W$. The adjusted difference
is $D(P_0,P_0)-(\mathfrak S/\mathfrak S_W)M_W$, which accounts
for the different normalizations without fitting a parameter.
Divide both by $\mathfrak S R$.

| $W$ | CP raw | CP adjusted | PC raw | PC adjusted |
| ---: | ---: | ---: | ---: | ---: |
| 2 | -0.226347 | -0.001376 | -0.225011 | 0.000199 |
| 6 | -0.061004 | -0.001513 | -0.059841 | -0.000245 |
| 30 | -0.029492 | -0.001070 | -0.028864 | -0.000356 |
| 210 | -0.016498 | -0.001000 | -0.015745 | -0.000203 |
| 510510 | -0.007085 | -0.000954 | -0.006308 | -0.000159 |

The large change in the raw sum mainly reflects the small primes
left out of $W$. At this endpoint the adjusted differences are
much less sensitive to $W$. The rows with $W>L$ explore finite
choices beyond the analytic range of (2). The runs also use a
finite $\delta L$ of only about $0.23$. They give no error bound
for an individual determinant.

### 5.2 Changing the determinant

The [gap counter](checks/determinant.py) evaluates each even
$2\le h\le 2+W\lfloor X^{3/5}/W\rfloor$ with $W$ the largest
primorial $\le L$. The [data](checks/determinant.csv) summarize
these individual comparisons, include selected gaps, and retain
the earlier shift normalization for cross-checks. The following
table uses $P=9973$ and $D_h/(\mathfrak S(h)R)$, so only products
of two distinct primes on the partner side are included.

| $h$ | CP model | CP actual | PC model | PC actual |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1.251580 | 1.242131 | 1.251493 | 1.256901 |
| 4 | 1.251580 | 1.251232 | 1.251493 | 1.232028 |
| 6 | 1.160128 | 1.150891 | 1.160023 | 1.155051 |
| 10 | 1.196191 | 1.211579 | 1.196117 | 1.189703 |
| 30 | 1.104739 | 1.098087 | 1.104647 | 1.102980 |
| 210 | 1.060749 | 1.055917 | 1.060663 | 1.055253 |

Over all 31,444 even gaps through 62,888 the mean absolute errors
are as follows. In both columns the measured scores have already
been divided by the correct $\mathfrak S(h)R$. The first column
uses the size formula at gap two for every gap. The second removes
the powers of the prime divisors of $h$ in that formula.

| Quantity | Gap-two size formula | Gap-specific size formula |
| :--- | ---: | ---: |
| CP distinct primes | 0.067091 | 0.007342 |
| PC distinct primes | 0.068154 | 0.007850 |
| CP all two-block partners | 0.116931 | 0.007014 |
| PC all two-block partners | 0.117871 | 0.006562 |

Thus a sizeable systematic variation remains after applying the
usual singular series alone. The extra correction is especially
visible for gaps divisible by three. For example the normalized
full CP score averages $1.207455$ on multiples of three and
$1.429845$ on the other even gaps. The predicted means are
$1.204287$ and $1.426205$.

The comparison family in Section 3.1 contains 1,554 gaps at
$P=9973$. The normalized full scores average $1.472890$ for CP
and $1.470798$ for PC. The corresponding gap-two scores are
$1.474065$ and $1.483082$. For each orientation the size formula
is identical across this family, as the rows labeled `prime_half`
in the CSV verify. Each score uses its own singular series.

## 6. Reproduction and scope of verification

From the Lean directory with Python, NumPy and Numba,

```sh
python -B checks/determinant_lines.py
python -B checks/determinant.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_determinant.py) compare the two counters with
direct enumeration on small endpoints. They verify the finite model
by a separate sum over prime powers and compare the results with
all ten earlier [interval counts](checks/two_block_intervals.csv)
and all six [shift averages](checks/two_block_shifts.csv). The
shifted counter stores a score for every odd partner up to the
endpoint plus the shift range. Its largest run uses roughly
400 MB for that table alone.

In the `BitstringSieve.Mixed.Determinant` namespace, `line_iff`
parametrizes the progression from a known solution and
`product_score` identifies the complementary weight for distinct
primes. `common_prime` and `allowed_card` check the local obstructions.
`local_factor` computes the normalized prime factor in Section 4.4.
`center` proves (1), and `center_limit` checks the limit equivalence
assuming the three comparison limits. `exceptional_count` gives
the finite sum-of-squares inequality used to bound exceptional
sets. The distribution results, the analytic estimates leading to
(5)–(8), and the program outputs are outside Lean.
