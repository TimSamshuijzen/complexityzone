# Centered correlations of neighboring patterns

This note studies the difference between the fixed pattern and the
[short shift average](DIRICHLET_BOUNDS.md#3-short-averages-for-every-fixed-pattern).
There are two distinct conclusions.

* For actual primes, under Dirichlet GRH, a longer polylogarithmic average
  controls **squared errors**. We can keep all but one offset fixed
  and measure how the count changes. We can also evaluate the
  Hardy–Littlewood prediction for almost all the patterns in a box.
* For the original pattern the same calculation bounds **parts of
  its error**. A finite construction shows why even very accurate
  estimates at every other shift, the correct proper subpatterns
  and many more local exclusions can miss the entire contribution
  at shift zero.

The fixed-pattern lower bound remains open. In particular we do
not assume continuity of prime counts as a function of the gap.

## 1. Statements

Put $L=\log X$, $z=\lfloor\log L\rfloor$,
$W=\prod_{p\le z}p=L^{1+o(1)}$, and $w=W/\varphi(W)$.
Write $\theta(n)=\log n$ for primes and zero otherwise, including
nonpositive integers. For a finite set $K$ put
$$
 C(K)=\frac1X\sum_{1\le n\le X}\prod_{h\in K}\theta(n+h),
 \qquad
 \mathfrak S(K)=\prod_p\frac{1-\nu_p(K)/p}{(1-1/p)^{|K|}},
$$
where $\nu_p$ counts distinct residues. The starts are integers.
Fix an admissible pattern $H$ of $k\ge2$ nonnegative offsets.
Use $T=\lceil L^\beta\rceil$ with fixed $\beta>2k+2$.
All the hypotheses on $T$ below are asymptotic. The earlier signed
average only needs $\beta>2$.

### Moving one offset

Choose $h\in H$, put $P=H\setminus\{h\}$ and write
$C_t=C(P\cup\{h+Wt\})$. For $b_q(m)=(q/\varphi(q))\mathbf1_{(m,q)=1}$
define the conditional comparison
$$
 A=\frac1X\sum_{\sqrt X\le n\le X}
          b_W(n+h)\prod_{a\in P}\theta(n+a).
$$
This takes the actual prime starts of the other $k-1$ positions
and tests the one missing position against every prime up to $z$.
Write $\overline C=T^{-1}\sum_{t=1}^T C_t$. Then $A\ll_H 1$ and
$$
 \boxed{\displaystyle
 |\overline C-A|^2+
 \frac1T\sum_{t=1}^T|(C_0-C_t)-(C_0-\overline C)|^2
 \ll_{H,\beta} A\left(\frac{L^{k+1}}{w\sqrt T}
                   +\frac1{z\log z}\right)+X^{-1/3}.}        \tag{1}
$$
In fact the left side is exactly the mean of $|C_t-A|^2$.
The bound holds for negative shifts as well. This is a conditional
density estimate even when no asymptotic is available for $P$.

### Moving all but one offset

Keep $a\in H$ at $t_a=0$, let $0\le t_h<T$ independently for
the other positions and put $H_t=\{h+Wt_h:h\in H\}$. Then
$$
 \boxed{\displaystyle
 \frac1{T^{k-1}}\sum_t |C(H_t)-\mathfrak S(H_t)|^2
        \ll_{H,\beta}\frac{L^{k+1+o(1)}}{\sqrt T}.}            \tag{2}
$$
The same result holds for the box $1\le t_h\le T$ off the anchor.
The comparison uses each pattern's **own** singular series.
It converges uniformly to $\mathfrak S(H)$ in these boxes.
Thus the fraction of individual patterns with any fixed positive
error tends to zero. This strengthens the signed mean, where
positive and negative errors could cancel.

For pairs we can omit the $o(1)$ in the exponent in (2).
For example take $H=\{0,2\}$, $T=\lceil L^8\rceil$. For each
fixed $\delta>0$ at most $O_\delta(L^7)$ of the positive shifts
satisfy $|C_t-\mathfrak S(\{0,2+Wt\})|\ge\delta$.
All gaps are at most $L^{9+o(1)}$. Section 6 explains what
this says about the original count. The bound allows an
exception at the original gap.

In particular, suppose on a sequence of $X$ that
$C(H)\le\mathfrak S(H)-3\delta$ for some fixed $\delta>0$.
Uniform convergence of the local factors and (2) then force
$C(H_t)-C(H)\ge\delta$ except on a fraction
$O_\delta(L^{k+1+o(1)}/\sqrt T)$ of the box. Conversely,
if for every $\delta>0$ the fraction with
$|C(H_t)-C(H)|<\delta$ is at least $L^{k+1-\beta/2+\eta}$
eventually for some $0<\eta<\beta/2-k-1$, the fixed pattern
has the Hardy–Littlewood asymptotic. For each $\delta$ such
a set must include a displacement within $\delta$ of its
own prediction. This persistence condition is an additional
hypothesis. A single exceptional point has box weight
$T^{1-k}$, well below the error budget in (2).

### Unweighted counts and local factors

The normalized unweighted count $L^k\pi_K(X)/X$ differs from
$C(K)$ by $O_{H,\beta}(1/L)$ uniformly for these patterns.
Indeed the prime-tuple upper sieve on $[V,2V]$, $V\ge\sqrt X$,
gives $O(V/L^k)$ starts. On $[X/2^{j+1},X/2^j]$ each log
differs from $L$ by $O(j+1)$. Sum $(j+1)2^{-j}$ and handle
the first $\sqrt X$ starts trivially. This includes the
difference at $n=0$. Consequently (2) for unweighted counts
has an additional $O(L^{-2})$ on the right.

Here and below the sieve constants are uniform. Every difference
between distinct positions is nonzero and of size $L^{O(1)}$.
The local factors through $z$ agree with those of $H$.
Outside this range only primes dividing the product $\Delta$ of
the absolute differences can give a factor $1+O_k(1/p)$ instead
of $1+O_k(1/p^2)$. Since $\log\Delta=O_{H,\beta}(\log L)$,
$$
       \sum_{\substack{p\mid\Delta\\p>z}}\frac1p
        \le \frac{\log\Delta}{z\log z}\ll_{H,\beta}\frac1{\log z}.
$$
This proves the asserted uniform convergence and bounds the
singular series for all subpatterns. The fixed-dimension upper
sieve applies as in the
[short-average moment bound](DIRICHLET_BOUNDS.md#products-of-the-short-averages).

## 2. A local model for every frequency

Set $D=\lceil\sqrt{2T}\rceil$, $B=D^2$ and $M=2B$.
Use $e(t)=\exp(2\pi i t)$, the Möbius function $\mu$ and
$c_d(n)=\sum_{a\bmod d}^{*} e(an/d)$. Define
$$
 R(n)=b_W(n)
       \sum_{\substack{v\le D\\(v,W)=1}}
          \frac{\mu(v)}{\varphi(v)}c_v(n),\qquad f(n)=\theta(n)-R(n).
                                                               \tag{3}
$$
In particular $v=1$ contributes $b_W$. These are signed weights.
For **any** integer $d\ge1$ we have
$$
 b_{Wd}(n)=b_W(n)
        \sum_{\substack{v\mid d\\(v,W)=1}}
          \frac{\mu(v)}{\varphi(v)}c_v(n).                    \tag{4}
$$
This follows by multiplying $1-c_p(n)/(p-1)$ over $p\mid d$
outside $W$. It handles shared prime factors and powers in $d$.

For an integer translate $h$ of polylogarithmic size and any real
$\alpha$ write
$$
 F_h(n,\alpha)=\frac1B\sum_{j=0}^{B-1}f(n+h+Wj)e(\alpha j).
$$
We prove the following estimate uniformly in $\alpha$.
$$
 \boxed{\displaystyle
       \frac1X\sum_{-BW\le n\le X}|F_h(n,\alpha)|^2
              \ll_\beta L^2/D.}                             \tag{5}
$$
The implied constant can depend on the fixed power bounding $h$.
The subtraction in (3) deals with rational frequencies at which
centering only by $b_W$ would leave a large local term.

### The short progression estimate

The analytic input is [equation (2) of the GRH note](DIRICHLET_BOUNDS.md#2-rh-alone-and-the-individual-windows),
also proved in [Lemma 12.3, equation (12.9)](https://arxiv.org/pdf/2612.11180#page=56).
As in [the starting-residue argument](DIRICHLET_BOUNDS.md#variance-with-the-starting-residue-allowed-to-vary),
for $q=Wd$, $1\le d\le D$ and $1\le J\le D$, it gives
$$
 \frac1X\sum_n\left|\sum_{j=0}^{J-1}
       (\theta(m+qj)-b_q(m+qj))\right|^2
          \ll J L^2 + L^4/q + X^{-1/3},                     \tag{6}
$$
where $m=n+h'$ and $h'$ is any polylogarithmic translate.
The range of $n$ is that of (5). In detail, integrate the
unit-residue errors for intervals of length $qJ$ and average
over all characters of modulus $q$ by orthogonality. Each
lattice sum at $m$ occurs on a starting interval of length $q$
beginning at $m-q$. Divide by $qX$. Dyadic ranges above
$\sqrt X/2$ have total length $O(X)$ and $qJ$ is polylogarithmic.
Below $\sqrt X$ use the trivial bound. Omitting proper powers
costs $O(J^2 X^{-1/2} L^3)$ by Cauchy–Schwarz. On the nonunit
classes there are no primes above $q$. Keeping the $L^4/q$
term allows even the shortest partial sums.

### Approximate the phase and subtract its exact local density

Choose a reduced fraction $a/d$, $d\le D$, with
$\|\alpha-a/d\|\le1/(dD)$ by Dirichlet approximation.
Write $\alpha=a/d+\xi$ modulo one with $|\xi|\le1/(dD)$.
Split $0\le j<B$ by residue modulo $d$ and then into consecutive
groups of at most $D$ terms in that progression. There are at
most $B/D+d\le2D$ groups. On each, the rational phase is constant
and the other phase has bounded variation since $|\xi|dD\le1$.
Every initial segment of the group has normalized $L^2$ norm
at most $O(L\sqrt D)$ with $\theta-b_{Wd}$ by (6), since
$D\ge L^2$. Partial summation and the triangle inequality,
followed by division by $B$, give $O(L/\sqrt D)$ in norm.

It remains to replace $b_{Wd}$ by $R$. Write
$K_B(t)=B^{-1}\sum_{j<B}e(jt)$, with $j$ starting at zero.
By (3) and (4) only $v\le D$ with $v\nmid d$ remain. Their
squared norm is at most
$$
 \ll w^2
  \sum_{\substack{v\le D,\ v\nmid d\\(v,W)=1}}
       \frac1{\varphi(v)^2}
       \sum_{u\bmod v}^{*}|K_B(\alpha+uW/v)|^2
       +X^{-1/2}.                                            \tag{7}
$$
Indeed use $b_W(n+h)\le w$ before squaring the remaining sum.
The distinct reduced fractions $u/v$ are orthogonal up to an
incomplete period of length at most $D^2$ in $n$. All coefficients
and their number are polylogarithmic.

For $v\le D/2$ each distance $\|\alpha+uW/v\|$ is at least
$1/(dv)-1/(dD)\ge1/(2dv)$, since $v\nmid d$ and $(v,W)=1$.
The remaining points are spaced by at least $1/v$. Thus the
inner sum is $\ll (dv/B)^2$ by the geometric sum estimate.
For $v>D/2$ the same spacing gives $O(1+v^2/B^2)$ even if
one point is resonant. Using $v/\varphi(v)\ll\log(2D)$ gives
$O(w^2\log^2(2D)/D)$ in (7), absorbed by $O(L^2/D)$.
This proves (5).

## 3. From frequencies to errors at individual shifts

Let $g$ be any complex coefficient supported on $1\le n\le X$,
and let $G$ denote its short transform with the same $B,W$ and
no extra translate. Set
$$
 \begin{aligned}
 E(t)&=\frac1X\sum_n\overline{g(n)}f(n+h+Wt),\\
 Z_j&=\frac B{MX}\sum_n \overline{G(n,j/M)}F_h(n,j/M),
                          \qquad 0\le j<M,\\
 \omega_t&=1-|t|/B\qquad (|t|<B).
 \end{aligned}
$$
All $n$ sums here may run over the integers as $g$ or $G$
restricts the support. Expansion of the two short sums gives
$$
 Z_j=\frac1M\sum_{|t|<B}\omega_t E(t)e(jt/M),\qquad
 \omega_t E(t)=\sum_{j<M} Z_j e(-jt/M).                       \tag{8}
$$
Indeed $B-|t|$ ordered pairs have difference $t$.
The grid of length $2B$ separates all these signed lags.
In particular **the original error is $\sum_j Z_j$**.

Normalize squared norms by $1/X$. Orthogonality in $j$ and
translation of $n$ give $\sum_j\|G(\cdot,j/M)\|_2^2
=(M/B)\|g\|_2^2$. Apply Cauchy–Schwarz at each $j$ and (5).
Parseval in (8) and $\omega_t\ge1/2$ for $|t|\le T$ give
$$
 \frac1T\sum_{|t|\le T}|E(t)|^2
     \ll \sum_{j<M}|Z_j|^2
     \ll \frac{L^2}{D}\|g\|_2^2 .                             \tag{9}
$$
This is where centering at all the small divisors matters.
It gives a bound for absolute squares before averaging over the
other displacements.

## 4. One moving position and actual fixed partners

Take $g(n)$ equal to the product over $P$ on $[\sqrt X,X]$,
restricted to $(n+h,W)=1$. This restriction is exact there
for all $|t|\le T$ as the moving prime would otherwise be a
divisor of $W$. In (9) we have
$\|g\|_2^2\ll L^{k-1}A/w$, simply by bounding one copy of each
logarithm and retaining the other copy. Starts below $\sqrt X$
cost $X^{-1/2+o(1)}$ in the count.

The contribution of $R$ in place of $\theta$ is $A$ plus
$$
 \sum_{\substack{1<v\le D\\(v,W)=1}}\frac{\mu(v)}{\varphi(v)}
    \sum_{u\bmod v}^{*} e(uWt/v)
       \sum_{r\bmod v} m_{v,r}e(ur/v),\qquad
 m_{v,r}=\frac1X\sum_{n+h\equiv r\bmod v}g(n)b_W(n+h).
                                                               \tag{10}
$$
We have $\sum_r m_{v,r}=A$ and $0\le m_{v,r}\ll 1/v$.
For the latter bound, fix an allowed start modulo $W$ and
the indicated class modulo $v$. There are
$W\prod_{p\le z}(1-\nu_p(H)/p)\ll W/w^k$ allowed classes
modulo $W$. In the progression of step $Wv$ the upper sieve
for the $k-1$ partners costs at most
$$
    \ll \frac{X}{Wv L^{k-1}}
            \left(\frac{Wv}{\varphi(Wv)}\right)^{k-1}.
$$
If a fixed class forces a small divisor there are no such
prime starts. Otherwise sieve outside $Wv$ as in Section 1.
Here $v/\varphi(v)\ll 1$ since $v\le L^{O(1)}$ has no prime
factor at most $z$. Multiply by the log weights, $w/X$, and
the number of classes. This proves the claimed bound, including
$A\ll1$ by taking $v=1$.

For a fixed $v$, Parseval over **all** $u$ bounds the squared
sum of the inner Fourier coefficients by $v\sum_r m_{v,r}^2
\ll A$. The fractions $uW/v$ in (10) are distinct modulo one
and separated by $1/D^2$. The additive large sieve gives a
mean square over $1\le t\le T$ of at most
$$
 \ll (1+D^2/T)A
 \sum_{\substack{v>1\\p\mid v\Rightarrow p>z}}\frac{\mu^2(v)}{\varphi(v)^2}
 \ll A/(z\log z).
$$
For the last step expand $\prod_{p>z}(1+1/(p-1)^2)-1$ and
use the prime number theorem. The large sieve here also follows
directly by majorizing the interval by a constant times a
squared sinc function centered at its midpoint with Fourier
support inside $(-1/D^2,1/D^2)$ and integral $O(D^2)$.
Poisson summation leaves only equal frequencies.
Combining with (9) and the variance identity proves (1).

## 5. All but one position moving

### Replacing the prime weights

Telescope the product of $k$ prime weights to the product of
$k$ copies of $R$. Each difference contains one $f$.
Fix the other displacements and apply (9) in the position
carrying $f$. The other $k-1$ factors, each $\theta$ or $R$,
satisfy
$$
                 \|g\|_2^2\ll L^{k-1+o(1)}.                  \tag{11}
$$
Here are details. Every fixed absolute moment of $R$ is
$L^{o(1)}$ in normalized counting measure. From
$c_v(n)=\sum_{d\mid(v,n)}d\mu(v/d)$,
$$
 |R(n)|\ll w\log^2(2D)\sum_{\substack{d\le D\\d\mid n}}1.
$$
Indeed use $v/\varphi(v)\ll\log(2D)$ and sum over multiples
of $d$. In the $s$th moment the average divisibility condition
costs the reciprocal of the least common multiple plus $O(1/X)$.
The reciprocal sum is bounded by the Euler product through $D$
with local factor $1+\sum_{j\ge1}((j+1)^s-j^s)/p^j
=1+O_s(1/p)$, hence by a power of $\log(2D)$.
The endpoint errors total $O(D^s/X)$. Fixed translates satisfy
the same estimate.

For $r$ prime factors the average of their product to power
$2p$ is $\ll L^{(2p-1)r}$ by the upper sieve of Section 1.
Use Hölder with $p>1$ arbitrarily close to one and the moment
bounds just proved for the remaining factors. This proves (11)
in the sense of a bound with every fixed positive loss in the
exponent. For $k=2$ either factor has squared norm $O(L)$.

If the replaced position was the fixed anchor, choose a moving
position as the new anchor. Subtract its displacement from all
indices and translate the start by the corresponding multiple
of $W$. The new indices lie in $[-T,T]$ and determine the
old ones uniquely since the old anchor was zero. Extending
the nonnegative squared errors to this larger box costs a
bounded factor depending on $k$. The endpoint error from
translation is $X^{-1+o(1)}$ since all weights and shifts are
polylogarithmic. Thus (9) applies also in this case.
Summing the fixed number of differences by Cauchy–Schwarz
proves (2) with the model product mean as comparison.

### The model mean, uniformly including the original pattern

For any of these patterns $K$ we have
$$
       \frac1X\sum_{n\le X}\prod_{h\in K} R(n+h)
          =\mathfrak S(K)+O(D^{-1+o(1)}),                    \tag{12}
$$
where $n$ starts at 1. Expand (3). For each choice of the $k$
denominators we can average over a period, costing $X^{-1+o(1)}$
in total since the periods divide $W\prod v_i$ and all sizes
are polylogarithmic. At primes through $z$ this gives the exact
local factor of $K$. At $p>z$ put $u_p(n)=-c_p(n)/(p-1)$.
A nonempty subset $S\subset K$ of positions whose denominators
contain $p$ contributes the local average
$$
      a_p(S)=\frac1p\sum_{n\bmod p}\prod_{h\in S}u_p(n+h).
$$
A singleton gives zero. If $p\nmid\Delta$, at most one position
has $u_p=-1$ at any residue and all the others have
$u_p=1/(p-1)$. Hence $\sum_{S\ne\varnothing}|a_p(S)|\ll_k p^{-2}$.
For $p\mid\Delta$ the bound is $O_k(1/p)$, by separating the
at most $k$ exceptional residues. Summing over all subsets gives
the mean of $\prod_h(1+u_p(n+h))$, exactly the desired local
factor.

If some denominator exceeds $D$, the product of all distinct
primes used exceeds $D$. For any fixed $0<\sigma<1$ the omitted
absolute mass is at most
$$
 \ll_{k,\sigma} D^{-\sigma}
      \exp\left(O_k\left(\sum_{p\mid\Delta}p^{\sigma-1}\right)\right)
           \le D^{-\sigma} L^{o(1)}.
$$
Indeed the unexceptional primes cost a convergent product and
the sum over the $O(\log L)$ exceptional primes is
$O_\sigma((\log L)^\sigma)$. Let $\sigma$ approach 1.
This proves (12), completes (2), and allows the comparison to
be made at a single pattern even though the prime replacement
was only controlled in mean square.

## 6. What is controlled at the original gap?

Here fix $H=\{0,h\}$ with $h>0$ even, including $h=2$.
Use $g(n)=\mathbf1_{[1,X]}(n)f(n)$ in (8).
Then uniformly for $|t|\le T$,
$$
 C_t-\mathfrak S(\{0,h+Wt\})=E(t)+O(D^{-1+o(1)}).             \tag{13}
$$
Indeed the mixed means of $\theta$ with $R$ equal the mean of
$R$ with $R$ up to $X^{-1/2+o(1)}$. In a term of $R$ with
denominator $v$ the other prime is tested only modulo $Wv$.
The prime number theorem in these progressions under Dirichlet
GRH, by [the individual character estimate](DIRICHLET_BOUNDS.md#4-two-uniform-consequences-for-nonprincipal-characters)
and the principal term, replaces that prime by $b_{Wv}$.
By (4) this is exactly the part of $R$ with denominators dividing
$v$. Every other term of $R$ has a prime occurring in only one
denominator and has mean zero on its period. Incomplete periods
and shifts of the endpoints cost $X^{-1+o(1)}$. Expand $f f$
and use (12) to obtain (13).

### Neighboring differences

Let $\Delta_t f(n)=f(n)-f(n+Wt)$. Changing variables in two
terms gives
$$
 \frac1{2X}\sum_{n=1}^X \Delta_t f(n)\Delta_t f(n+h)
       = E(0)-\frac{E(t)+E(-t)}2+O(X^{-1+o(1)}).
                                                               \tag{14}
$$
By (9) the left side estimates $E(0)$ with mean squared error
$O(L^3/\sqrt T)$ over $1\le t\le T$. Thus if the original
gap is deficient by a fixed amount, that deficiency must
appear in the **same signed direction for almost every
symmetric difference**. For example, if twins are finite
the left side for $h=2$ tends in mean square to $-2C_2$,
where $2C_2=\mathfrak S(\{0,2\})$.

For twins take $h=2$ and $T=\lceil L^8\rceil$ in this test.
If on arbitrarily large $X$ the left side exceeds $-2C_2+\delta$
for a fixed $\delta>0$ on a number of shifts whose ratio to
$L^7$ is unbounded, there are infinitely many twins. Indeed
$E(0)\le-2C_2+\delta/2$ allows only $O_\delta(L^7)$ such shifts
by (9) and (14). The product of differences still contains
the original same-start product when expanded. Its one-sided
bound must come from extra arithmetic information. We have
not established that bound.

The [factorization tests](ROUGH_CHANGES.md#1-two-tests-excluding-every-twin-start)
give a restriction on (14) for twins. Under Dirichlet GRH a
deficit at the original gap forces an explicit lower bound on
the frequency of opposite changes with specified prime factors
at the two empty positions. If twins are finite, this exceeds
the prediction of the Section 7 construction. There is also
an [unconditional alternative](ROUGH_CHANGES.md#6-an-unconditional-alternative-using-only-neighboring-counts)
using the triangular mean of counts at gaps $Wd$, $1\le d<T$.

### Removing individual frequencies and their pairings

The shift average in (1) at $k=2$ has a direct spectral
description. Write
$$
 m_j=1-\frac1T\sum_{t=1}^T \omega_t^{-1}e(-jt/M),\qquad
 Y_j=m_j Z_j .
$$
Here $|m_j|\le3$. Equations (8) and (13) give
$$
 C_0-\overline C =
  \mathfrak S(H)-\frac1T\sum_{t=1}^T \mathfrak S(\{0,h+Wt\})
      +\sum_{j<M}Y_j+O(D^{-1+o(1)}).                          \tag{15}
$$
The first difference is $o(1)$ by Section 1. In (5) both
factors are now centered. The truncation of $g$ to $[1,X]$
affects its transform on only $O(BW)$ boundary starts at
polylogarithmic cost. By Cauchy–Schwarz and (9),
$$
      \max_j|Y_j|\ll L^2/D,\qquad
      \sum_j|Y_j|^2\ll L^3/D.                               \tag{16}
$$
Consequently one may discard **any** $o(D/L^2)$ frequencies
from the difference between the fixed count and the average. For comparison,
the second bound alone would permit $o(D/L^3)$ frequencies.

In the square of the remaining sum one may also discard any
family of ordered pairs with at most $o(D/L^3)$ partners per
row and per column. This follows by bounding
$2|Y_i Y_j|\le |Y_i|^2+|Y_j|^2$ on the selected pairs.
Taking $T=\lceil L^8\rceil$ permits $o(L^2)$ individual
frequencies and then $o(L)$ partners per row and column,
including a band around the diagonal. The frequency removals
are first made in the amplitude, which is bounded by the
upper sieve and (15). The remaining long-range pairings
still need signed cancellation.

These inequalities alone cannot make the final sum small.
Even $E(t)=c\mathbf1_{t=0}$ has $Z_j=c/M$ at every frequency,
with arbitrarily small individual values and squared sum
$|c|^2/M$, yet $\sum_j Z_j=c$. The following construction
exhibits the corresponding issue at the level of integer sets.

## 7. A test of what the neighboring data can force

Fix $b>\beta+2$. For each sufficiently large $X$ there exists
a set of positive integers in $[1,X+\lceil L^b\rceil]$ with the
following simultaneous properties. Use $L$ times its indicator
as the weight.

1. Its members have no prime divisor up to
   $y=\exp((\log L)^2)$.
2. There is **no translate of $H$** in the set.
3. Every nonzero displacement in the box of (2) has its own
   predicted normalized count $\mathfrak S(H_t)$ to within
   $O_A(L^{-A})$ for each fixed $A>0$. The same holds for
   every nonempty proper subpattern, including those at zero.

The construction even works for all sets $K$ of at most $k$
offsets in $[-L^b,L^b]$ that contain no translate of $H$,
for any sufficiently large fixed $b$. There are only
$L^{O_{k,b}(1)}$ tests. Indeed a moved $H_t$ with a nonzero
index has diameter at least $W-\operatorname{diam}(H)$,
eventually greater than the original diameter. No proper
subpattern can contain $H$.

### Preserving the local factors

Let $U(n)$ equal $\prod_{p\le y}(1-1/p)^{-1}$ when $n$ is
coprime to every such prime, and zero otherwise. For all
these sets $K$, the empirical mean of $\prod_{h\in K}U(n+h)$
equals $\mathfrak S(K)+O_A(L^{-A})$. To justify the use of
this large cutoff, apply the two Bonferroni bounds to the
forbidden residue events, stopping at consecutive orders near
$J=\lceil\log L\rceil$. For a selection of $j$ primes the
Chinese remainder theorem gives the expected density with
error at most $k^j/X$. The total rounding cost through $J+1$
is $X^{-1}\exp(O((\log L)^3))=X^{-1+o(1)}$. The gap between
the two density bounds is at most
$(k\sum_{p\le y}1/p)^{J+1}/(J+1)!$, smaller than every fixed
power of $1/L$. The normalizing product costs
$O_k((\log y)^k)$ by Mertens. Beyond $y$ the local factors
differ from 1 by $O_k(p^{-2})$ since $y$ exceeds every
difference. Nonpositive endpoints affect only a polylogarithmic
number of starts.

### Forbidding exactly the prescribed configuration

For each possible translated pattern $m+H$ choose independently
a uniformly random vector of $k$ bits of **odd parity**, one
bit on each position of that translate. Use all translates
meeting the finite sample, including boundary translates.
Mark $n$ as eligible only when all $k$ bits assigned to it
by the $k$ translates containing it are zero. A translate
of $H$ can never be entirely eligible.

Every proper projection of an odd-parity vector is uniform.
Fixing all but one bit leaves exactly one completion, and one
can sum over further unobserved bits. Hence on any set
containing no translate of $H$ all observed bits are independent
fair bits. Eligibility there is independent with probability
$2^{-k}$ at each site.

Independently thin eligible sites $n$ with retention probability
$2^k U(n)/L$, which is at most one for large $X$ by Mertens.
The expected normalized count on each tested pattern is exactly
the local model mean above, up to endpoints. Two start indicators
for a fixed test are independent unless their sites share a
thinning variable or an odd-parity vector. For each start this
excludes only $O_k(1)$ other starts, by taking differences of
the test offsets and of the offsets in $H$. The variance of
each normalized count is $O_k(L^{2k}/X)$. Chebyshev and a union
bound give simultaneous errors at most $X^{-1/4}$ for some
realization. This proves all three assertions.

This is an $X$-dependent comparison set, with no assertion of
Dirichlet GRH or any explicit formula for it. It separates
the information in the local restrictions, proper subpatterns
and neighboring counts from the additional arithmetic
information needed at the fixed pattern. In particular
controlling only those counts more accurately cannot finish
the argument. The unresolved estimate in (14) involves how
the two changes occur **at the same start**.

## 8. Verification

[NeighborCorrelations.lean](BitstringSieve/NeighborCorrelations.lean)
checks 14 finite steps including the short product, inversion,
energy transfer, sparse pairings, symmetric differences and
the odd-parity completion. The analytic estimates and the
probabilistic existence proof are outside Lean.
[Independent checks](checks/test_neighbor_correlations.py)
exercise the local model, signed lags, finite frequency
identities, exponent calculations and the construction.
