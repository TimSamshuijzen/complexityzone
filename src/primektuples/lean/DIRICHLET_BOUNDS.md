# Where RH and Dirichlet GRH enter the tuple problem

18 December 2026

There are three useful applications. The strongest one for the original
$k$-tuple transfer concerns **very short averages with one offset fixed**.

| Input | Consequence here | What remains |
|---|---|---|
| RH for $\zeta$ | At most $O_\epsilon(\log^2 R)$ exceptional single-prime windows with $R\le p_n<2R$ | The last exceptions and joint prime conditions |
| Dirichlet GRH | The shifted Hardy–Littlewood mean with only $(\log X)^{2+\epsilon}$ choices per moving offset | The single prescribed pattern |
| Dirichlet GRH | The fixed-shift character sum can be restricted to near-square-root denominators and conductors within logarithmic factors. In [equation (20)](CONDUCTOR_BANDS.md#7-a-centered-correlation-for-the-unresolved-sum) one can remove $X^{.4984}$ characters per index at the largest scales | Cancellation of the remaining phases |

The two character calculations concern different formulas and use
different moduli. Neither converts a sparse estimate into a bound for
the whole sum.

## 1. Which result is available?

[Andrew Sutherland's checks of Alpöge's proof](https://math.mit.edu/~drew/grh/)
and [his checks of the shorter versions](https://math.mit.edu/~drew/shortgrh/)
cover both Mathlib's Riemann hypothesis and the nonvanishing of every
Dirichlet $L$-function for $\Re s>1/2$, with the principal pole excluded.
The latter statement is what we call Dirichlet GRH. It is an additional
result in those developments. We do not infer it from ordinary RH.
The [Clay Mathematics Institute update of 4 December](https://www.claymath.org/news/millennium-prize-problems-update/)
acknowledges the formal verification and describes the ongoing work
on human understanding.

We state the dependencies explicitly. Our local Lean 4.19 project
does not import the external Lean 4.33.1 or 4.35.0 developments.
The separate [power-range package](power/README.md) on Lean 4.33.1
does import the Dirichlet statement, for the result described there.
The deductions using analytic number theory below are paper proofs.
They require no hypothesis about Artin or automorphic $L$-functions.

## 2. RH alone and the individual windows

For fixed $\epsilon>0$, apart from $O_\epsilon(\log^2 R)$ primes
$p_n\in[R,2R)$, the singleton window in the paper satisfies
$$
 \left|\frac{\#\,\mathrm{windowStarts}(\{0\},n)}
                    {\mathrm{expectedCount}(\{0\},n)}
                -\frac{e^\gamma}{2}\right|<\epsilon .          \tag{1}
$$
This strengthens the [cumulative result](transfer/WINDOWS.md) in a
different direction from convergence on every window.

Here and in Section 3 we use the short-interval mean square. Write
$\psi(y,\chi)=\sum_{n\le y}\Lambda(n)\chi(n)$ and let $\delta_\chi$
be 1 for a principal character and 0 otherwise. For $2\le H\le V$,
$L_V=\log(2qV)$, the estimate is
$$
 \int_V^{2V}|\psi(y+H,\chi)-\psi(y,\chi)-\delta_\chi H|^2\,dy
          \ll VH L_V^2+V L_V^4.                              \tag{2}
$$
For $q=1$ this uses ordinary RH. For general $q$ we use Dirichlet
GRH. See [the proof of Lemma 12.3, equation (12.9)](https://arxiv.org/pdf/2612.11180#page=56).
Its two ingredients are the explicit formula and the bound
$O(L_V)$ on the number of zeros per unit interval of ordinates
up to height $V$. Split at $V/H$. Below this height integrate
the derivative of $y^\rho/\rho$ over the shift. Above it use the
two endpoints and sum $1/|\rho|^2$. The mean square of either
zero sum in $\log y$ is bounded by the squared coefficient sum
times $O(L_V)$ by smooth majorization on a bounded interval.
The factors $y^{\pm 1/2}$ here use the critical line.

To deduce (1), first consider the intervals $[m^2,(m+1)^2)$ for
integers $m\in[R,3R]$. Fix $0<\delta<1/10$ and put $h_m=2m+1$.
Group their lengths in bins $[H_0,(1+\delta/8)H_0)$.
There are $O_\delta(1)$ bins. If the Mangoldt mass falls below
$(1-\delta)h_m$, every interval of length $(1-\delta/4)H_0$
starting in $[m^2,m^2+\delta H_0/8]$ has deficit $\gg\delta R$.
If it exceeds $(1+\delta)h_m$, use intervals of length
$(1+\delta/2)H_0$ starting in $[m^2-\delta H_0/8,m^2]$.
These contain the given interval and have excess $\gg\delta R$.
Endpoint conventions cost $O(\log R)$.

For each sign and bin the starting intervals are disjoint.
Each exception costs $\gg_\delta R^3$ in (2), and a bounded
number of dyadic ranges at $V\asymp R^2$ cost $O(R^3\log^2 R)$
in total. Proper prime powers contribute $O(\log^2 R)$ per
square interval by spacing for each exponent. Removing them
and dividing by $\log(m^2)$ gives the same relative estimate
for prime counts, up to $o(1)$.

For large $R$, $p_{n+1}/p_n=1+o(1)$ uniformly in this range by
the prime number theorem. Each prime-square window is a disjoint
union of consecutive integer-square intervals. At most as many
windows as bad intervals can contain an exception. In all other
windows the prime count per unit length is
$(1+O(\delta)+o(1))/(2\log p_n)$. Candidates there are exactly
primes, and the expected density is
$(e^{-\gamma}+o(1))/\log p_n$ by Mertens' product theorem.
Choosing $\delta$ sufficiently small proves (1).

In particular only $O(\log^2 R)$ windows in this range can
contain fewer than four primes. This does not exclude an infinite
exceptional sequence.

## 3. Short averages for every fixed pattern

Use the notation of the [multiset transfer](transfer/README.md#what-the-average-counts).
Fix a nonempty pattern $\mathcal H$ of $k$ distinct nonnegative
offsets and an anchor $a\in\mathcal H$. Put $L=\log X$,
$W=\prod_{p\le z}p$, $z\to\infty$. Let $T$ be an integer with
$$
             T\ge L^{2+\epsilon},\qquad WT\ll X/L .          \tag{3}
$$
Under Dirichlet GRH, take each $t_h$ independently from
$\{0,\ldots,T-1\}$ or each from $\{1,\ldots,T\}$. With
$\mathcal H_t=\{a\}\cup\{h+Wt_h:h\ne a,\ h\in\mathcal H\}$,
we have
$$
 \boxed{\displaystyle
 \frac1{T^{k-1}}\sum_t \frac{L^k}X\,\pi_{\mathcal H_t}(X)
                         =\mathfrak S(\mathcal H)+o(1).}     \tag{4}
$$
The case $k=1$ is the prime number theorem. The following
examples illustrate the range for $k\ge2$.

* Take $z=\lfloor\log\log X\rfloor$ and $T=\lceil L^{2+\epsilon}\rceil$.
  Then $W=L^{1+o(1)}$ and every offset moves by at most
  $L^{3+\epsilon+o(1)}$. For twins the positive choices give
  only gaps $2+W,\ldots,2+TW$ in steps of $W$.
* Take $z=\lfloor c\log X\rfloor$ with any fixed $0<c<1$.
  Then $W=X^{c+o(1)}$. One may use the same short list or the
  original list ending at $\lfloor X/((z+1)W)\rfloor$.
  This makes the cutoff explicit for each fixed pattern.

Eventually $W$ exceeds the diameter of the pattern. All the
offsets remain distinct, and the original local conditions at
every prime up to $z$ are preserved. In particular every moved
pattern is admissible if the original one is.

### Variance with the starting residue allowed to vary

Put $\theta_0(m)=\mathbf1_{m\ {\rm prime}}\log m$ for $m\ge1$
and $\theta_0(0)=0$. Write
$$
 B_J(n)=\frac1J\sum_{j=1}^J\theta_0(n+jW),\qquad
 b(n)=\frac W{\varphi(W)}\mathbf1_{(n,W)=1}.
$$
For $L^2\le J\le 2T$ and $X/L^2\le V\le 2X$, $JW\le V/2$,
$$
 \sum_{V\le n<2V}|B_J(n)-b(n)|^2
       \ll V L^2/J+\sqrt X L^3 .                           \tag{5}
$$
The same estimate holds on subintervals, with the original
right hand side.

First use $\Lambda$ and unit residues. For real $y$ sum the
squared progression errors over all units $r\bmod W$ in
$(y,y+JW]$, each centered at $JW/\varphi(W)$. By character
orthogonality the result is the **average**, over characters,
of their squared errors in (2). For $n\equiv r\bmod W$ and
$n\le y<n+W$ this progression contains exactly
$n+W,\ldots,n+JW$. Thus the integral for residue $r$ pays
$W$ times the squared error at each such $n$, on disjoint
intervals. Integrate the sum over $[V,2V+W]$, use (2) on
at most two dyadic intervals, and divide by $WJ^2$.
This gives $O(VL^2/J)$ with no loss of $\varphi(W)$.
The proper-power contribution to the squared norm is
$O(\sqrt X L^3)$ by Jensen's inequality and counting prime
powers up to $O(X)$ for each translate. For nonunits all
prime indicators are zero here because $n+jW>W$.
This proves (5).

### Products of the short averages

We record the moment bound needed so the exponent $2+\epsilon$
does not grow with $k$. For any fixed integer $s\ge 1$ and
any consecutive block of $J\ge L^2$ translates in $[0,2T]$,
let $B$ be the average of $\theta_0(n+h+Wj)$ on the block.
Then
$$
 \frac1X\sum_{0\le n\le X} B(n)^s\ll_s (\log L)^{O_s(1)} .  \tag{6}
$$
The same is true of $b(n+h)$ by Mertens. Expand the power
and group the $s$ indices according to their $r$ distinct
values. There are $O_s(J^r)$ choices. The upper-bound sieve
for $r$ distinct translates gives at most
$O_s(X(\log L)^{O_s(1)}/L^r)$ simultaneous prime values.
Thus this part of (6) costs $(L/J)^{s-r}(\log L)^{O_s(1)}$.

For clarity, the sieve bound here is uniform in the translates.
Use the [Selberg upper bound as in Green–Tao (1.8)](https://arxiv.org/pdf/math/0405581#page=4).
On an interval of length $N\asymp X$ or $N\asymp X/L$,
sieve the translates by primes up to $N^{c_s}$ for a sufficiently
small fixed $c_s>0$. The residue count at squarefree $d$ is
$N\nu(d)/d+O(\nu(d))$ with $\nu(d)\le s^{\omega(d)}$.
The fixed-dimension upper sieve at level $N^{1/2}$ applies
since $\nu(p)\le r$ and the total divisor-weighted error is
$N^{1/2}(\log N)^{O_s(1)}$. The product of local factors
is $\ll_s L^{-r}(\log L)^{O_s(1)}$. Indeed outside primes
dividing the product of nonzero differences the occupancy
is $r$. The product of differences is $O_s(X^{O_s(1)})$.
Mertens through $L$ bounds the correction for primes up to $L$,
and larger prime divisors have bounded reciprocal sum.
An occupied full residue system forces at least one of the
primes to be small. Values at most $N^{c_s}$ cost
$O_s(N^{c_s})$ in any case. This also proves the version
with $X$ replaced by $N$ in the numerator of the counting bound.

### Keeping one offset fixed

It suffices first to count with weight $\theta_0$ in every
position. Discard $n<A$ where $A$ is a sufficiently large
constant times $X/L$ so that $A\ge 20WT$ eventually. The
shorter-interval sieve just proved, applied to each pattern
separately, bounds the discarded normalized count by
$O_k((\log L)^{O_k(1)}/L)=o(1)$ both with these weights and
with weight $L$ per prime. Above $A$ the two weights agree
to relative error $O(\log L/L)$.

Take $U=\lfloor T/L^{\epsilon/2}\rfloor$. For each
$0\le i<U$ change the start to $m=n-Wi$, then average over
$i$. The anchor now has index $i$. In the zero-based version
the other indices run from $i$ to $i+T-1$. Each range contains
$[U,T)$ and is contained in $[0,T+U)$, with integer endpoints.
In the positive version add one to both bounding ranges for
the moving offsets. Bound the common $m$ range from below by
$[A,X-WU]$ and from above by $[A-WU,X]$. All weights are
nonnegative, so both resulting bounds are products of
**independent averages** summed over $m$, divided by $X$,
times $(1\pm U/T)^{k-1}$. These factors tend to one.

In either bound replace each average in turn by $b(m+h)$.
All lengths are $\gg L^{2+\epsilon/2}$. Apply (5) with
the start translated by $h+W(j_{\min}-1)$, splitting into
dyadic intervals with total length $O(X)$. They may be
chosen with $V\ge A/4$ and $JW\le V/2$. Consequently each
replacement has normalized mean-square error
$O(L^{-\epsilon/2}+X^{-1/2}L^4)$. By Cauchy–Schwarz and
Hölder with (6) at $s=2(k-1)$, the change in each normalized
product sum is $o(1)$.

Finally $\prod_{h\in\mathcal H} b(m+h)$ has period $W$
and period mean
$$
 \prod_{p\le z}(1-\nu_p(\mathcal H)/p)(1-1/p)^{-k}.
$$
Both summation intervals have length $(1+o(1))X$, and the
incomplete period costs $O(W(\log L)^{O_k(1)}/X)=o(1)$.
The displayed product tends to $\mathfrak S(\mathcal H)$.
This proves (4). In particular the all-zero displacement
has weight only $T^{1-k}$. Even a correct average on this
short range is compatible with its absence.

The [centered correlation calculation](NEIGHBOR_CORRELATIONS.md#1-statements)
strengthens this to a mean-square error bound with
$T=\lceil L^\beta\rceil$ for fixed $\beta>2k+2$ and
$z=\lfloor\log L\rfloor$. It also bounds signed changes on
moving just one position and isolates a fixed-gap obstruction.

## 4. Two uniform consequences for nonprincipal characters

Here are the individual estimates we need for the fixed-shift
arguments. Suppose $\xi$ is nonprincipal of modulus $q$ and
$q,\,2+|t|,\,N\ll X^{O(1)}$. Under Dirichlet GRH, uniformly for
intervals $I\subset[N,2N]$ with $N\ge1$,
$$
 \left|\sum_{p\in I}\xi(p)p^{it}\right|\ll\sqrt N L^C,
 \qquad
 \left|\sum_{j\in I}\xi(j)j^{it}\right|\ll\sqrt N X^{o(1)}.   \tag{7}
$$
In the first sum $p$ runs over primes. The distinction between
a logarithmic loss and $X^{o(1)}$ matters in Section 6.

For completeness, one proof uses contour shifting. In $\Re s>1/2$
choose the analytic logarithm of $L(s,\xi)$ matching its Euler
series on the right. Center a disk at $2+iv$ with
$|v|\le X^{O(1)}$. In the disk of radius $3/2-1/(4L)$ the
real part of this logarithm is $\ll L$, by the elementary
polynomial growth bound (partial sums of $\xi$ are bounded
by $q$). At the center the logarithm is bounded. The
Borel–Carathéodory inequality gives $O(L^2)$ for the logarithm
in radius $3/2-1/(2L)$, and Cauchy's estimate gives
$O(L^3)$ for $L'/L$ through radius $3/2-1/L$.

For the first estimate apply truncated Perron to $-L'/L$
with the imaginary shift $-it$, at endpoints halfway between
integers, and move from $1+1/L$ to $1/2+1/L$. Take height
$X^{C_1}$ with $C_1$ larger than the fixed polynomial exponents
by at least 10. The truncation and horizontal sides cost
$O(1)$ by the endpoint separation and the preceding bounds.
The vertical integral costs $\ll\sqrt N L^4$.
Remove the proper prime powers at cost $O(\sqrt N L^2)$
and use partial summation to remove $\log p$.

For the second estimate, for fixed $0<\sigma<1/4$ use the same
disk argument with fixed margins. On radius $3/2-\sigma/2$
the logarithm is $O_\sigma(L)$ and on radius $1/2$ it is
$O(1)$. The three-circles theorem on the **logarithm** gives
$O_\sigma(L^{1-c_\sigma})$ on radius $3/2-\sigma$ for some
$c_\sigma>0$. Hence $|L(s,\xi)|\le X^{o(1)}$ from
$1/2+\sigma$ to $1+1/L$. Perron now gives
$O_\sigma(N^{1/2+\sigma}X^{o(1)})$ and $\sigma$ is arbitrary.
This is the usual [GRH to Lindelöf implication](https://publications.ias.edu/sites/default/files/Perspectives%20on%20the%20Analytic%20Theory%20of%20L-functions.pdf#page=9)
in the region needed here. Imprimitive characters are allowed
throughout.

## 5. More characters in the weighted estimate

Work with the **original prime slots** of
[the logarithmic separation (14)](JOINT_FACTORS.md#6-what-this-removes-from-the-prime-sum)
before expanding prime indicators. Use the notation of
[the paired transform (5)](PHASE_PAIRING.md#2-undoing-the-phases-inside-the-correlation).
In particular $m=pa'\ell'$, $Y=PE$, $q=rp'a\ell\asymp Z$,
$Z=X^{x+\delta+\rho}$, $P=X^x$, $E=X^\eta$, $r=X^\rho$.
The index is $I=(q,c,b)$, $c<X^{.0133}$, $b\mid c$,
$d=q/c$, $l=c/b$, $g=(H,l)$, $F_0=Fg/l$ and $H=X^{o(1)}$.

For each $I$ choose a set $\mathcal J_I$ of primitive characters
modulo $d$, even after seeing the coefficients. Keep only the
chosen terms of $T_I$ in (5) of that note, calling the result
$T_I^{\mathcal J}$. Under Dirichlet GRH we get
$$
 \boxed{\displaystyle
 \sum_I |T_I^{\mathcal J}|^2
   \ll \frac{r X^{o(1)}}{Z^3YF}
               \sum_I\frac{|\mathcal J_I|^2}{b}.}             \tag{8}
$$
Weights of modulus at most one on the selected characters are
allowed. In particular the requested bound $X^{-.0132+o(1)}/(ZPF)$
holds for this part whenever
$$
 |\mathcal J_I|\le X^\kappa,\qquad
 \kappa=\frac{x+\delta+\eta-.0132}{2}.                       \tag{9}
$$
This gives $.4898$ uniformly and **$.4984$** at
$x=.206$, $\eta=\delta=.402$. The earlier
[large sieve allowance](CONDUCTOR_BANDS.md#6-a-large-sieve-across-the-moduli)
at this corner was $.3887$ in the exponent per modulus.
It remains available for more general coefficients.

### The two factors of a character coordinate

Up to a scalar of size at most $X^{o(1)}/(bYZF\sqrt d)$,
each coordinate is the product
$$
 \left(\sum_{(m,c)=1} A_m\bar\chi(m)\right)
 \left(\sum_{k_0\asymp F_0}C_{(l/g)k_0}\chi(k_0)\right).
$$
This follows directly from $a_\chi R_I(\chi)$, using
$|\tau_d(\bar\chi)|=\sqrt d$ and $\varphi(d)l/\varphi(q)
\ll X^{o(1)}/b$.

The $m$ sum splits into three prime intervals with independent
Mellin twists. Conditions on products of residues modulo divisors
of $2hr$ expand in characters with absolute coefficient sum one
for each prescribed unit class. These primes exceed $c$.
Every new twist of $\bar\chi$ is nonprincipal, since otherwise
its primitive conductor $d$ would divide $2hr$, whereas
$d\gg X^{.205+.3939-.0133}$ and $2hr\le X^{.000001+o(1)}$.
Thus (7) bounds this factor by $\sqrt Y X^{o(1)}$.

For the other sum use the actual [periodic phase (4)](CONGRUENCE_ERRORS.md#2-the-modular-inverse-and-its-frequency).
After restricting the frequency to multiples of $l/g$ it has
the form $e(Ak_0/r)$ with integer $A$, where $e(t)=\exp(2\pi i t)$.
The Fourier factor in $k/F$ has bounded variation
$O(1+|\xi|)$ on the scaled block for Fourier parameter $\xi$.
The smooth Fourier integral has the same cost with this one
extra moment, by integration by parts. The other separated
Mellin frequencies may be truncated at polynomial height with
arbitrary power accuracy.

Split according to $v=(k_0,r)$ and put $k_0=vj$. On the units
modulo $r/v$ the periodic factor has a character expansion with
absolute coefficient sum at most $\sqrt{r/v}$ by Parseval.
If $\chi(v)=0$ the term vanishes. Otherwise the characters on
$j$ are again nonprincipal by the conductor comparison. By (7)
and partial summation the bound per $v$ is
$\ll X^{o(1)}(1+|\xi|)\sqrt{r/v}\sqrt{F_0/v}$
on nonempty intervals. Summing proves the bound
$\sqrt{rF_0}X^{o(1)}$ after accounting for the Fourier moment.
This reasoning needs the small rational phase and the smooth
Fourier superposition. An arbitrary fixed additive twist in
[the more general bound (3)](PHASE_PAIRING.md#1-statement)
need not have these properties.

Squaring the single-coordinate estimate gives
$$
 \frac{X^{o(1)}Y rF_0}{b^2Y^2 Z^2 F^2 d}
                \ll \frac{r X^{o(1)}}{b Z^3YF}.
$$
The triangle inequality proves (8). There are $Z X^{o(1)}$
indices and $X^{2\kappa}=ZE X^{-.0132}/r$, giving (9).

These are removals in the positive square of
[the phase identity (4)](PHASE_PAIRING.md#2-undoing-the-phases-inside-the-correlation).
By the triangle inequality for its square root, the desired bound
on the full expression is equivalent at this scale to the same
bound on the complementary vector. Orthogonal projection of the
weights onto the chosen characters also contracts the norm used
to bound the centering and excluded shifts. No cancellation with
an uncontrolled cross term is presumed. At $r=1$ the full modulus
can have size $X^{.608}$, leaving a difference of $.1096$ in
the character-count exponents. This is a support comparison,
distinct from the $.0062$ gap in the previous mean square.

## 6. The earlier fixed-shift sum near the square root

Return to the [remaining sum (15)](RELATIVE_PHASE.md#5-a-single-remaining-sum)
for $\Delta(G_H)$. Here $Q=\sqrt X$ and $d$ is the denominator
in the smooth divisor identity, **different** from the conductor
in Section 5. The left input consists of $ab\ell sr$ and the
right of $pqjf$ with [the original boxes](JOINT_SPECTRUM.md#1-statements-and-conventions).
The optional $s=1$ is allowed. All the other positions are
primes of size at least $X^{11/150-o(1)}$.

Start with [the removal of the small conductor regions](PRINCIPAL_MULTIPLES.md).
Use the remaining rectangle
$$
 X^{.465}<d\le 2Q,\qquad
 k_F>dX^{-.057},\qquad k_T>dX^{-.02},
$$
where $k_F,k_T$ are the two primitive conductors. The fixed list
of joint tests (13)–(14) of the relative phase note may be
imposed at the end. Restoring those entries now costs $o(1)$
by the same operator norm estimate on this rectangle.

**Dirichlet GRH reduction.** For a sufficiently large fixed $A$,
one may restrict this rectangle further to
$$
 \boxed{\quad Q/L^A\le d\le 2Q,\qquad
             d/k_F\le L^A,\qquad d/k_T\le L^A.\quad}          \tag{10}
$$
The discarded contribution is $o(1)$ in the original normalization
at shift two. For this additional removal one may save any prescribed
logarithmic power by increasing $A$. The errors of the earlier
reductions retain their original bounds.

### A mean square for each character

Write $X_{d,\chi}(\beta)$ for the left coefficient in (15) and
use $Y_{d,\chi}$ for the right. Put $V=LQ/d$. By
[the weight and overlap estimates (8)](RELATIVE_PHASE.md#2-a-complete-numerator-sum-for-the-original-count)
it suffices to integrate over $|X\beta|\le V$. On either side
we claim, for every retained character,
$$
 \varphi(d)\int_{|X\beta|\le V}|X_{d,\chi}(\beta)|^2\,d\beta
                    \ll L^C V .                             \tag{11}
$$
In this rectangle $d/k_F<X^{.057}$ and $d/k_T<X^{.02}$.
A product divisible by a prime $p\mid d$ has numerator
dependence factoring through $U_{d/p}$. Its character coefficient
is zero unless $p\mid d/k$, impossible for a prime of the
sizes above. Thus only units occur, even for nonsquarefree $d$.
The additive Gauss coefficient has magnitude at most
$\sqrt{k}/\varphi(d)$ by the
[imprimitive Gauss formula](JOINT_SPECTRUM.md#removing-factors-of-the-denominator).

For one box, let $P(t)$ be the sum of $\xi(m)(m/X)^{it}$
over its prime products, with $\xi$ the corresponding
nonprincipal character modulo $d$. It factors over the prime
slots. Equation (7) gives $|P(t)|\ll\sqrt X L^C$ throughout
$|t|\le X^2$. Insert a fixed smooth cutoff $w$ supported in a
compact subset of $(0,\infty)$ and equal to one on the scaled
product range. Put $u=X\beta$. Mellin inversion expresses the
remaining additive sum as
$$
  \frac1{2\pi}\int P(t)
        \left(\int w(y)e(uy)y^{-it}\frac{dy}{y}\right)dt .
$$
For $|t|\le C_0 V$ the squared $L^2(du)$ norm, even on the
whole line, is $\ll\int_{|t|\le C_0 V}|P(t)|^2dt$. This is
Plancherel first in $y$, then in $\log y$ as in
[the Mellin transfer](JOINT_SPECTRUM.md#simultaneous-values-in-mellin-inversion).
For $|u|\le V$ and $|t|>C_0V$ with $C_0$ sufficiently large,
the inner integral is $O_j(|t|^{-j})$ by integration by parts.
Use the same GRH bound up to $X^2$ and the trivial $O(X)$
afterwards. This tail also costs $O(X V L^C)$ in squared norm
on the requested range, even if $V$ is only logarithmic.
Divide by $X$ for $d\beta$, multiply by $k/\varphi(d)\ll L^C$,
and sum over the logarithmically many boxes at polynomial
logarithmic cost. This proves (11).

### Summing the cost

The matrix $A_d$ in [equation (1)](RELATIVE_PHASE.md#1-phase-estimate)
is unitary, the smooth weight is bounded and $\lambda\asymp L^2/X$.
For any two individual selections of $m_d,n_d$ characters at $d$,
Cauchy–Schwarz and (11) bound this denominator's normalized
contribution by
$$
       \ll \frac{L^C}{X} V\sqrt{m_d n_d}
        \ll \frac{L^{C+1}}{Q}\frac{\sqrt{m_d n_d}}{d}.         \tag{12}
$$
Taking $m_d,n_d\le d$ removes all $d<Q/L^A$ at cost
$O(L^{C+1-A})$. On one side the number with $d/k>L^A$ is
at most $d\sum_{v\mid d,\ v>L^A}1/v$, since each conductor
$k$ gives at most $k$ characters. Now
$$
 \sum_{d\le 2Q}\sum_{\substack{v\mid d\\v>L^A}}\frac1v
                \le 2Q\sum_{v>L^A}v^{-2}\ll Q/L^A .
$$
Applying Cauchy–Schwarz in $d$ in (12) costs $O(L^{C+1-A/2})$
for this selection against the whole opposite vector. Remove
the two sides successively. This proves (10). The relative
conductor tests may now be reapplied since the new cuts are
separate orthogonal projections.

### What would still have to cancel?

Even character vectors with **constant absolute values** can
attain norm one in the pairing. Put $n=\varphi(d)$ and fix
$a_0\in U_d$. In the character basis take
$z_\chi=\overline{\chi(a_0)}/\sqrt n$ on every character.
Then $\sum_\chi z_\chi\chi(a)=\sqrt n\,\mathbf1_{a=a_0}$
by orthogonality. Using this vector for both inputs in (1)
of the relative phase note gives exactly $e(2a_0/d)$.
For prime $d$ deleting the principal entry changes the pairing
by at most $2/\sqrt n$ by unitarity. More generally the
divisor sum above bounds the mean squared norm discarded from
these flat vectors by $O(L^{1-A})$ for $d\asymp Q$, using
$d/\varphi(d)\ll L$.

This example addresses an argument based solely on coefficient
sizes. It makes no claim that the actual prime products behave
this way. The estimate still needed is a bound for their
**relative phases** at the same denominator, or cancellation
across the denominators in (10). In particular we have not
proved the $.094$ bound, the unrestricted weighted estimate
(20), or a fixed twin or $k$-tuple asymptotic.

## 7. Verification

[DirichletBounds.lean](BitstringSieve/DirichletBounds.lean)
checks 13 finite steps including residue orthogonality, the two
translated boxes, averaging the anchor, the cost of replacing a
factor, selected character bounds, exponent calculations and
the example of coherent phases. It uses no new axiom.
[Independent checks](checks/test_dirichlet_bounds.py) test the
lattice identity, the translated boxes, the conductor counts,
the flat example and the exponents on finite inputs.
Neither these tests nor the local Lean module verifies the
external RH proof or formalizes the asymptotic arguments.
