# The forced prime and the exact factorization at shift two

The [single-hit question](SINGLE_HIT.md#6-the-remaining-signed-estimate)
asks for $\limsup\Delta(G_H)\le .094$. **This is open.** The
following results retain the prime conditions on both $j$ and $f$.

* On the part where the smaller residual prime has exponent at
  most $.074$, the signed upper bound is below $.09398$. This
  is a bound on a restriction of the original sum at shift two.
* For the full count at shift two, we evaluate the part of its
  Fourier integral near all reduced fractions of denominator
  at most $X^{1/3-\eta}$, for any fixed small $\eta>0$. It gives
  the comparison mean up to $o(1)$ in the original units. The
  remaining signed term is a single integral on the complement.
* A mean square bounds the number of large coefficients on this
  complement. It gives the desired bound for almost all of a
  family of other shifts. It allows an exception at two.

The [subsequent pairing estimate](GAUSS_PAIR.md) extends the
rational arcs through $X^{.445}$ at the fixed shift and reduces
the exceptional set exponent to $.555$.

The distinction between the first two results matters. The first
restricts the integers being counted. The second keeps all the
integers and restricts frequency space. Their bounds cannot be
added to conclude the desired estimate.

## 1. The count and its comparison mean

Use the [original intervals, mesh and normalization](SINGLE_HIT.md#1-the-split).
To recall them, put $L=\log X$, $b_0=11/150$, $l=.1929$, $z=.2$,
and use uppercase letters for exponents to base $X$. The primes
$a,b,p,q,j$ have exponents in

$$
 [.201,.202),\quad [.203,.204),\quad [.205,.206),\quad
 [.230,.240),\quad [.250,.260)
$$

respectively. Keep the full geometric cells of ratio $1.01$
for $p,q,j$, with left endpoints $p_0,q_0,j_0$. Let $\mathcal T$
be the set of products $pqjf$ with $f$ prime in
$[.5X,.6X)/(p_0q_0j_0)$. These products have unique representations.
Set

$$
 Y=|\mathcal T|\sum_{a,b}\frac1{(a-1)(b-1)},\qquad
 \mathfrak S=2\prod_{\pi>2\text{ prime}}(1-(\pi-1)^{-2}),\qquad
 \lambda=\frac{L}{\mathfrak S Y}\asymp\frac{L^2}X .
$$

Write $m=ab\ell s r$, with $\ell$ prime in $(X^l,X^z]$,
$s=1$ or a prime in $(X^{b_0},X^l]$, and $r$ prime.
For $m+h\in\mathcal T$ and $|h|\le X^{1-\epsilon}$,
$W=\log_X m$ lies in $[.999,1]$ for all sufficiently large $X$.
With $E=\log_X\ell$ and $U=\log_X s$,

$$
 R=W-A-B-E-U\in[.2001,.4031],\qquad R\ge.393\quad(s=1).
$$

Thus $r$ is forced above the whole band. It is the unique such
prime in $c=m/(ab)$, and $\ell$ is the unique band prime.
This parametrizes precisely the remaining test $G_H$.
The sum over $a,b$ counts choices as in the original sample.

Let $H_h$ be $\lambda$ times the number of these tuples for
$m+h\in\mathcal T$. In particular $H_2=H$. Put
$M_H=[G_H]_W/\rho$ with the
[original comparison weight](FACTOR_CONTRAST.md#1-keeping-the-two-prescribed-primes).
Here the subscript $W$ denotes that weight. It is unrelated to
the exponent of $m$. Exactly,

$$
 \Delta(G_H)=H_2-M_H=[(J_i-1/\rho)G_H]_W ,
 \qquad J_i=\mathbf1_{(abc+2)/(pq)=jf\ \text{in the required cells}} .
$$

For independent exponents $A,B,E$ with probability densities
proportional to $1/A,1/B,1/E$ on their intervals put
$D=1-A-B-E$ and $g=\log(z/l)$. The
[ordinary interval comparison](FACTOR_CONTRAST.md#5-counting-the-recovered-part-in-the-comparison)
gives

$$
 M_H=\mathcal M+o(1),\qquad
 \mathcal M=g\,\mathbb E V(D),\qquad
 V(D)=\frac1D+\int_{b_0}^{l}\frac{du}{u(D-u)}
 =\frac{1+\log\!\left(l(D-b_0)/(b_0(D-l))\right)}D . \tag{1}
$$

The first term comes from $s=1$. The second integrates out the
smaller prime $s$. In each case the final prime $r$ supplies
the reciprocal of its exponent. The weights on $a,b$ are
asymptotically proportional to $1/(ab)$.

Since $V$ is decreasing and convex by its integral representation,
Jensen's inequality and the chord from $.394$ to $.4031$ give

$$
 .2199<.03614 V(.39859)<\mathcal M
 <.03615\frac{V(.394)+V(.4031)}2<.2201 . \tag{2}
$$

Here $.03614<g<.03615$ and $.39855<\mathbb E D<.39859$
by the reciprocal-density means. Thus the original signed target
would imply $\limsup S_1<4.7561$ and $\liminf Z>.5409$ by
[the single-hit bounds](SINGLE_HIT.md#5-consequences-for-the-original-sample).
Even $.0979$ would suffice for $4.76$.

### A part of the signed estimate at the actual shift

Restrict $G_H$ to $s$ prime with $U\le .074$, calling the new
test $G_0$. Write $\mathcal M_0$ for (1) with just the integral,
ending at $.074$. The same ordinary intervals occur in the
[short-prime upper bound](SINGLE_HIT.md#how-much-more-fits-below-476)
and in $[G_0]_W/\rho$. In fact $s$ is the unique short prime and
the condition on $r$ in the other factor of the convolution is
independent of $s$. Thus $\limsup[G_0]_w\le92.7\mathcal M_0$
and $[G_0]_W/\rho=\mathcal M_0+o(1)$. Subtract **before**
rounding the common mean. Since $u(.394-u)$ increases here,

$$
 \boxed{\limsup\Delta(G_0)
 \le91.7\mathcal M_0
 \le91.7\frac{.03615(.074-b_0)}{b_0(.394-b_0)}
 <.09398.} \tag{3}
$$

The corresponding uncentered upper estimate is $.095004$
rounded up. The restriction in (3) excludes the prime quotient
case $s=1$ as well as primes $s>X^{.074}$.

## 2. A frequency reduction for the full count

Write $e(x)=\exp(2\pi i x)$ and
$T(\alpha)=\sum_{t\in\mathcal T}e(\alpha t)$.
Let $F(\alpha)$ sum $e(\alpha m)$ with multiplicity over the
products in Section 1. Use the following harmless finite support
convention to keep the factors independent. Subdivide each prime
range on the $m$ side into dyadic intervals, taking
$X^{.2}<r\le X^{.404}$ and including $s=1$ separately. Retain
whole boxes whose product range meets $[.45X,.65X]$. They cover
every contributing tuple and have $m\asymp X$. Both sums are
over $L^{O(1)}$ boxes. On the $t$ side use the original mesh
boxes including their exact $f$ intervals. The coefficients on
integers in either sum are bounded because the number of prime
factors is bounded. Orthogonality gives

$$
 H_h=\lambda\int_{\mathbb R/\mathbb Z}
 F(\alpha)\overline{T(\alpha)}e(h\alpha)\,d\alpha .
$$

Fix $0<\eta<1/30$ and put $P_*=X^{1/3-\eta}$. Let $\mathfrak A$
be the union over reduced fractions $a'/d$ with $1\le d\le P_*$
of the arcs

$$
 |\alpha-a'/d|\le P_* /(dX) \pmod 1 .
$$

These arcs are disjoint since $2P_*^2<X$. Let
$\mathfrak m$ be their complement. We prove

$$
 \boxed{\Delta(G_H)=
 \lambda\int_{\mathfrak m} F(\alpha)\overline{T(\alpha)}
                         e(2\alpha)\,d\alpha + o(1).} \tag{4}
$$

In fact the integral over $\mathfrak A$ in the formula for $H_h$
equals $\mathcal M+o(1)$ uniformly for even $h$ with $|h|\le X^{1-\epsilon}$
with $(d,h)\le2$ for all $d\le P_*$. This includes $h=2$.
The proof uses the fixed shift in the sum over reduced numerators.
Replacing that sum by absolute values at the outset loses the
saving.

## 3. Small denominators and the main term

Throughout the proof an arbitrary logarithmic saving means
$O_A(X L^{-A})$ in the unnormalized integral, for any fixed
$A>0$. First take $d\le L^K$, with $K$ fixed sufficiently
large as specified in Section 4. In these arcs first consider
$|\beta|=|\alpha-a'/d|\le L^B/X$ with $B$ sufficiently large
depending on $K$ and the desired saving.

Fix the other factors and apply Siegel–Walfisz to the forced
prime $r$ in $F$ and to $f$ in $T$, with partial summation.
All other factors are units modulo $d$. Thus the central
approximations are

$$
 F(a'/d+\beta)=\frac{\mu(d)}{\varphi(d)}\widehat V_F(\beta)
          +O_C(XL^{-C}),\qquad
 T(a'/d+\beta)=\frac{\mu(d)}{\varphi(d)}\widehat V_T(\beta)
          +O_C(XL^{-C}) .
$$

Here $\widehat V(\beta)=\int V(x)e(\beta x)\,dx$.
For $k=ab\ell s$, each retained $r$ interval $I$ contributes
$\mathbf1_{x/k\in I}/(k\log(x/k))$ to $V_F(x)$. Define $V_T$
in the same way using $k=pqj$ and the mesh interval for $f$.
The relative variation of the phase on any prime interval costs
$O(1+L^B)$ and $C$ is arbitrary. Integration by parts gives
both transforms the bound $O(X/(1+X|\beta|))$, by summing
reciprocal products. Hence the continuous main integral may be
extended to the real line with arbitrary logarithmic saving
by taking $B$ large.

After the numerator sum and Fourier inversion its value before
normalization is

$$
 \sum_{d\le L^K}\frac{\mu(d)^2 c_d(h)}{\varphi(d)^2}
       \int V_F(t-h)V_T(t)\,dt,
 \qquad c_d(h)=\sum_{a'\bmod d}^{*} e(ha'/d).
$$

For the allowed shifts the sum agrees term by term with the
one for $h=2$ since $h$ is even. Its limit is $\mathfrak S$ by
the absolutely convergent Euler product. The $V_T$ integral is
$(1+o(1))|\mathcal T|$. Uniformly on its support, $t-h$ is in
the range covered by the retained boxes, so

$$
 V_F(t-h)=
 \frac1L\sum_{a,b,\ell,s}\frac{1}{ab\ell s}
       \left(\frac1{D-U}+O(1/L)\right)
 =\frac{\mathcal M+o(1)}L\sum_{a,b}\frac1{(a-1)(b-1)} .
$$

Indeed $D-U$ stays bounded away from zero. The dyadic intervals
for $r$ tile the required range, and partial summation in the
other primes gives (1). Normalization now gives $\mathcal M+o(1)$.

### The parts of these arcs outside their centers

Here and below we use a transfer from additive frequency to
Dirichlet polynomials. For any coefficients $b_n$ of size
$X^{O(1)}$ on $n\asymp X$, write $D_b(t)=\sum b_n n^{it}$.
For $|\beta|\le B_1/X$,

$$
 \left\|\sum_n b_n e(\beta n)\right\|_{L^2(d\beta)}
 \ll X^{-1/2}\left(\int_{|t|\le T_1}|D_b(t)|^2\,dt\right)^{1/2}
       +O(X^{-100}), \qquad T_1\ge X^{\eta/3}\max(1,B_1).
 \tag{5}
$$

To see this insert a smooth cutoff $w(n/X)$ equal to one on
the support, compactly supported away from zero. Invert
$w(y)e(X\beta y)$ in $\log y$. For $|t|>T_1$ its Mellin
transform is $O_N(|t|^{-N})$ by integration by parts.
For the remaining integral interchange the $y,t$ integrals,
apply Plancherel in $X\beta$ and then in $\log y$.
The compact $y$ support bounds all Jacobians. If
$X|\beta|>L^B$, terms $|t|\le L^{B/2}$ can be omitted from (5)
at an additional cost $O_A(X^{1/2}L^{-A})$ for bounded
coefficients. The kernel there is $O_N((X|\beta|)^{-N})$,
whose square can be integrated from $L^B$ to infinity.

Expand the additive phase at $a'/d$ in characters on the units.
Only logarithmically many terms occur for $d\le L^K$. On each
box apply (5) with $T_1=X^{1/3-\eta/2}$. The resulting
Dirichlet polynomial factors. On
$L^{B/2}<|t|\le T_1$ the prime factor on $r\asymp R_0$ satisfies

$$
 \left|\sum_{r\text{ in interval}}\chi(r) r^{it}\right|
 \ll_C R_0 L^{-C}.
$$

Use the [twisted prime sum in Matomäki, Radziwiłł and Tao,
proof of Lemma 2.7](https://www.math.mcgill.ca/radziwill/correlations.pdf#page=19)
(the estimate for $\Lambda$ before their equation (32)),
subtract prime powers and use partial summation.
Here $R_0\gg X^{.2}$, $d\le L^K$, and $B$ can be taken
sufficiently large for the saving required. The same applies
to the prime $f$ in the other product. The remaining polynomial
on the $m$ side has length $\asymp X/R_0\gg X^{.596}$, with
bounded coefficients. Its mean square up to $T_1$ is
$O((X/R_0)^2)$ by the Dirichlet polynomial mean value theorem.
The argument on the other side is identical since $f$ has
exponent at most $.315+o(1)$. Equation (5) and Cauchy–Schwarz
now give arbitrary logarithmic saving outside the centers.

## 4. The intermediate denominators

This step uses a bilinear estimate for each box. The two
factorizations are

$$
 (ab)(\ell s r),\qquad (qj)(pf).
$$

Write the two lengths in either box as $M,N$ with $MN\asymp X$.
Both have exponents between $.4$ and $.6$ up to $O(1/L)$,
since $A+B\in[.404,.406]$ and $Q+J\in[.48,.5]$. All coefficients
are bounded. We use $D_0\le d<2D_0$ with $L^K\le D_0\le P_*$
and truncate the block as necessary. Put
$P'=X^{1/3-\eta/2}$ and $T_1=P'/D_0$, sufficient in (5).

### Character expansion, including common factors

For one product $xy$, $x\asymp M$, $y\asymp N$, put

$$
 g_1=(x,d),\qquad g_2=(y,d/g_1),\qquad g=g_1g_2=(xy,d).
$$

Write $x=g_1 x'$, $y=g_2 y'$.
The rational phase becomes $e(a'x'y'/(d/g))$.
Expand on the units modulo $d/g$. A character induced by a
primitive character $\chi$ of conductor $k$ has coefficient of
absolute value at most $\sqrt k/\varphi(d/g)$, by the induced
Gauss sum formula. Indeed opening the extra coprimality with
$v=d/(gk)$ by Möbius inversion leaves only the divisor $v$
itself, since the other terms sum a nontrivial additive phase
over lifts modulo $k$. The remaining primitive Gauss sum has
absolute value $\sqrt k$ and the coefficient can vanish. Write $d=g k v$. The dependence on $a'$ is
a character lifted to the units modulo $d$. The extra
conditions on $x',y'$ are $(x',g_2v)=(y',v)=1$, since $\chi$
already vanishes off the units modulo $k$. Open these by
Möbius inversion with $u\mid g_2v$ and $w\mid v$. The remaining
two variables have lengths

$$
 M'=M/(g_1 u),\qquad N'=N/(g_2 w).
$$

Both divisors are at most $gv$. This separation is important
when a prime of either product divides the denominator.

For each choice of indices let $B_\chi(\beta)$ be the resulting
sum with the primitive twist, before the Gauss coefficient.
Factors $\chi(u),\chi(w)$ of absolute value at most one can be
kept outside. Define

$$
 U(d)=\sum_{g_1g_2kv=d}\ \sum_{u\mid g_2v,\ w\mid v}
       g\sqrt{k/d}\sum_{\chi\bmod k}^{*}
                  \|B_\chi\|_{L^2(|\beta|\le P_* /(dX))}.
$$

Here the star on characters means primitive. Up to logarithms
the coefficient bound above is $d^{-1/2}g\sqrt{k/d}$.
For two boxes first sum over $a'$ with the shift still present.
The last character sum is bounded by $\sqrt{d(d,h)}\le\sqrt{2d}$.
For example, the squared absolute value of a Gauss sum is
constant on the unit orbit of $h$. Plancherel bounds the sum
of its squares over all frequencies by $d\varphi(d)$, and
the orbit has size $\varphi(d/(d,h))$. This proves the claimed
bound also for imprimitive characters. Integrating in $\beta$
by Cauchy–Schwarz, the whole block therefore costs at most

$$
 L^{O(1)}D_0^{-1/2}
 \left(\sum_{d\sim D_0}U_F(d)^2\right)^{1/2}
 \left(\sum_{d\sim D_0}U_T(d)^2\right)^{1/2}. \tag{6}
$$

### Mean squares of the character coefficients

For either box and any fixed $\xi>0$, we claim

$$
 \sum_{d\sim D_0}U(d)^2
 \ll_\xi L^{O(1)}D_0^\xi X
 \left((1+D_0P'/M)(1+D_0P'/N)\right)^{1/2}. \tag{7}
$$

Here are details of the two uses of the large sieve. For fixed
$g_1,g_2,v,u,w$ let $K_0=D_0/(gv)$ and
$Z_k=\sum_{\chi\bmod k}^*\|B_\chi\|_2$.
In (5) the polynomial is a product $A_\chi(t)C_\chi(t)$
of lengths $M',N'$ times a unit scalar depending on $t$.
For any set of the conductors under consideration, up to a
negligible error,

$$
 \sum_k Z_k \ll X^{-1/2}
 \left(\sum_{k,\chi}^*\sup_{|t|\le T_1}|A_\chi(t)|^2\right)^{1/2}
 \left(\sum_{k,\chi}^*\int_{-T_1}^{T_1}|C_\chi(t)|^2dt\right)^{1/2}.
$$

For a polynomial of length $H$ and bounded coefficients the
integrated mean square is $\ll L^{O(1)}(H+K_0^2 T_1)H$
over $k\sim K_0$, and $\ll L^{O(1)}(H+kT_1)H$ at a single $k$.
The same estimates with an extra logarithmic factor bound the
sum of suprema squared, by the one-dimensional Sobolev inequality
on unit intervals and the integrated bound for the derivative.
Here the integrals can be enlarged to $|t|\le T_1+1$.

For completeness these hybrid bounds follow by averaging a
Dirichlet polynomial over short intervals in $\log n$. Convolve
its discrete measure in $\log n$ with the indicator of an
interval of length $1/(2T_1)$. The transform of the indicator
has magnitude $\gg1/T_1$ on $[-T_1,T_1]$. Plancherel bounds the
mean square by $O(T_1^2)$ times the integrated squares of the
short sums. Each short sum is on an interval of length
$O(1+H/T_1)$. The multiplicative large sieve costs
$O(K_0^2+H/T_1)$ times the squared coefficient norm on that
interval. For one modulus use character orthogonality instead,
at cost $O(k+H/T_1)$. Each coefficient belongs to intervals
of total integration length $1/(2T_1)$. This proves both
bounds. The averaged inequality is the usual
[hybrid large sieve used by Bui and Heath-Brown, Section 3.3](https://arxiv.org/pdf/1302.5018#page=8).

As $kT_1\ll P'/(gv)$ and $M',N'\gg X^{.4}/(gv)$, the
single-modulus estimate gives $Z_k\ll L^{O(1)}M'N'/\sqrt X$.
The average gives

$$
 \sum_{k\sim K_0} Z_k\ll L^{O(1)}
 \frac{M'N'}{\sqrt X}
 \left((1+D_0P'/M)(1+D_0P'/N)\right)^{1/2},
$$

since $K_0^2T_1/M'\ll D_0P'/M$, and likewise for $N'$.
The reduced coefficients are independent of $k$ after the
coprimality expansion. Combining the maximum and sum bounds
controls $\sum_k Z_k^2$.

At each $d$ the number of divisor choices outside $Z_k$ is
$O_\xi(D_0^\xi)$. Apply Cauchy–Schwarz to these choices.
The squared weight $g^2 k/d$ equals $g/v$, and
$M'N'\ll X/(g u w)$. The remaining sum of weights is bounded
by a constant times

$$
 \sum_{g_1g_2 v\le 2D_0}\frac1{g_1g_2v}
       \sum_{u,w\ge1}\frac1{u^2w^2}\ll L^3 .
$$

This proves (7). The estimates use the conductor and the
denominator separately. Counting all induced characters as
primitive at the full denominator would be invalid.

### The exponent calculation

Put $u_0=\log_X D_0$, $v_0=\log_X P'$ and $m_0=\log_X M$.
Then $0\le u_0\le v_0$ and $3v_0+\eta\le1$.
For each box the two losses in (7) have exponent sum bounded by

$$
 (u_0+v_0-m_0)^++(u_0+v_0-1+m_0)^+
     \le (u_0-\eta)^+ .
$$

Indeed if just one is positive use $v_0+\eta\le.4$ and
$.4\le m_0\le.6$. If both are positive use
$u_0+2v_0+\eta\le1$. Bounded multiplicative constants in the
lengths are harmless. Thus the product in (6) costs at most

$$
 O_\xi\left(X L^{O(1)}D_0^\xi X^{-\min(u_0,\eta)/2}\right).
$$

Take $\xi$ sufficiently small relative to $\eta$ and then $K$
large enough for the desired logarithmic saving. The number of
boxes and blocks costs only powers of $L$. This proves (4)
by Section 3. In particular the contribution of the intermediate
denominators to the **signed** integral is negligible at the
actual shift two.

## 5. What can be proved on the complement?

Every $\alpha\in\mathfrak m$ has a reduced approximant $a'/d$
with $P_*<d\le \lceil X/P_*\rceil$ and
$|\alpha-a'/d|\le 1/d^2$, by Dirichlet approximation at
$\lceil X/P_*\rceil$. For the same bilinear boxes,
Cauchy–Schwarz in the first factor and a geometric sum give

$$
 \left|\sum_{x\asymp M,y\asymp N}a_x b_y e(xy\alpha)\right|^2
 \ll M\left(MN+N\sum_{1\le k\ll N}
                 \min(M,\|k\alpha\|^{-1})\right)
 \ll X^2 L(1/M+1/N+1/d+d/X).
$$

Here $\|\cdot\|$ denotes distance to the nearest integer. In
blocks of length $\lfloor d/2\rfloor$ the points $k\alpha$
are separated by at least $1/(2d)$ modulo one, so each block
costs $O(M+d\log d)$. Consequently
$\sup_{\mathfrak m}|F|\ll X L^{O(1)}/\sqrt{P_*}$.

Let $E_h$ be the normalized complementary integral in (4) with
$h$ in place of 2. Bessel and $\int |T|^2=|\mathcal T|\ll X/L$
give the unconditional bound

$$
 \sum_{h\in\mathbb Z}|E_h|^2
 \le\lambda^2\sup_{\mathfrak m}|F|^2\int |T|^2
 \ll X^{2/3+\eta} L^{O(1)}. \tag{8}
$$

For example take any fixed $2/3<\sigma<1$, choose
$\eta<\min(1/30,\sigma-2/3)$ and let $h=2p'$ for primes
$p'\in[X^\sigma,2X^\sigma]$. These shifts obey the requirements
of Section 2. Thus for every fixed $\delta>0$,

$$
 |H_{2p'}-M_H|\le\delta
$$

for all but $O_{\eta,\delta}(X^{2/3+\eta} L^{O(1)})$ of
these primes, a vanishing fraction. This compares the exact
shifted count to the **same** $M_H$ as at shift two. It requires
no distribution statement about a moving sieve weight.

### Remaining pointwise problem

The requested estimate is now equivalent to

$$
 \limsup_{X\to\infty}
 \lambda\,\operatorname{Re}\!\int_{\mathfrak m}
 F(\alpha)\overline{T(\alpha)}e(2\alpha)\,d\alpha\le .094 .
$$

The set is symmetric so the integral is real. A single exceptional
coefficient of constant size is consistent with (8). Also the
absolute-value estimate from (6) and (7) loses its power saving
when both the denominator and the arc parameter reach $X^{1/3}$.
For larger denominators one needs further cancellation, for
example in the two primitive character sums paired by the last
Gauss sum. The signed term there still contains the original
primes and the phase of the shift. The full inequality, and hence
the full $4.76$ consequence, have not been established here.

## 6. Verification

[ForcedPrime.lean](BitstringSieve/ForcedPrime.lean) contains
17 finite proofs. They cover the forced size and uniqueness,
the two-factor exponent calculation, the conductor weight,
the character expansion and its triangle inequality given the
kernel bound, a finite orthogonality transfer, the exceptional
count inequality and the numerical implications. The analytic
estimates and limiting arguments in this note are paper proofs.

[The independent checks](checks/test_forced_prime.py) certify
the logarithm and rational bounds, check common divisors on
products and verify three exact examples from the mesh. A
separate set of floating-point tests checks the character bounds
through denominator 60, the shift sign and the Parseval identity
on a finite grid. Run `lake build` and
`python3 -B checks/test_forced_prime.py` here.
