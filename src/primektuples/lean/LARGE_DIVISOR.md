# A weighted semiprime test for the larger divisors

The lower bound for $D_0$ needed to prove $\liminf V\le1.2862$
is open. The new result is a one-sided estimate with a **signed
remainder over divisors above the square root**. It uses no
assumption on factor parity.

Write $L=\log X$, $Z=X^{1/5}$, $\beta=1000/3501$,
$y=\lfloor X^\beta\rfloor$ and $T_X=2C_2X/L^2$, with $C_2$ the
twin-prime constant. Use the [previous definitions](PRIME_TRIPLE.md#1-exchange-the-prime-and-triple-roles)
of $P,A,U,T,Q$, the score $V$ and the counts in
[the larger-divisor test](PRIME_TRIPLE.md#exact-signed-test-on-the-semiprime-row).
In particular $A$ consists of **exactly** two prime factors with
the smaller in $(Z,X^{99/200}]$.

The following estimates are in the oriented normalization $2T_X$.
The quantities $H_0,K,S$ are nonnegative. The signed sum $R$
is defined in (5), with further cancellation proved in Section 4.

$$
\boxed{D_0\ge 0.074938 + 8 R + 16K + S + 3H_0 - o(1).}           \tag{1}
$$

In fact (1) is an asymptotic equality if $0.074938$ is replaced
by $8(0.295-\beta)$. If $D_0=o(1)$ along some sequence then
$R\le -0.0093673-2K+o(1)$ there. Thus ruling out this much
negative correlation would force larger divisors. Positivity
by itself would still leave the target for $V$ open.

Two other results help interpret this bound.

* A direct comparison forces at least $2.05618-o(1)$ units
  from $D_0-3H_0$ and odd-length neighbors of a smaller
  semiprime population together.
* With explicit sign errors there is a lower bound of
  $0.67356+3H_0$ minus those errors and $o(1)$. The sign errors
  vanish along certain exceptional-zero scales, conditionally.
  No such hypothesis is used in (1).

## 1. Why the two semiprime ranges matter

Take both orientations $(m,n)$ with $n=m\pm2$, both odd and
in $(\max(\sqrt X,y^3),X]$. All omissions at these endpoints
are negligible. **Do not impose fifth-root roughness on the
auxiliary sums** unless specified. Let $\mathcal E$ be all odd
semiprimes in range, including squares, and put
$$
 B=\{n\in\mathcal E:P^-(n)>y\},\qquad F=A\cap B,\qquad
 C=B\cup T_0 ,
$$
where $T_0$ consists of triples with every prime above $y$.
$B$ here is a population, distinct from the earlier counts $B_i$.
Superscript $c$ on a subset of $\mathcal E$ means complement
**in $\mathcal E$**. With $H_0=N_{A,T_0}$ one has
$$
                  D_0=N_{A,B}+3H_0.                            \tag{2}
$$
Indeed, a $y$-rough composite is either a semiprime or a triple.
In a triple all three factors are below its square root, since
the product of any two exceeds $\sqrt X$. This uses the
multiplicity convention of the preceding note.

For a first bound observe $B=F\cup U$. Expand the $F$ row
restricted to fifth-root rough neighbors and use symmetry.
The terms $N_{F,U}$ and $N_{U,F}$ cancel, giving
$$
 D_0-3H_0+N_{F,P}+N_{F,T}
     =N_F-N_{F,Q}+N_{U,A\setminus F}.
$$
The [fifth-root estimates](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root)
with $l=2.34734$, $H=3.26721$ imply
$$
 D_0-3H_0+N_{F,P}+N_{F,T}
 \ \ge\ l\log(2.501\cdot99/101)-H(0.014892)-o(1)
 \ \ge\ 2.05618-o(1).
$$
Even after bounding $N_{F,T}$ by the whole $T$ row,
$D_0-3H_0+N_{F,P}\ge0.72936-o(1)$. This alternative allows
most of the contribution to come from prime neighbors.

### A different weight and the opposite corner

For $m=pq\in\mathcal E$ with $p\le q$ use
$w(m)=(\log p)(\log q)/L^2$, and put $w=0$ elsewhere.
Let $W_{I,J}$ be the oriented count with weight $w(m)w(n)$.
On $\mathcal E$, $0\le w\le1/4$. Set
$$
 K=W_{A^c,B^c},\qquad S=N_{A,B}-16 W_{A,B}.
$$
This $S$ denotes the excess in this note only. Define
$$
 u(m)=w(m)(\mathbf1_A(m)-\mathbf1_{B^c}(m)).
$$
The positive part is on $F$, the negative part on semiprimes
whose least prime is at most $Z$. In particular the entire
interval $(Z,y]$ cancels. By expanding the two rows,
$$
 W_{A,B}=W_{A,\mathcal E}-W_{B^c,\mathcal E}+K
       =\langle u(m)w(n)\rangle+K ,                            \tag{3}
$$
where brackets mean the normalized sum over the pairs above.
The equality uses the symmetry of the actual gap. It would
fail if the two rows used different end intervals.

The mass of $u$ in units $X/L$ tends to
$$
 M=\int_{1/5}^{99/200}dt-\int_0^\beta dt
   =0.295-\beta=0.0093673236\ldots>0.                           \tag{4}
$$
In the semiprime density $dt/(t(1-t))$ the weight cancels the
denominator. More explicitly, on the main range the sum of
$\log q$ for $p\le q\le X/p$ is $X/p$ to leading order
after summing against $\log p/L^2$. The lower cut $q\ge p$
costs $O(X/L^2)$ by the prime number theorem. The same
calculation works down to $p=3$ since $X/p\ge\sqrt X$.
This is the source of the positive constant. Without the
weight, the mass of semiprimes with one arbitrarily small
factor is unbounded on this scale.

## 2. Separate the divisor ranges

Write $c_n=(\log n)/(2L)$ and define
$$
 \begin{aligned}
 H_-(n)&=\sum_{\substack{d\mid n\\d\le\sqrt n}}\mu(d)
                 (c_n-\log d/L)^2,\\
 H_+(n)&=\sum_{\substack{d\mid n\\d>\sqrt n}}\mu(d)
                 (c_n-\log d/L)^2,\\
 R&=\langle u(m)H_+(n)\rangle .
 \end{aligned}                                                 \tag{5}
$$
Here $H_+$ and $H_-$ denote ranges, not positive and negative
parts. The cut is at the zero of the weight.

The full sum equals $(\Lambda*\Lambda)(n)/L^2$, with Dirichlet
convolution. To check this directly, take one difference in
the quadratic for each **distinct** prime factor of $n$, at
step size $\log p/L$. Three differences annihilate it. Two
give $2\log p\log q/L^2$ even for $n=p^i q^j$. On $n=p^i$
the result is $(i-1)(\log p/L)^2$. Thus
$$
       H_-+H_+=2w+\rho,\qquad
       \langle |u(m)\rho(n)|\rangle=o(1).
$$
The last assertion needs some care because a square factor
can be small. For a single prime power the count is
$O(\sqrt X L)$. For two distinct primes with both exponents
at least two the count is $O(\sqrt X L^3)$. For $n=p^i q$,
$i\ge2$, first take $p^i\le\sqrt X$. For fixed odd $p^i$,
the number of prime $q$ with $p^i q\mp2$ semiprime is
$O((X/p^i)(1+\log L)/L^2)$ uniformly, as shown below.
The weight is $O(\log p/L)$, and
$\sum_p\sum_{i\ge2}\log p/p^i<\infty$. For $p^i>\sqrt X$ the
trivial count is $O(X^{3/4}L)$ by summing $X/p^i$.
The repeated-prime error therefore vanishes in our units.

For the uniform count put $h=p^i$, $Y=X/h\ge\sqrt X$.
If both semiprime factors exceed $Y^{1/10}$, upper-sieve the
two forms $q,hq\mp2$ through $Y^{1/10}$, at cost
$O(Y/\log^2 Y)$. There is just one possible exceptional odd
prime dividing $h$. Otherwise specify the smaller factor
$r\le Y^{1/10}$, necessarily coprime to $2h$, and put $q$
in the resulting class modulo $r$. Upper-sieve $q$ and
$(hq\mp2)/r$ on this progression. Outside $2pr$ there are
two forbidden classes at each prime, with at most a bounded
loss from the three omitted primes. The ordinary two-dimensional
upper sieve gives $O(Y/(r\log^2 Y))$, also allowing $q$ or the
other prime to be below the sieve cutoff by counting those
initial values separately. Sum $1/r$ over primes.

Combining (2) and (3) now gives the exact finite relation
$$
 D_0=8\langle uH_-\rangle+8R+16K+S+3H_0-8\langle u\rho\rangle .
                                                                    \tag{6}
$$

## 3. Evaluation through the square root

I obtain unconditionally
$$
                     \langle uH_-\rangle=M+o(1).               \tag{7}
$$
This uses distribution of the **semiprime anchors**. There is
no hypothesis about parity on the neighbor.

Discard $m<X/L^{20}$ at cost $o(1)$ by the divisor sum
bound $\sum_{n\le x}\tau(n)=O(x\log x)$. Put
$D=\sqrt X/L^J$ with $J>12$ sufficiently large. On
$D<d\le\sqrt n$ the weight is $O_J((\log L/L)^2)$.
For each odd $d$ the count of eligible anchors in the
specified class is
$$
       \ll \frac{X(1+\log L)}{L\varphi(d)}.
$$
Indeed, for smaller prime $p\le X^{1/10}$ use Brun–Titchmarsh
on the other prime modulo $d$ and sum $1/p$. Otherwise
upper-sieve the class through $X^{1/10}$, omitting primes of
$d$. Since $\sum_{D<d\le\sqrt X}1/\varphi(d)\ll_J \log L$,
the normalized error is $O_J((1+\log L)^4/L)$. This is where
the quadratic zero is useful.

For $d\le D$ use
$$
 \sum_{d\le D,\ d\ {\rm odd}}
 \left|\sum_m b_m\left(\mathbf1_{m\equiv\pm2\bmod d}
      -\frac{\mathbf1_{(m,d)=1}}{\varphi(d)}\right)\right|
 \ll X/L^5                                                     \tag{8}
$$
for $b_m=u(m)c_{m\mp2}^j$, $j=0,1,2$, on the surviving
interval. Here are details for the endpoint of the negative
part of $u$.

* On boxes where both primes exceed $L^B$ use the
  [two-factor version of the product estimate](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior).
  The large-sieve calculation for lengths $P,Q$ and primitive
  conductor $r\asymp V$, $d=rk$, costs up to logarithmic factors
  $$(X/V+X/\sqrt{\min(P,Q)}+V\sqrt X)/\varphi(k).$$
  Take $V>L^b$ here, first $b$ large, then $B$ and $J$ large.
  For smaller conductors use Siegel–Walfisz on the larger
  prime, whose size exceeds $\sqrt X/L^{10}$ up to constants.
  Removing the primes dividing $k$ costs $O(L)$ in that
  variable. Split the least-prime ranges at the fixed cuts,
  separate $p\le q$ and the product interval by Perron
  summation, and use partial summation for the bounded log
  weights. These operations cost only fixed log powers.
  The principal character is retained exactly in (8).
* For $p\le L^B$ apply ordinary Bombieri–Vinogradov on the
  other prime, in the unit class $\pm2/p\bmod d$.
  If $p\mid d$ both terms vanish. Otherwise the available
  length is $X/p$ and $J$ can be increased after fixing $B$.
  Sum the errors over $p\le L^B$ with increased logarithmic
  saving. The principal restriction on the larger prime is
  automatic on this range for $J$ large enough.

For the resulting principal sum write $\mathfrak S=2C_2$.
The odd-modulus generating function is
$$
 \sum_{d\ {\rm odd}}\frac{\mu(d)}{\varphi(d)d^s}
  =\frac{G(s)}{\zeta(1+s)},\qquad
 G(s)=\frac{1}{1-2^{-1-s}}
 \prod_{p>2}\frac{1-p^{-s}/(p-1)}{1-p^{-1-s}}.
$$
$G$ has absolutely summable coefficients even at $s=-1/4$
and $G(0)=\mathfrak S$. Consequently the sums through $D$
with log powers $0,1,2$ have values
$O_A(L^{-A}),-\mathfrak S+O_A(L^{-A}),O(1)$ respectively.
For instance convolve with $\mu(k)/k$, split the absolutely
convergent factor at $\sqrt D$ and use the classical
prime-number-theorem remainder for the Möbius sums with
logarithmic weights. Excluding the odd primes of $m$ multiplies
$G$ by at most two inverse local factors
$(1-p^{-s}/(p-1))^{-1}$. These have uniformly bounded absolute
norm at $-1/4$ for $p\ge3$. At zero the resulting multiplier
is $1+O(1/P^-(m))$. Its change contributes $o(1)$ by (4)
after separating $P^-(m)\le L^2$, which has vanishing weighted
mass.

Expanding the square therefore gives the per-anchor principal
term $\mathfrak S\log n/L^2$ up to the stated errors.
On the retained range $\log n/L=1+o(1)$. The two orientations,
(4) and division by $2T_X$ give (7), proving (1).

## 4. Cancellation beyond the square root

One can remove an additional family from $R$ **after centering**.
For odd $d$ write
$$
 \Delta_d(m,n)=\mathbf1_{d\mid n}
              -\mathbf1_{(m,d)=1}/\varphi(d).
$$
Replace $H_+(n)$ in (5) by
$$
 \sum_{\sqrt n<d\le X,\ d\ {\rm odd}}
       \mu(d)(c_n-\log d/L)^2\Delta_d(m,n).
$$
The change is $o(1)$ in $R$ by the three Möbius estimates of
Section 3 applied at both endpoints. Centering is important
because the principal sum on an individual factorization
range need not be negligible.

Fix a small $\epsilon>0$. On anchors with
$P^-(m)>X^\epsilon$ remove from this centered expression the
following union of squarefree $d$. For its primes
$r_1>\cdots>r_k$ put $t_i=\log r_i/L$,
$\theta(t)=\min((1+t)/2,1-3t/2)$ and $d_{j-1}=\prod_{i<j}r_i$.

* $d\le X^{3/5-\epsilon}$ and
  $d_{j-1}r_j^3\le X^{3/5-\epsilon}$ at each odd $j$.
* $d\le X^{\theta(t_1)-\epsilon}$ and
  $d_{j-1}r_j^2\le X^{\theta(t_1)-\epsilon}$ at every $j$.
* A further range uses the **actual least factor of the
  anchor**. Write $v=\log P^-(m)/L$, $t=t_1$,
  $z=\log(d/r_1)/L$. Remove the terms satisfying
  $$
    t\le v-\epsilon,\qquad
    2v+z\le1-\epsilon,\qquad 2v+5z\le2-\epsilon .
  $$

Call the sum left over $R_{\rm rem}$. Then
$$
                         R=R_{\rm rem}+o(1).                    \tag{9}
$$

For the first two ranges use the
[modulus grouping proof](LARGEST_PRIME.md#proof-of-the-distribution-claim)
and [Pascadi, Propositions 5.2 and 5.5](https://arxiv.org/pdf/2505.00653#page=24).
Here $\mu(d)$ simply factors across the squarefree groups.
The lower bound $X^\epsilon$ on the prime slot permits the
intermediate sequence argument with a sufficiently smaller
power margin. For $v>1/3$ use the
[two-slot decomposition](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors)
with the extension to $5/8$ in the grouping proof. No part of
(9) requires the distribution theorem at a prime slot of
subpower size.

For the third range use the smaller anchor prime directly as
the Siegel–Walfisz sequence of length $N=X^{v+o(1)}$, even if
$v>1/3$. In [Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20)
put the largest modulus prime alone in group 1 and the rest
in group 2, with group 3 equal to one. The three inequalities
are precisely power margins in $Q_1\le N$,
$N^2 Q_2 Q_3^2\le X$ and $N^2 Q_2^5 Q_3^2\le X^2$.
In this direct placement the restriction $N\le X^{1/3+o(1)}$
from the **factorization** propositions is unnecessary.
For example $v=0.36$, $t=0.35$, $z=0.25$ gives a modulus of
exponent $0.60$ whose first square test fails at every level
up to $5/8$. The direct inequalities have left sides
$0.35,0.97,1.97$ in exponent notation.

To justify the restrictions in these applications, put the
anchor factors, large prime slots and small-factor product into
dyadic boxes as in the
[separation of unbounded lists](LARGEST_PRIME.md#keeping-an-unbounded-number-of-factors).
Within each box the extra tests are comparisons of products
after clearing fixed integer powers. This includes $r_1$
being larger than the largest prime of $d/r_1$, $d^2>n$,
and comparisons involving the smaller anchor prime. For
$d^2>m\pm2$ compare $d^2\mp2$ with $m$ by partial summation
or separate the cutoff in the **anchor product** first. More
explicitly, use $d^2>m$ instead, at the cost of at most
$O(\sqrt X)$ actual boundary pairs and $O(\sqrt X)$ principal
terms before normalization, since $|d^2-m|\le2$ there.
The weight is a quadratic in $\log d$ and $\log(m\pm2)$.
Partial summation handles the latter, or one may replace it
by $\log m$ with negligible error. Fourier separation of each
product comparison costs a fixed log power. Keep the tests
for earlier ranges when taking set differences, so the union
is counted once. This proves (9). The statement leaves the
remaining signed sum unevaluated.

## 5. Two other lower bounds on the same population

### Actual factor parity

Restrict both members to fifth-root rough integers again, and let
$\mathcal L_C=\langle\mathbf1_C(m)(-1)^{\Omega(n)}\rangle$
on that sample. The even neighbors of $C$ are exactly $A,U,Q$.
Using (2) and reversing gives
$$
 \begin{aligned}
 D_0&=(N_C+\mathcal L_C)/2-N_{C,U\cup Q}+2H_0\\
    &\ge 1.01675+\mathcal L_C/2+2H_0-o(1).
 \end{aligned}                                                  \tag{10}
$$
Indeed $M_C=\log(2.501)+M_{T_0}>0.91669+0.04677$, and the
reverse upper charge is at most $H(0.02001+0.014892)+o(1)$.
A complete absence of larger divisors would therefore force
$\mathcal L_C\le-2.0335+o(1)$, a large excess of odd neighbors.
This identity does not assert cancellation in $\mathcal L_C$.

### A character comparison

Take any family of primitive quadratic characters $\chi$ with
conductor $q\to\infty$ and $q=X^{o(1)}$. Define the following
error on oriented pairs anchored in $B$ with fifth-root rough
neighbors. Count one for each of the disjoint events

* $n\in P\cup T$ and $\chi(n)=1$,
* $n\in U\cup Q$, $\chi(n)=1$ and $\chi(m)=-1$.

Write $E_\chi$ for their normalized sum. Then
$$
             D_0\ge 0.67356+3H_0-E_\chi-o(1).                  \tag{11}
$$
To prove it, count the $B$ row with positive-sign neighbors
free through $Z$. Use the [shifted character estimate](SAME_PARITY.md#3-a-shifted-character-estimate)
at level tending to $1/2$. All anchors have a prime slot and
a complementary slot above $X^{1/6}$, both here and in the
reverse count below. For four factors one slot is the least
prime and the other is the product of the remaining three.
The sign restriction gives half the linear lower bound at
parameter $5/2$. Thus the count is at least
$$
 M_B(5/2)e^{-\gamma}f(5/2)-o(1)
      =M_B\,2\log(3/2)-o(1)>0.91669\cdot0.81093-o(1).
$$
Reverse the $U,Q$ exceptions, counting all their positive-sign
neighbors free through $y$. This time use the upper bound at
parameter $1/(2\beta)$, giving multiplier
$e^{-\gamma}F(1/(2\beta))/(2\beta)=2$.
The anchor may share a factor with a sieve divisor here. The
[unit correction](SEMIPRIME_PAIRING.md#2-lower-bound-on-the-deleted-block-with-explicit-sign-errors)
costs $o(1)$ because its prime factors exceed $Z$. Thus the
reversed count is at most $2(0.02001+0.014892)+o(1)$.
Since $q<Z$ eventually, signs are never zero on these pairs.
The forward count is bounded by the reversed count plus
$N_{B,A}+E_\chi$. Subtract and use (2).

**Conditional consequence.** Suppose real primitive characters
have zeros $1-1/(\eta\log q)$ with $\eta\to\infty$, and use
$X=q^{\sqrt\eta}$. On these scales $E_\chi=o(1)$.
For a composite with the wrong sign, one of its prime factors
$p$ has $\chi(p)=1$ in $(Z,X/Z]$. The reciprocal sum of
these primes is $o(1)$ by
[Tao and Teräväinen, Proposition 3.5](https://arxiv.org/pdf/2109.06291#page=17).
The [split-prime count](SAME_PARITY.md#4-paying-for-primes-with-the-wrong-sign)
applies to the two possible lengths, two on $B$ and three on
$T$. Keep the restriction on the marked prime, separate an
unrestricted prime in a different slot for Siegel–Walfisz,
and upper-sieve the other member through $Z$. The cofactor
mass is $O(X/(pL))$ by roughness, so the normalized cost is
bounded by a constant times that reciprocal sum plus $o(1)$.
The prime exception has cost $o(1)$ by the
[separate endpoint argument](SAME_PARITY.md#5-the-prime-endpoint).
This gives a positive lower bound along the hypothetical
scales only. Even in this case (11) by itself does not prove
the requested bound on $V$.

## 6. The signed target and verification

Write $J=B_0-B_2-D_1+D_2-G_2+C_T$ in the notation of
[the preceding identity (8)](PRIME_TRIPLE.md#exact-signed-test-on-the-semiprime-row).
Thus $V=J+H_0-D_0$. From (6), (7) and (9) we get
$$
 V=J-2H_0-16K-S-8R_{\rm rem}-8(0.295-\beta)+o(1).
$$
In particular the following **joint** estimate would suffice
along an unbounded sequence of cutoffs
$$
        J-2H_0-16K-S-8R_{\rm rem}\le1.361138+o(1).              \tag{12}
$$
One cannot simply discard $R_{\rm rem}$. Its sign matters,
and the other terms are measured on the very same integers.
The cut $d>\sqrt n$ in this sum has a useful alternative
description. If $n=pr$ with $p>\sqrt n$ prime, every such
divisor has the form $pe$ with $e\mid r$, and conversely.
Therefore
$$
 H_+(pr)=-\sum_{e\mid r}\mu(e)
       \left(\frac{\log(p/r)}{2L}+\frac{\log e}{L}\right)^2 .
$$
This part vanishes whenever $r$ has at least three distinct
prime factors, by the same third-difference calculation.
For squarefree $n$ it is $-(\log n)^2/(4L^2)$ on primes,
$w(n)$ on semiprimes and $-2\log p_1\log p_2/L^2$ on
$r=p_1p_2$. This cancellation is for the original $H_+$,
before centering or deleting ranges. The large prime exceeds
$\sqrt n$, so its entire group fails the support tests in
Section 4 away from the discarded initial interval and for
fixed margins. A remaining problem is to compare this part
with the signed divisor sums on numbers having **no** prime
above their square root, with the signed weight $u(m)$ kept.
I have no proof of (12) or of an unconditional strictly
positive constant lower bound for $D_0$ alone.

The [next calculation](BALANCED_TRANSFER.md) combines the two classes
before taking absolute values. It matches the main terms and gives a
new form of (12) in [Section 7](BALANCED_TRANSFER.md#7-the-estimate-still-needed).

### Checks

[LargeDivisor.lean](BitstringSieve/LargeDivisor.lean) checks
the finite differences on log-factor lists, the two weights,
the opposite-corner identity, the implications for $D_0$ and
$V$, and both sign comparisons. The analytic estimates and the
prime-power error argument are outside Lean.

[The Python check](checks/large_divisor.py) sums over all odd
pairs in the endpoint range of Section 1. It enumerates the
squarefree divisors directly for (5), checks (6) including the
prime-power term, and checks the equality in (10). Small
cases also use independent trial division. The constants use
rational bounds. For $M_{T_0}$ integrate
$\log(u-2)/(u-1)$ from $3$ to $3.501$ by lower rectangles
of width $10^{-6}$ with an inner right sum for the logarithm.
The logarithms of $2.501$ and $3/2$ use positive series.

The table uses the finite singular series as in the previous
experiment. The columns $L_-$ and $R$ are the original two
sums in (5) with the anchor weight included, and
$P_{\rm err}=\langle u\rho\rangle$.

| $X$ | $D_0$ | $L_-$ | $R$ | $P_{\rm err}$ | $16K$ | $S$ | $3H_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^5$ | 0.918648 | 0.044725 | −0.001803 | 0.007344 | 0.275898 | 0.281364 | 0.076763 |
| $10^6$ | 1.040351 | 0.041577 | 0.000468 | 0.006326 | 0.363290 | 0.304589 | 0.086726 |
| $10^7$ | 1.107460 | 0.037918 | 0.000147 | 0.004943 | 0.438600 | 0.310352 | 0.093529 |
| $10^8$ | 1.192423 | 0.039997 | 0.000122 | 0.004312 | 0.476510 | 0.331284 | 0.098170 |

Even $L_-$ is still far from its limiting $0.0093673\ldots$
in these checks. A small observed $R$ gives no asymptotic
sign estimate.

~~~sh
python checks/large_divisor.py 100000 1000000 10000000 100000000
~~~
