# The selected inverse frequencies

In the [last moment calculation](LOCAL_DENSITIES.md#where-the-two-moments-meet)
the argument of the exponential sum was
$$
          z=(mu+h)\bar y \pmod{Mm},\qquad y\sim B .
$$
At the transition $A=K^3$, $B=K^4$, $H=K^8$ there were
$O(K^4)$ such arguments at each $m\sim H$. Completing over
all frequencies charged the rational equalities at the scale
of $K^8$ arguments.

We can instead **hold one $y$ fixed** and average a square over
$m$. After reciprocity the two phases in the square have
denominators $yd$ and $yd'$. They fit into the single modulus
$ydd'$, using $y$ just once. At the transition this gives a
power saving even with a separate absolute value for every
$m,y$.

## 1. Consequences

Use the [original rows, weights and centered tests](SHORT_LINES.md#1-statement),
$M=1080$, $X=P^2$, $h=2$ or $-2$ separately, $m=p\ell$,
$r=ce$, $D=mr$ and $rt-ms=h$. Write $v\sim V$ for
$V<v\le2V$.

**The original sum.** For every fixed $0<\delta<1/11$
there exists $\sigma>0$ such that
$$
             \boxed{\quad
             \sum_p |S_p(D\le X^{1+\delta},g)|
                         \ll X^{1-\sigma} .\quad}              \tag{1}
$$
This extends the [uniform bound with $\delta<1/14$](LOCAL_DENSITIES.md#1-results).
It retains the absolute value in every row and the original
Möbius sum over $c$ inside it.

There is an extra range beyond (1). For fixed $0<\delta<1/10$
and $\eta>0$, the same power saving holds on the union of
the following two regions inside $X<D\le X^{1+\delta}$,
$$
 \boxed{\qquad
     m\ge X^\eta(D/X)^6
       \qquad\text{or}\qquad
     r^4\ge X^\eta m^3(D/X)^6 .
 \qquad}                                                      \tag{2}
$$
One may use either region separately. Section 4 describes the
gap between them.

**Separate errors in the prime count.** Use the exact
[definitions of $N_{m,c},B_{m,c}$ and the interval suprema](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors).
For every $0<\delta<3/47$ there are $\xi,\sigma>0$ such that
$X\ll HR\ll X^{1+\delta}$ and
$\min(H,R)\ge X^{1/2-\xi}$ imply
$$
 \boxed{\quad
 \sum_{m\sim H}\ \sum_{\substack{c\le R^{3/4}\\(c,Mm)=1}}
 \sup_{I,J,u,w}|N_{m,c}(I,J,u,w)-B_{m,c}(I,J,w)|
                          \ll X^{1-\sigma} .\quad}             \tag{3}
$$
Both the prime and the von Mangoldt versions hold. This
improves the earlier uniform $1/18$ with these absolute values.
For comparable sizes, the [existing $\beta<7/13$ result](LOCAL_DENSITIES.md#62-comparable-sizes)
with separate errors is stronger than specializing (3).
The distinction between (1) and (3) concerns the side of a
bilinear sum allowed to carry a phase depending on $m,c$.

## 2. A second moment for a single inverse

Fix $y\sim B$ coprime to $M$, $u\bmod M$, and put $q=Mm$.
Write $e(t)=\exp(2\pi i t)$, $e_v(t)=e(t/v)$, using bars
for inverses in the indicated modulus. Put $R=AB$ up to
constant factors. Let $d\sim A$ and $K\le k\le 2K$.
For any $|a_{y,d,k}|\le1$ independent of $m$, define
$$
 F_{m,y}=\mathbf1_{(y,m)=1}
 \sum_{\substack{d\sim A\\(d,q)=1}}\sum_k a_{y,d,k}
 e_q\big(k(mu+h)\overline{dy}\big)
 e\left(-\frac{hk}{qdy}\right).                               \tag{4}
$$
When $(y,m)>1$ the whole expression is defined as zero.
The second exponential is exactly the real correction from
[Poisson summation in the partner variable](DISTINGUISHED_PRIMES.md#3-completion-in-the-partner-variable).
No smoothness in $k$ is needed here.

**Selected moment.** For $H,A,B,K\ge1$ of polynomial size in
$X$ and any $\epsilon>0$,
$$
 \boxed{
 \frac1{H A^2}\sum_{m\sim H}|F_{m,y}|^2
       \ll_\epsilon X^\epsilon
        \left(\frac K A+\frac{K^3}R+
                         \frac{K^2\sqrt{AR}}H\right).}         \tag{5}
$$
This is uniform in $y,u$ and the coefficient array. It also
holds without the real correction if $K\ll HR$.
For example at the old transition the three terms are
$K^{-2},K^{-4},K^{-1}$ respectively. Thus the normalized
first absolute moment is $O_\epsilon(K^{-1/2+\epsilon})$
when $X=K^{14}$. The denominator in (5) measures the scale
needed after completion, with no division by the number of
numerators.

### 2.1 Reciprocity and the common denominator

For $(q,r)=1$ let $x$ and $v$ be inverses of $r\bmod q$
and $q\bmod r$. If $rx=1+qs$, $qv=1+rt$, then
$$
             rx+qv=1+qr(xv-st).
$$
Consequently with $r=dy$ the two phases in (4) multiply to
$$
          e_M(ku\overline{dy})\,
          e_{dy}(-hk\overline{Mm}).                            \tag{6}
$$
The first factor joins $a_{y,d,k}$. This also explains why
one can use the full phase on the original modulus without
introducing a restriction on $k$.

Expand the square and sum in $m$ first. For two pairs
$(d,k),(d',k')$ put
$$
     L=ydd',\qquad N=kd'-k'd .
$$
The two unit conditions together with $(y,m)=1$ amount to
$(m,L)=1$ after excluding denominators sharing a prime with
$M$. Since $(M,L)=1$, one inverse modulo $L$ reduces to the
needed inverses modulo $yd$ and $yd'$. Apart from the fixed
coefficients the inner sum is exactly
$$
             \sum_{\substack{m\sim H\\(m,L)=1}}
                         e_L(-hN\bar M\bar m).                 \tag{7}
$$
This requires no pairwise coprimality between $y,d,d'$.
Repeated prime factors are included.

If $N=0$ there are $O_\epsilon(X^\epsilon AK)$ pairs of
pairs. Indeed choose $k,d'$ and factor their positive product
as $k'd$. The total diagonal cost is
$O_\epsilon(X^\epsilon HAK)$. Only the exact equalities
$k/d=k'/d'$ enter this term.

### 2.2 Completing in the row modulus

For any integer $n$ and an interval of length at most $H$,
$$
 \left|\sum_{\substack{m\in I\\(m,L)=1}}e_L(n\bar m)\right|
 \ll_\epsilon X^\epsilon
                   \left(\sqrt L+\frac H L(n,L)\right).        \tag{8}
$$
See also [Bettin and Chandee, Appendix A](https://arxiv.org/pdf/1502.00769#page=27).
For completeness, expand the interval in additive characters
modulo $L$, counting all representatives even if it spans
several periods. At zero the Ramanujan sum has magnitude at
most $(n,L)$ and the coefficient is $O((H+1)/L)$.
At $0<|j|\le L/2$ the coefficient is $O(1/|j|)$.
The [Weil bound for Kloosterman sums](https://arxiv.org/pdf/1502.00769#page=1)
bounds the complete sum by
$O_\epsilon(X^\epsilon\sqrt{L(j,n,L)})$.
Use
$$
 \sum_{1\le j\le L/2}\frac{\sqrt{(j,L)}}j
 \le \sum_{b\mid L} b^{-1/2}\sum_{v\le L/(2b)}\frac1v
 \ll_\epsilon X^\epsilon .
$$
In particular the square-root term of (8) costs no power
of $(n,L)$. The case $L=1$ is immediate.

For $N\ne0$, $(hN\bar M,L)\le |hN|\ll AK$.
Apply (8) to (7), with $L\asymp BA^2\asymp AR$.
The total cost, including the diagonal, is at most
$$
     O_\epsilon\left(X^\epsilon
       \left[HAK+(AK)^2\left(\frac{HK}R+\sqrt{AR}\right)\right]\right).
$$
Dividing by $HA^2$ proves (5). To omit the real correction
in (4), the summand in (7) acquires the factor
$e(hN/(MmL))$. Its supremum plus total variation in $m\sim H$
is $O(1+K/(HR))$. Partial summation with (8) suffices.

### 2.3 The outer coefficients

For any $|b_{m,y}|\le1$, Cauchy–Schwarz and (5) give
$$
 \left(\frac1{HR}\sum_{m\sim H}
             \left|\sum_{\substack{y\sim B\\(y,M)=1}} b_{m,y} F_{m,y}\right|\right)^2
 \ll_\epsilon X^\epsilon
       \left(\frac K A+\frac{K^3}R+\frac{K^2\sqrt{AR}}H\right).
                                                                  \tag{9}
$$
Indeed one can put absolute values on $F_{m,y}$ before summing
over $y$. This is an upper bound over the full $m$ interval.
Restrictions such as $m=p\ell$ can be put in $b_{m,y}$ and
cost no reciprocal density when normalized by $HR$.
The formal freedom of the inner coefficient in (4) to depend
on $y$ will only be needed for estimates using (9).

## 3. Combining the estimates

Use base-$X$ logarithms
$$
     \lambda=\log_X H,\qquad \rho=\log_X R,\qquad
     \kappa=\lambda+\rho-1,\qquad a=\log_X A .
$$
Here $h$ is always the signed gap. We check the exponent
inequalities first on the limiting boxes
$$
        \lambda,\rho\ge1/2,\qquad 0\le\kappa<1/10 .              \tag{10}
$$
In particular $\lambda,\rho\le1/2+\kappa<3/5$.
Write $\zeta>0$ for the smoothing parameter, distinct from
the box exponent $\rho$.

### 3.1 The role of the coefficients

Use [the same smoothing, completion and separation](LOCAL_DENSITIES.md#61-completion-and-the-free-variable).
Treat the signs of the Fourier frequency separately.
The zero term supplies the comparison term in (3) and vanishes
on summing against $g_p(\ell s)$ in (1) and (2).
For the latter use $(\ell,M)=1$ on contributing terms and
centering over all classes $s\bmod M$. The endpoint cost
$O_\epsilon(X^\epsilon(X^{1-\zeta}+HR^{3/4}))$ saves a
power because $\lambda+3\rho/4=1+\kappa-\rho/4<1$.
Up to a negligible tail the frequency satisfies
$1\le K\ll X^{2\zeta}HR/X$. In every bound the largest
unsmoothed frequency exponent $\kappa$ is the worst one.

After factoring $ce=dy$, the selected estimate (9) needs
the inner coefficient independent of $m$, apart from the
explicit unit test. For this estimate keep the exact real
correction in (4) and separate only the other smooth factors.
For the earlier fourth moment keep the whole modular phase
and include the real correction in the smooth transform as
in [the earlier proof](LIFT_VARIANCE.md#41-keeping-the-smooth-numerator).
In that case take $a_{y,d,k}=a_d b_k$ with $a_d$ independent
of both $m,y$ and $b_k$ of controlled variation. In the
separation in logarithms $b_k=(k/K)^{i\tau}$ up to a constant
on the chosen interval. The norm is $O(1+|\tau|)$ and the
coefficient of each integral is
$O(X^{6\zeta}/(1+|\tau|^3))$ after extracting the overall
scale $X/(HR)$. Take moment roots before integrating.
In each case the outer coefficient may depend on $m,y$.
The total losses after roots from these steps, separating
cutoffs and bounding divisor functions are
$X^{O(\zeta)+\epsilon}$.

### 3.2 Which factor sizes work

For the selected estimate (9) the exponents in the squared
normalized bound are
$$
       \kappa-a,\qquad 3\kappa-\rho,\qquad
                   2\kappa+(\rho+a)/2-\lambda .                \tag{11}
$$
Thus for $a\ge\rho/5$ it suffices to have
$$
                    a<C,\qquad C=2\lambda-\rho-4\kappa .
$$
Indeed $\rho/5\ge1/10>\kappa$ and $\rho>3\kappa$.

For the centered fourth moment use
[(2) and (16) of the local density study](LOCAL_DENSITIES.md#11-the-general-moment-estimate)
with $Q\asymp H$, $B\asymp R/A$. Suppose $\rho/5\le a\le\rho/2$.
Then $2K<A$ and $B\ll H$ by a power margin in (10).
Multiplying the moment bound by $K^4/B$ gives the exponents
$$
 \begin{aligned}
 &\lambda-\rho+2\kappa-a,\quad 4\kappa-\rho,\quad
                       2\kappa+a-\rho,\\
 &2\kappa+3a-\rho-\lambda,\qquad 4\kappa+2a-\rho-\lambda .
 \end{aligned}                                                 \tag{12}
$$
Here the $1/Q$ term is dominated by the $1/A$ term.
We kept both terms of the bound arising from
$(1/K+1/\sqrt A)^2\ll 1/K^2+1/A$, so $A\ge K^2$ is unnecessary.
All but the first exponent in (12) are strictly negative.
In particular $2\kappa+\rho/2-\lambda\le5\kappa/2-1/4<0$.
Hence it suffices that
$$
                   a>E,\qquad E=\lambda-\rho+2\kappa .
$$
The two ranges overlap precisely when
$$
                        C-E=\lambda-6\kappa>0 .               \tag{13}
$$

For (3) we will also use the
[uncentered fourth moment](DISTINGUISHED_PRIMES.md#4-a-moment-estimate-averaged-over-the-moduli)
which permits both coefficients to depend on $m$. If the
shorter exponent is $a$, its two exponents are
$$
                    E-a,\qquad 4\kappa+a-\rho .               \tag{14}
$$

### 3.3 The cutoff in Vaughan's identity

Take $U=\lfloor X^\nu\rfloor$ with
$\rho/5\le\nu\le\rho/3$. For $c$ up to $X^{\rho-\nu}$
use the [previous convolution split](LOCAL_DENSITIES.md#62-comparable-sizes)
with thresholds $U$ and $X^{\rho-\nu}$.

* If $c\ge U$ use $c,e$ directly.
* For $c<U$ apply Vaughan's identity to $\Lambda(e)$ at
  $U$. The isolated short term is absent since $e>R/c$.
  The last convolution has two factors at least $U$, attaching
  $c$ to the first one.
* In the first two convolutions write $ce=c b_1 b_2 y$ with
  $b_i\le U$, allowing $b_2=1$, and $y$ free or log weighted.
  If $c b_1 b_2<U$, leave $y$ free. Otherwise take
  $c b_1 b_2,y$ up to the upper threshold. Above it use
  $c b_1,b_2 y$, since then
  $X^{\rho-2\nu}<c b_1\le X^{2\nu}$ and $3\nu\le\rho$.

Thus in bilinear pieces both factors have exponents between
$\nu$ and $\rho-\nu$ up to $o(1)$. For the free terms use
[the averaged gcd estimate (18)](LOCAL_DENSITIES.md#61-completion-and-the-free-variable)
on the interval of scale $Y\gg X^{\rho-\nu}$. Its exponents are
$$
                 2\kappa-\lambda,\qquad
                   \kappa+\lambda/2-(\rho-\nu) .                \tag{15}
$$
Keep the interval on the free factor directly for this estimate.

## 4. Original row weights

On (10) the cutoff $Y_p\le X^{0.285}$ is smaller than
$X^{2\rho/3}$ by a power margin. Thus we always have
$c\le X^{\rho-\nu}$ and the split in Section 3.3 suffices.
We may take the shorter side as the independent one.
Here are the details that allow this choice.

The row prime $p>X^{0.43}$ is determined by $m=p\ell$
on these boxes, since $m<X^{0.61}$ for large $X$ including
small losses. The arbitrary phase for the row absolute value,
the coefficient on $\ell$, the value of the residue test in
a fixed class of $s$ and the window in $x$ depend only on $m$.
Open $c_{Y_p}(r)$ as the sum of
$\mu(c)\mathbf1_{c\le Y_p}\Lambda(e)$ over $ce=r$.
The comparison with $Y_p$ separates in $m,c$.
Separate the other cutoffs before grouping, as in
[the earlier row argument](LIFT_VARIANCE.md#52-the-original-unequal-step-range).
In particular the tests in (2) are the monomial inequalities
$m^5 r^6\le X^{6-\eta}$ and $m^9 r^2\le X^{6-\eta}$.
Use inclusion and exclusion for the union. The
[integer product cutoff construction](SHORT_LINES.md#31-separation-of-the-cutoffs)
applies to each inequality, using a half-integer threshold
and sufficiently fine rounded logarithms. It does not require
a weight on $k$. After splitting the fixed residue classes,
both grouped factor coefficients may be taken independent
of $m$. Partial summation handles the two logarithms of
$x,x+h$ on the retained window.

There are now two sufficient conditions on a box.

1. If $\lambda>6\kappa$, take $\nu=\rho/5$. The second
   exponent in (15) is bounded by
   $3\kappa/2-3/20<0$. For every
   $\rho/5\le a\le\rho/2$ use (11) or (12) by (13).
2. If $3\lambda+6\kappa<4\rho$, take $\nu=\rho/3$.
   This inequality is both $\kappa+\lambda/2<2\rho/3$
   and $E<\rho/3$. Thus (15) and (12) suffice.

These are precisely the two strict inequalities in (2) in
logarithmic coordinates before reserving the margin $\eta$.
If both fail, substitution of $\rho=1+\kappa-\lambda$
gives
$$
             \boxed{\quad (4-2\kappa)/7\le\lambda\le6\kappa .\quad}
                                                                  \tag{16}
$$
This interval is empty for $\kappa<1/11$. At equality it
consists of $\lambda=\rho=6/11$. For any fixed
$\delta<1/11$ the larger of the two margins has a positive
minimum on (10) with $\kappa\le\delta$, by compactness.
Thus we can choose the case with a fixed margin. For (2)
we already have the prescribed margin up to $o(1)$ from
the dyadic boxes. The boundaries of the actual regions
are always imposed by the cutoff separations.

### 4.1 Completing the step range

For (1), $D\le X$ was already proved in the
[short-line theorem](SHORT_LINES.md#1-statement). On
$X<D\le X^{1+\delta}$ with $\delta<1/10$ the original
weights imply $m\gg X^{1/2}/(\log X)^{O(1)}$ and
$r\gg X^{0.24}$. Hence $m\ll X^{0.86}$ and
$r\ll X^{0.60}(\log X)^{O(1)}$. Both divisors are proper
by a power margin, so the full-divisor subtractions vanish.
Keep the original edge coefficient at $\ell=1$.
For $R<X^{1/2-\xi}$ use [the earlier collision estimate (15)](SHORT_LINES.md#42-smaller-partner-moduli),
which saves since $2\delta<0.24$. The extra monomial
conditions in (2) separate there as well, writing $m=p\ell$.

Otherwise the exponents differ from the limiting restrictions
(10) by at most $\xi+o(1)$. Choose $\xi>0$ sufficiently small
relative to the fixed margins in the cases above, then
$\zeta>0$ and finally $\epsilon>0$. This absorbs all losses
in the normalized estimates and proves (1) and (2). The
[transfer with the edge included](SHORT_LINES.md#21-transfer-including-the-edge)
still costs $O_J(X(\log X)^{-J})$ for each fixed $J$ with
the corresponding logarithmic cutoff. Beyond (1) the remaining
steps satisfy $st=x(x+h)/D<X^{1-\delta}$. This leaves a
signed correlation to estimate.

## 5. Separate absolute errors

For (3) the phase realizing the absolute error can depend
jointly on $m,c$. So can the endpoints of $I,J$.
Use [separation by integer comparisons](LIFT_VARIANCE.md#42-choosing-a-factor-independent-of-the-modulus)
in the bilinear pieces of Section 3.3. In a grouping
$cz,d$ with $e=zd$, the restriction $e\in J_{m,c}$ is a
pair of comparisons on $d$ with endpoints depending on
$m,c,z$. In the regrouped case the comparison on $c b_1 b_2$
separates in $c b_1,b_2$ before forming $b_2 y$.
The arbitrary phase, the endpoint coefficients and the
window transform can all stay with $m$ and the factor
carrying $c$. The factor free of $c$ is independent of
$m$. Split the classes of $s,e$ first, at a constant cost.
When $c>X^{\rho-\nu}$ simply use $c,e$ directly with $e$
independent, now with exponent between $\rho/4$ and $\nu$.

Work first under (10) with $\kappa\le\delta<3/47$.
In particular $\lambda>6\kappa$.

**Case $\lambda-\rho\le 2\kappa/3$.** Here
$2\rho\ge1+\kappa/3>16\kappa$, so
$$
          4\kappa<\rho/2,\qquad
          E\le 8\kappa/3<\rho/3 .
$$
Choose $\nu=\rho/3$. This saves in (15) since
$3\lambda+6\kappa<4\rho$. In the middle range
both factors have exponent at least $\rho/3$. Use the
older fourth moment (14) on the shorter one, regardless
of which side carries $c$. Its exponents are strictly
negative. For $c>X^{2\rho/3}$ the shorter side is $e$ and
is independent. If its exponent $a\in[\rho/4,\rho/3]$
is above $E$ use (14). Otherwise $a<C$ by (13) and (11)
suffices. One can choose the larger margin in the overlap.

**Case $\lambda-\rho\ge 2\kappa/3$.** In this case
$$
 \max(2\rho/3,\ \kappa+\lambda/2)
             <\min(3\rho/4,\ C).                               \tag{17}
$$
Indeed $\lambda\ge1/2+5\kappa/6$ gives
$C-2\rho/3\ge(3-47\kappa)/18$ and
$C-\kappa-\lambda/2\ge(3-47\kappa)/12$.
Also $\kappa+\lambda/2\le1/4+3\kappa/2<3/8\le3\rho/4$.
Take $\rho-\nu$ to be the midpoint between the two sides
of (17). Then $\rho/4<\nu<\rho/3$, and (15) saves a power.
In every bilinear piece the independent factor has exponent
between $\rho/4$ and $\rho-\nu<C$, including when it is
longer. Use (11) throughout. The selected moment has no
requirement that the independent factor be shorter.

As in Section 4, take $\xi,\zeta,\epsilon$ sufficiently small
in that order. This proves (3) for $\Lambda(e)$ on both sides
of the comparison. The [prime-power removal](DISTINGUISHED_PRIMES.md#62-unequal-sizes)
and partial summation still apply since $e>R^{1/4}$, giving
(3) for the prime count. This also allows the centered test
and bounded weights on the residue class of the partner prime
as in [the earlier correlation](DISTINGUISHED_PRIMES.md#11-how-this-controls-the-correlation).

## 6. Numerical and formal checks

The [calculation](checks/selected_frequencies.py) evaluates
(4) by tabulating one period of (6) for each $d$. It uses
$M=1080$, $u=1$, all admissible $d\sim A$, all
$K\le k<2K$ and coefficients one. For each box it selects
the first integer $y>K^4$ coprime to $M$ and sums over
**all** $H<m\le2H$, with zero entries where $(m,y)>1$.
It counts the exact equalities independently by grouping
reduced fractions and counting the $m$ coprime to
$\operatorname{lcm}(y,d,d')$. Each surviving equality
contributes one. The two phases agree since $kd'=k'd$
and the denominators are units modulo $M$.

Here are two rows for each sign from the
[archive](checks/selected_frequencies.csv).
The last column is the total second moment divided by the
exact-equality contribution.

| $K$ | $A$ | $H$ | $y$ | $h$ | $\sum_m \lvert F_{m,y}\rvert^2/(HA^2)$ | Total / diagonal |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 125 | 390625 | 629 | $+2$ | 0.009225 | 0.999736 |
| 5 | 125 | 390625 | 629 | $-2$ | 0.009223 | 0.999506 |
| 8 | 64 | 262144 | 4097 | $+2$ | 0.030014 | 1.001408 |
| 8 | 64 | 262144 | 4097 | $-2$ | 0.029942 | 0.999003 |

The examples use a single choice of $y$ at each $K$ and flat
weights. They illustrate the size and both signs of the
off-diagonal contribution. They cannot establish a uniform
estimate for the separated arithmetic coefficients.

The [tests](checks/test_selected_frequencies.py) evaluate the
original phase directly using inverses modulo $Mm$ and exact
rational arguments. They compare both forms, including the
weighted square with shared primes, test Fourier completion on
composite moduli and check the equality counts by enumeration.
They also test smooth completion with Gaussians and the local
factorization in Section 7.

[MixedSelectedFrequencies.lean](BitstringSieve/MixedSelectedFrequencies.lean)
checks inverse lifts, the phase correction, the common
denominator, expansion and bounds for finite sums, normalization
and the exponent comparisons. The analytic estimates and their
assembly into (1)–(3) are outside Lean.

From the Lean directory run

```text
python -B checks/selected_frequencies.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 7. The next transition

At the first point of (16) the scales in question are
$$
      X=K^{11},\quad H=R=K^6,\quad A=K^2,\quad B=K^4 .
$$
In (11) the incomplete-period term is now exactly one.
In (12) the rational equality term is also one. In the
**selected** second moment the rational equality term still
saves $K^{-1}$ and the complete-period term saves $K^{-3}$.

A specific target is to save a power in the remaining
nonzero completion frequencies of (7). With $d,d'\sim K^2$
and $y\sim K^4$ the modulus $L=ydd'$ has size $K^8$.
The interval length is $K^6$, so the frequencies up to
$L/H\asymp K^2$ have no decay from the interval transform
beyond its scale $H/L$. For each pair we used absolute
values on the complete sums
$$
      S_L(j,-h(kd'-k'd)\bar M)
      =\sum_{v\bmod L}^{*}
                e_L\big(jv-h(kd'-k'd)\bar M\bar v\big).
$$
Here $HA^2=K^{10}$ per $y$, while the diagonal is only
$O_\epsilon(K^{9+\epsilon})$ per $y$.

### 7.1 Localizing the remaining sum

Here is a further reduction at this point. It uses the sum over
$y$ needed in (9). The target for that application is a power
saving below $HBA^2=K^{14}$ in the **joint** second moment.
The following reduction of that target does not give a new
estimate uniform in a single $y$.

Majorize the $m$ interval in this nonnegative moment by
$W(m/H)$ for a fixed smooth nonnegative function supported on
$[1/2,4]$ and at least one on $[1,2]$. Write
$\alpha_{y,d,k}=a_{y,d,k} e_M(ku\overline{dy})$ and
$\widehat W(t)=\int W(x)e(-tx)\,dx$. Poisson summation on
the classes in (7) gives the contribution for each tuple as
$$
 \alpha_{y,d,k}\overline{\alpha_{y,d',k'}}\,
 \frac{H}{L}\sum_{j\in\mathbb Z}
       \widehat W(jH/L)\, S_L(j,-hN\bar M).                    \tag{18}
$$
In (18) the bar over a coefficient denotes conjugation.
The diagonal $N=0$ costs $O_\epsilon(K^{13+\epsilon})$
and $j=0$ on $N\ne0$ costs $O_\epsilon(K^{11+\epsilon})$
by Section 2. Use all tuple ranges from (4) and $y\sim K^4$.

Fix $0<\gamma<1/20$ and set $Z=K^\gamma$.
In the rest of (18) we can impose
$$
 \begin{gathered}
    K^2/Z\le |j|\le ZK^2,\qquad (j,L)\le Z,\qquad
                   |N|\ge K^3/Z,\\
    b(L)=\prod_{p^v\parallel L}p^{\lfloor v/2\rfloor}\le Z,
    \qquad (k,d),\ (k',d'),\ (N,y)\le Z
 \end{gathered}                                                \tag{19}
$$
at total cost $O_\epsilon(K^{14+\epsilon} Z^{-1/2})$.
All the removals here are bounds for sums of absolute values.

To prove this, the Weil bound gives
$O_\epsilon(K^{4+\epsilon}(j,L)^{1/2})$ for each complete
sum. For $J\ge1$ and $0\le t\le1$,
$$
        \sum_{1\le j\le J}(j,L)^t
           \le\sum_{b\mid L} b^t\lfloor J/b\rfloor
           \le J\tau(L).
$$
Thus the nonzero frequencies together, including the factor
$H/L\asymp K^{-2}$ and the rapidly decaying transform,
cost $O_\epsilon(K^{4+\epsilon})$ per tuple. The lower tail
of $j$ saves $1/Z$, the upper tail saves any fixed inverse
power of $Z$, and $(j,L)>Z$ saves $1/\sqrt Z$ by replacing
$(j,L)^{1/2}$ with $(j,L)/\sqrt Z$ there. There are
$O(K^{10})$ tuples in total.

For each of the remaining exclusions it suffices to discard
$O_\epsilon(K^{10+\epsilon}/Z)$ tuples.

* With $d,d',k'$ fixed, the small nonzero $N$ condition
  permits $O(1+K/Z)$ choices of $k$.
* For $(k,d)>Z$ count simultaneous multiples of each
  $b>Z$ and sum $O(K^3/b^2)$. Likewise for $(k',d')$.
  For $(N,y)>Z$ fix $N\ne0$ first and count $y$ divisible
  by one of the $O_\epsilon(K^\epsilon)$ divisors of $|N|$
  above $Z$.
* If $b(L)>Z$, then $L$ is divisible by some $b^2$ with
  $b>Z$. At most $O(K^8/Z)$ integers $L\ll K^8$ have this
  property by summing $O(K^8/b^2)$. Each has
  $O_\epsilon(K^\epsilon)$ factorizations $L=ydd'$, and
  there are $O(K^2)$ choices of the two numerators.
  This step uses the average over $y$.

### 7.2 Three large squarefree factors

On (19) we can write
$$
             L=L_0 L_y L_d L_{d'},\qquad L_0\le Z^7 ,
$$
with all four factors pairwise coprime. Put all the exact
prime powers $p^v\parallel L$ with $v\ge2$ in $L_0$. Their
product is at most $b(L)^3$ since $v\le3\lfloor v/2\rfloor$.
Among the remaining primes put those dividing $jN$ in $L_0$
too. The ones dividing $j$ cost at most $Z$. Each remaining
prime dividing $N$ meets exactly one of $y,d,d'$. If it meets
$d$ then it divides $k$, and if it meets $d'$ then it divides
$k'$. Thus the ones dividing $N$ cost at most
$(N,y)(k,d)(k',d')\le Z^3$. Assign each leftover prime to
the unique factor it meets.

The three other factors are squarefree, coprime to $jN$,
and satisfy $L_y\gg K^4/Z^7$ and $L_d,L_{d'}\gg K^2/Z^7$.
For any of the four factors $b$ put $c_b=L/b$.
By the Chinese remainder theorem the complete sum in (18)
is the product of
$$
 S_b\big(j\overline{c_b},-hN_b\overline{M c_b}\big),
 \qquad
 \begin{array}{c|rrrr}
    b& L_0 & L_y & L_d & L_{d'}\\ \hline
    N_b& N & N & kd' & -k'd
 \end{array}                                                   \tag{20}
$$
with a factor of one at modulus one. In particular at the
three large moduli **both arguments are units** since
$(M,L)=1$ and $h=\pm2$. The small factor can retain
imprimitive arguments.

Thus the next target for the selected method is a bound
$O(K^{14-\epsilon_0})$ for some $\epsilon_0>0$ on (18)
summed under (19), retaining the signs of (20) and the weights.
The two denominator components involve separate numerators.
The component modulo $L_y$ couples them. This is a more
restricted sum than the one before (19), but the power
saving on it remains open. Crossing the full step threshold
would also require uniformity in nearby scales and a check of
the free-factor cutoff.

The [Kloosterman rectangle study](KLOOSTERMAN_BOXES.md)
obtains the joint saving by averaging a product at the four
corners of a rectangle over two unit coefficients. It checks
the nearby scales and the free-factor cutoff. This improvement
uses a stratification theorem from a preprint.
