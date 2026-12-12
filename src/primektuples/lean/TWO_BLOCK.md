# The two-block contribution at gap two

The [complementary divisor calculation](COMPLEMENT.md) suggests a
coefficient $2\log 2=1.386294\ldots$ for partners with two distinct
prime factors. At $P=100003$ the observed coefficients are $1.446666$
and $1.449146$. Where does the extra $0.06$ come from?

A model using only partner sizes predicts $1.447506$ and $1.447505$.
It has two corrections with **opposite signs**. The contribution from
products of two distinct primes falls below $2\log 2$ at this scale.
Partners such as $3^2 q$ more than fill that deficit.

* At **gap two**, we evaluate a sum over actual small blocks, prove
  upper bounds at both ends of the factor range and isolate a single
  cofactor error. Proving cancellation of that error remains open.
* **Averaging over shifts** gives the actual two-block coefficient
  through its first correction, including the contribution from powers.
* The exact identity and a conditional limit equivalence are in
  [Lean](BitstringSieve/MixedTwoBlock.lean). The analytic estimates
  below are paper arguments.

## 1. An exact identity and two estimates to compare

Keep one orientation of the [mixed trials](MIXED.md) throughout.
In $p_n^2\le a+2<p_{n+1}^2$, $3\le n<N$, the composite $c$ survives
through $p_n^\alpha$. Its partner is $b=c+2$ for CP and $b=c-2$ for
PC. Thus CP and PC specify which partner is tested for primality.
We impose **no primality condition** on $b$ in the trial set.
Use natural logarithms and write

$$
 \begin{gathered}
 P=p_N,\quad X=P^2,\quad L=\log X,\quad
 L^{-A}\le\delta=1-\alpha\le 1/10,\\
 R=\sum_{\rm trials}\frac1{\log b},\qquad
 \mathfrak S=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad
 Z=\mathfrak S\log((2-\alpha)/\alpha)\frac X{L^2}
   \sim\mathfrak S R .
 \end{gathered}
$$

Here $A>0$ is fixed, and $p$ always denotes a prime. In a sum over
**hits** take one trial and one whole block $d=p^j\parallel b$,
$j\ge1$, with $d<q=b/d$. In particular $p\nmid q$. Put
$w_b(d)=2\log d/\log b$. The contribution at $\omega(b)=2$ is exactly

$$
 E_2=\sum_{\rm hits} w_b(d)\,\mathbf1_{q\ {\rm prime\ power}}. \tag{1}
$$

A prime power includes a prime. Removing a whole block reduces
$\omega$ by one. For two blocks their values are distinct, so only
the smaller passes the strict test. Its weight is the two-block
formula of [COMPLEMENT.md, equation (3)](COMPLEMENT.md). For example
$45$ contributes $2\log 5/\log 45$ and $63$ contributes
$2\log 7/\log 63$. For $99$ the smaller block is $9$.

Define the local estimate and its exact discrepancy by

$$
 \rho(p)=\frac{p-1}{p-2},\qquad
 U=\sum_{\rm hits} w_b(d)\frac{\mathfrak S\rho(p)}{\log q},
 \qquad
 \Delta=\sum_{\rm hits} w_b(d)
 \left(\mathbf1_{q\ {\rm prime\ power}}-
                  \frac{\mathfrak S\rho(p)}{\log q}\right).
$$

All partners here are odd. At another odd prime $\ell$, a uniform
unit $c\bmod\ell$ gives a hit on $q$ with frequency $1/(\ell-1)$.
Relative to an ordinary integer, avoidance contributes
$1-1/(\ell-1)^2$ to the prime density. At $p$, avoidance is already
forced, replacing this factor by $p/(p-1)$. Their ratio is $\rho(p)$.
This motivates the centering. The identity $E_2=U+\Delta$ holds
regardless of its accuracy.

Now replace each possible unitary hit by mass $1/d$. Define

$$
 B(t)=\sum_{\substack{d=p^j<\sqrt t\\p>2,\ j\ge1}}
    \frac{2\log d}{\log(t/d)}\frac{\rho(p)}{d},
 \qquad B_X=\frac1R\sum_{\rm trials}\frac{B(b)}{\log b}.
$$

$B_X$ only uses the sizes of the partners. $U$ uses their actual
divisors but never tests the cofactor for primality.

Sections 2 and 3 give

$$
 \boxed{\quad
 B_X=2\log 2+\frac{2C}{L}+O_A\left(\frac{\log L}{L^2}\right),
 \qquad
 \frac{U}{\mathfrak S R}=B_X+O_A\left(\frac{\log L}{L}\right).
 \quad} \tag{2}
$$

The second error is larger than the correction in the first formula.
At gap two the consequence is the leading-order equivalence

$$
 \frac{E_2}{\mathfrak S R}\longrightarrow 2\log 2
 \quad\Longleftrightarrow\quad \Delta=o(Z).
 \tag{3}
$$

No estimate for the total complementary weight is needed here.

The [four-prime determinant study](DETERMINANT.md) develops the
remaining correlation at gap two. It also refines the average in
Section 4 below by analyzing individual even gaps outside an
exceptional set, with a different normalization for each gap.

## 2. Why the size estimate approaches the limit from above

Let $\gamma$ be Euler's constant. The relevant constants are

$$
 \begin{aligned}
 C&=-\gamma-\log 2+
       \sum_{p>2}\frac{2\log p}{(p-1)(p-2)}
       \simeq 0.44842,\\
 C_{\rm pow}&=\sum_{p>2}\log p\,\rho(p)
       \left(\frac p{(p-1)^2}-\frac1p\right)
       \simeq 1.49348 .
 \end{aligned}
$$

For scale, truncation through $10^7$ gives $0.44842142$ and
$1.49348466$ respectively, with positive tails $O(10^{-7})$ by
partial summation and prime counting. Split $B_X$ according to the
smaller block. The prime part has leading coefficient $2\log 2$
and correction $2(C-C_{\rm pow})/L$, with $C-C_{\rm pow}\simeq-1.04506$.
The higher powers supply $2C_{\rm pow}/L$. Both errors are
$O_A(\log L/L^2)$.

To prove this, put
$\mathcal A(v)=\sum_{d=p^j\le e^v,\ p>2}(\log d)\rho(p)/d$.
For any fixed $K$,

$$
 \mathcal A(v)=v+C+O_K((1+v)^{-K}),\qquad v\ge0 .
$$

Indeed the prime number theorem with arbitrary log saving and
partial summation give
$\sum_{m\le u}\Lambda(m)/m=\log u-\gamma+O_K((\log u)^{-K})$
for $u\ge2$. The constant follows by matching the constant term of
$-\zeta'(1+s)/\zeta(1+s)$ as $s\downarrow0$. Removing two costs
$\log 2$. At each odd prime the change, divided by $\log p$, is

$$
 \sum_{j\ge1}\frac{j\rho(p)-1}{p^j}
  =\frac{p}{(p-1)(p-2)}-\frac1{p-1}
  =\frac{2}{(p-1)(p-2)}.
$$

The tails here decay exponentially in $v$ up to polynomial factors.
Separate $p>e^{v/2}$ and use the geometric tail starting at
$j>v/\log p$ for smaller primes. The same calculation for $j\ge2$
alone gives a cumulative mass tending to $C_{\rm pow}$.

Write $l=\log t$. Integrate $2/(l-v)$ against $d\mathcal A(v)$
over $0\le v<l/2$. The continuous part $dv$ gives
$2\int_0^{1/2} dx/(1-x)=2\log 2$. For the rest, integration by
parts gives $2C/l+O(l^{-2})$. Explicitly the constant part of
$\mathcal A(v)-v$ contributes $C$ times the kernel at zero, and
its integrable error costs $O(l^{-2})$ from the derivative, with
a negligible endpoint error. A possible atom at the excluded
endpoint is $O(t^{-1/2})$ after applying the kernel. The power
part follows in the same way. Discarding $b<X/L^F$ for large
fixed $F$ costs arbitrarily little on this scale by injectivity
and boundedness of $B$. Elsewhere $l=L+O_F(\log L)$, proving
the first formula of (2).

## 3. What transfers at the fixed gap

Work on $b\ge X/L^F$ as in Section 2, increasing $F$ for any desired
log saving. For $E_2$ each score is at most one. For $U$ one can
use $\sum_{d=p^j\parallel b}w_b(d)=2$ and $\log q>\frac12\log b$
on hits. These bounds justify the initial omission.

### 3.1 Actual hits below the square root

Let $D_0=\sqrt X/L^D$ for sufficiently large fixed $D$. For
$d=p^j\le D_0$ the condition $d<q$ is automatic. In $U$ write

$$
 \mathbf1_{d\parallel b}=\mathbf1_{d\mid b}-\mathbf1_{dp\mid b}.
$$

The [rectangle estimate in MIXED.md, Sections 2–3](MIXED.md) uses
the [multiplicative large sieve](https://kskedlaya.org/ant/chap-bombieri2.html)
to transfer divisibility to density $1/\varphi$ with arbitrary
log saving up to $\sqrt X/L^{D'}$ for suitable $D'$. In the second
term omit $p>L^G$ with error $\ll X\sum_{p>L^G}\sum_{j\ge1}p^{-j-1}
\ll X/L^G$ on both sides, by injectivity and $\varphi(p^{j+1})\gg p^{j+1}$.
Take $D>D'+G$. Freeze the log weights on each cell of a sufficiently
fine geometric grid as in [COMPLEMENT.md, Section 4.1](COMPLEMENT.md).
Their derivatives in $\log b$ are bounded, the moduli have bounded
multiplicity and the sieve cutoff exponent $D'$ can be chosen after
the grid. Thus the main density for the difference is exactly

$$
 \frac1{\varphi(d)}-\frac1{\varphi(dp)}=\frac1d.
$$

This proves the comparison with the corresponding part of
$\mathfrak S R B_X$ with error $O_{A,J}(X/L^J)$ for any prescribed
$J$ and suitable $D$. The argument works separately for each of the
two types of smaller block.

### 3.2 The upper end of the range

For $0\le v\le1/20$, restrict to
$1/2-v\le\log d/\log b<1/2$. Both the actual $E_2$ and $U$ in this
range satisfy

$$
 \ll_A Z(v+1/L). \tag{4}
$$

Here and below, the sum of reciprocals of prime powers $p^j>M$,
$j\ge2$, is $O(M^{-1/2})$. Split at $p=\sqrt M$ and sum a geometric
series for each smaller $p$. Consequently a higher power $d$ in
this range costs a power saving by counting multiples. The same
holds if $q$ is a higher prime power. In fact for *all* hits with
such $q$, on a dyadic piece $Y\le b<2Y$ we have $q>\sqrt Y$, so
the total count is $O(Y^{3/4})$.

It remains to count $b=dr$, $c=st=dr\pm2$, where $s\le t$ are
primes, $d$ is prime, and $r$ must also be prime for $E_2$.
Use the box argument of [COMPLEMENT.md, Section 4.3](COMPLEMENT.md)
with $a_0=1$, $p=s$ and $x=\log(\sqrt b/d)$. We give the changes
since the number of primality tests is important. There are
$O(1+vL)$ unit intervals of $x$. In each, both side lengths are
$\le X^{0.56}$, so the same length error applies. For $U$ sieve
$d,t$ through $z=X^{1/100}$, giving forbidden proportion
$(2\ell-1)/\ell^2$ at odd $\ell$. For $E_2$ sieve $d,r,t$,
giving $(3\ell-2)/\ell^2$. The disjoint forbidden sets are the
required axes and the nonzero product congruence. Their Selberg
denominators are $\gg L^2$ and $\gg L^3$ respectively, by the
same truncated Euler product proof. The total area per $s$ on
a dyadic $c$-piece of size $Y$ is $O(\min(1,\delta L)Y)$ per
unit interval. As there,
$\min(1,\delta L)\sum_s 1/s\ll\delta$. Hence the two counts per
interval are

$$
 \ll_A \delta X/L^2+X^{0.93},\qquad
 \ll_A \delta X/L^3+X^{0.93}
$$

respectively. Each local weight is $O(1/L)$ and each actual weight
is at most one. This proves (4).

Take $v=O_D(\log L/L)$ large enough to cover $d>D_0$. The corresponding
part of $B_X$ is $O_D(\log L/L)$ by the prime harmonic sum and the
power bound. This completes the proof of (2). For $j\ge2$ alone
there is no loss near the square root, so
$U_{\rm pow}/(\mathfrak S R)=2C_{\rm pow}/L+O_A(\log L/L^2)$.

### 3.3 Repetition and the small end

At the fixed gap the actual contribution with either exponent
greater than one satisfies

$$
 E_{2,\rm repeated}\ll_A Z/L . \tag{5}
$$

We already treated large cofactor powers. For $d=p^j$, $j\ge2$,
discard $d>X^{1/8}$ by the reciprocal tail bound. For each remaining
$d$, impose $d\mid b$ and sieve $b/d$ through $X^{1/16}$. Its
desired prime value exceeds the sieve level. By the argument of
[COMPLEMENT.md, Section 5](COMPLEMENT.md), the upper bound has
main term $\ll Z/\varphi(d)$ with remainders summing to
$O_{A,J}(X/L^J)$. Indeed the local densities are $1/\ell$ for
$\ell=p$ and $1/(\ell-1)$ otherwise, the Selberg denominator is
$\gg L$, and the expanded moduli are at most $X^{1/4}$, with
cost at most $\tau(m)3^{\omega(m)}$ for modulus $m$. Multiply by
$O(\log d/L)$ and use $\sum_{p,\ j\ge2} \log(p^j)/\varphi(p^j)<\infty$.
This proves (5).

For primes $d\le X^\epsilon$ with $0<\epsilon<1/8$ the same argument
and $\sum_{p\le X^\epsilon}(\log p)/(p-1)\ll\epsilon L+1$
give $O_A(Z(\epsilon+1/L))$. The corresponding estimate for $U$
follows from Section 3.1. Together with (4) and (5), this puts the
entire leading question in the ordinary prime range. More precisely
let $\Delta_\epsilon$ sum

$$
 \frac{2\log p}{\log b}
 \left(\mathbf1_{b/p\ {\rm prime}}-
       \frac{\mathfrak S\rho(p)}{\log(b/p)}\right)
$$

over trials and $p\parallel b$ with $b^\epsilon<p<b^{1/2-\epsilon}$.
For $0<\epsilon<1/20$,

$$
 |\Delta-\Delta_\epsilon|\ll_A Z(\epsilon+1/L).
$$

Thus (3) is equivalent to
$\lim_{\epsilon\downarrow0}\limsup_{X\to\infty}|\Delta_\epsilon|/Z=0$.
This leaves a weighted correlation of two products of two primes at
distance two. Neither a very small factor nor the immediate vicinity
of the square root can change the leading coefficient.

### 3.4 The predicted distribution inside the remaining range

There is a more localized test than the total $2\log 2$. For fixed
$0<u<v<1/2$ retain only prime $d$ with $u<\log d/\log b\le v$.
Write $U(u,v)$ for that part of $U$. Then

$$
 \frac{U(u,v)}{\mathfrak S R}
    =2\log\frac{1-u}{1-v}+O_{A,u,v,J}(L^{-J})
 \qquad\text{for every fixed }J.
$$

Indeed $b^v<D_0$ eventually. Section 3.1 applies with the two
additional cutoffs. One can sandwich them on each cell by their
extreme values. The difference in the model is bounded by the
logarithmic mesh size plus $O_{u,v}(X^{-u/2})$ per trial by summing
$1/d$ even over all integers in each boundary interval. In the
Stieltjes integral of Section 2 both endpoints now tend to infinity
in proportion to $L$. The constant in the cumulative mass cancels
between the endpoints, and higher powers there have negligible mass.
This leaves $2\int_u^v dx/(1-x)$, as claimed.

Thus the local estimate predicts the same mass for
$1/16<x\le1/4$ and $1/4<x\le2/5$, since the two ratios of $1-x$
are both $5/4$. Section 5 compares the actual scores on those
intervals. Proving the same asymptotic for every interval of the
actual score would be stronger than (3).

## 4. The actual coefficient on average over shifts

Take the largest primorial $W\le L$ with last prime $w$, set
$m=\lfloor X^{3/5}/W\rfloor$ and $H=mW$. For $1\le k\le m$ replace
$b$ by $b_k=b+kW$ for CP and $b_k=b-kW$ for PC. Keep the **original**
trials and threshold on $c$, allowing the partner to cross window
boundaries. Set the contribution to zero if $b_k\le1$. Write
$E_2(k)$ for the resulting two-block sum and put

$$
 \mathfrak S_W=2\prod_{2<p\le w}\left(1-\frac1{(p-1)^2}\right).
$$

Then

$$
 \boxed{\quad
 \frac1{m\mathfrak S_W R}\sum_{k=1}^m E_2(k)
   = B_X+O_A\left(\frac1{Lw}+\frac1{L^2}\right)
   =2\log 2+\frac{2C}{L}+o(1/L).
 \quad} \tag{6}
$$

With the same normalization, restricting to partners with a repeated
prime gives $2C_{\rm pow}/L+o(1/L)$, and restricting to products of
two distinct primes gives $2\log 2+2(C-C_{\rm pow})/L+o(1/L)$.
The exact $\mathfrak S_W$ matters for this precision. Its convergence
to $\mathfrak S$ alone would only justify a leading term.

**Proof.** As before discard $b<X/L^F$ for large fixed $F$,
at cost $O(X/L^F)$ per shift. The estimate for higher powers of
the larger block in Section 3.2 applies separately to every shift
since $b\mapsto b_k$ is injective. For a smaller block $d=p^j$ we
can therefore just ask for $b_k=dq$ with $q$ prime and $d^2<b_k$.
The prime $q>d$ makes the divisor unitary automatically. Replace
$w_{b_k}(d)$ by $w_b(d)$ with error $O(HL^F/X)$ per counted pair.
Replace $d^2<b_k$ by $d^2<b$. In the boundary band $|b-d^2|\le H$
there are $O(H)$ possible $b$ per $d$ and $O(1+H/d)$ possible
primes, each determining at most one shift. The error after
averaging is $\ll W(\sqrt X+HL)$, using $d\le\sqrt{X+H}$.
Both replacements cost $O_{A,J}(X/L^J)$ for any prescribed $J$.

Fix $d$ and set $g=(d,W)$, $M=W/g$. We need $g\mid b$ and
$(b,M)=1$. Under these conditions $q$ lies in one reduced class
modulo $M$ given by $(d/g)q\equiv b/g\bmod M$. Here $W$ is
squarefree and $d$ is a power of one prime. A large prime $q$
cannot occur if the conditions fail. Its interval has length
$h_d=H/d$, immediately to the right or left of $b/d$.

For precision we detail the short interval input. For reduced classes
$r\bmod M$ write

$$
 D_r(u)=\pi(u;M,r)-\pi(u-h_d;M,r)
       -\frac1{\varphi(M)}\int_{u-h_d}^u\frac{ds}{\log s}.
$$

On dyadic pieces $T\le u\le2T$ within
$X/(2dL^F)\le u\le2X/d$ we have, for every fixed $K$,

$$
 \sum_{r\bmod M}^{*}\int_T^{2T}|D_r(u)|^2\,du
   \ll_{K,F} h_d^2 T/L^{2K}.
$$

Use [Harm, Corollary 2.12 and the remark following Corollary 2.13](https://arxiv.org/pdf/2507.15334#page=8)
with density exponent $7/3$. Indeed $M\le L$, $\log T\asymp L$,
and $h_d\gg T^{1/5}$, since $d\le\sqrt X$. This exceeds the
required exponent $1/7+\epsilon$ for small fixed $\epsilon$.

Take $u=b/d+h_d$ for CP and $u=b/d$ for PC. Moving $u$ within
its unit interval changes $D_r$ by $O(1)$, including the possible
change from open to closed endpoints for PC. Each unit interval
contains $O(d)$ sample points since $b$ is injective. Integrate
over each such interval and apply Cauchy–Schwarz to the sampled
absolute errors. The resulting bound for fixed $d$ is
$\ll Xh_d/L^K+X$, increasing $K$ first to absorb dyadic losses.
The $O(1)$ variation is charged separately. Summing and dividing
by $m$ costs $\ll XW L^{1-K}+X^{3/2}/m$, which saves any prescribed
logarithmic power by choice of $K$. Freezing the integral at
$1/\log(b/d)$ incurs relative error $O(HL^F/X)$, also harmless.

The averaged count at $b,d$ thus has main weight

$$
 \mathbf1_{g\mid b,\ (b,M)=1}
       \frac{W}{d\varphi(M)\log(b/d)} .
$$

Finally average the indicator over the reduced classes of $c\bmod W$
using [MIXED.md, Section 2](MIXED.md). That estimate is uniform in
the upper endpoint on the retained range by the same rectangle proof.
Hence partial summation permits the cutoff $b>d^2$ and the smooth
log weights. Their total variation per $d$ including the prefactor
is $O(W/d)$, so summing over $d$ and classes uses only log powers.

For $p\nmid W$ the eligible fraction is
$\prod_{2<\ell\le w}(\ell-2)/(\ell-1)$, since the offset is two.
Multiplying by $W/\varphi(W)$ gives $\mathfrak S_W$. For $p\mid W$
the factor at $p$ changes to $1/(p-1)$ and $W/\varphi(M)$ gains
$p-1$, giving $\mathfrak S_W\rho(p)$. Consequently (6) holds up to
arbitrary log saving with $B_X$ replaced by its version with
$\rho(p)=1$ for $p>w$. Restoring those factors costs at most

$$
 \ll \frac1L \sum_{p>w}\frac{\log p}{p^2}\ll\frac1{Lw}
$$

by prime counting. The calculation works separately for $j=1$
and $j\ge2$. Section 2 completes the proof.

This is an average over positive gaps $2+kW$. It controls no
individual gap, including the original gap two.

## 5. Numerical check at gap two

All scores below use the denominator $\mathfrak S R$, with the
Euler product taken through one million. The [data](checks/two_block.csv)
use $\alpha=0.99$ and the same trials as [COMPLEMENT.md](COMPLEMENT.md).
The first estimate in each group uses partner sizes alone, the
second weights actual hits, and the last tests the cofactor.

| $P$ | CP $B_X$ | CP $U$ | CP $E_2$ | PC $B_X$ | PC $U$ | PC $E_2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1009 | 1.497822 | 1.450283 | 1.468860 | 1.494291 | 1.427960 | 1.547269 |
| 3163 | 1.484691 | 1.473904 | 1.504195 | 1.484106 | 1.466929 | 1.532470 |
| 9973 | 1.469762 | 1.465370 | 1.474065 | 1.469680 | 1.460820 | 1.483082 |
| 31607 | 1.457325 | 1.456347 | 1.457703 | 1.457314 | 1.455643 | 1.457359 |
| 100003 | 1.447506 | 1.447249 | 1.446666 | 1.447505 | 1.447316 | 1.449146 |

At $P=100003$ the full finite expression is important. Keeping just
$2\log 2+2C/L$ gives $1.42524$. The split below shows the sizes of
the two offsetting effects. Here a power means exponent at least two.

| Smaller block | CP $B_X$ | CP prime $q$ | CP power $q$ | PC $B_X$ | PC prime $q$ | PC power $q$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Prime | 1.281909 | 1.278938 | 0.001767 | 1.281908 | 1.281496 | 0.001750 |
| Power | 0.165597 | 0.165862 | 0.000100 | 0.165597 | 0.165865 | 0.000035 |

For CP, $1\,781\,718$ products of distinct primes contribute
$1.278938$. The other $300\,325$ two-block partners contribute
$0.167728$. Only $1\,299$ of those have the **larger** block a
higher power. The corresponding PC counts are $1\,783\,228$,
$299\,906$ and $1\,238$. The discrepancies $\Delta/(\mathfrak S R)$
are $-0.000583$ and $+0.001830$ respectively. The different signs
and larger discrepancies at smaller endpoints caution against
inferring a cancellation rate.

### Two intervals with the same predicted limit

The [interval counts](checks/two_block_intervals.csv) use $x=\log p/\log b$
for a smaller block that is prime. The actual columns here require
**both blocks prime**, to match the test in Section 3.3. As before,
the numbers are divided by $\mathfrak S R$.

| Range of $x$ at $P=100003$ | CP $U$ | CP actual | PC $U$ | PC actual |
| :--- | ---: | ---: | ---: | ---: |
| $(1/16,1/4]$ | 0.411419 | 0.411531 | 0.411321 | 0.411467 |
| $(1/4,2/5]$ | 0.437270 | 0.435649 | 0.437622 | 0.437689 |

The common limit of the two **local estimates** is
$2\log(5/4)=0.446287\ldots$. The observed difference between the
intervals is already largely present before testing the cofactor.
In the first interval the lower cutoff $b^{1/16}$ is still only
about $4.22$ at the upper endpoint. Discreteness of the small primes
matters. The largest absolute deviation in the table from the local
estimate is $0.001621$ in the second CP interval. Testing equality
of the raw interval scores alone would conflate two different errors.

### Checking the average independently

The [shift counter](checks/two_block_shifts.py) enumerates products
of two coprime prime powers, in increasing order of the smaller
block. For each product it counts original partners in the appropriate
interval and residue class by binary search. This includes all shifts
in (6), even when a window boundary is crossed. The [shift data](checks/two_block_shifts.csv)
use $W=6$ and $\mathfrak S_W=3/2$. Here $B_{X,W}$ denotes the finite
expression in Section 4 with $\rho(p)$ set to one for $p\nmid W$.

| $P$ | Shifts | CP $B_{X,W}$ | CP average | PC $B_{X,W}$ | PC average |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1009 | 670 | 1.422901 | 1.393631 | 1.419731 | 1.449619 |
| 3163 | 2642 | 1.424210 | 1.415646 | 1.423679 | 1.439032 |
| 9973 | 10481 | 1.419191 | 1.416640 | 1.419116 | 1.427049 |

The averages divide by $m\mathfrak S_W R$. These finite calculations
use much smaller endpoints than the gap-two table. In particular
the largest prime in the primorial is still just three.

## 6. Reproduction and formal scope

[MixedTwoBlock.lean](BitstringSieve/MixedTwoBlock.lean) works in
the namespace `BitstringSieve.Mixed.TwoBlock`. The theorem `split`
proves (1) per integer, using the whole prime power in the natural
number factorization. `test_iff` identifies the cofactor predicate.
`identity` sums over the mixed trials for arbitrary centering and
`limit_iff` proves the equivalence given convergence of that centering.
For (3) use `density` with $\mathfrak S$ and scale $\mathfrak S R$.
The model limit, bounds and shifted average are outside Lean.

Run from the Lean directory with Python, NumPy and Numba.

```sh
python -B checks/two_block.py
python -B checks/two_block.py --intervals
python -B checks/two_block_shifts.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [counter](checks/two_block.py) generates the trial partners
from the composite side alone. To evaluate $B_X$ it groups partners
by the last admissible $d$ and accumulates the first 42 terms of
the geometric expansion of $1/\log(b/d)$. The ratio is strictly
below $1/2$, so the relative truncation error before rounding is at
most $2^{-42}$. The cutoff uses integer squares. In the CSV each
row covers one type of smaller block and one range starting at
`d_min` and ending before the next power of ten, with the last
range open above. The trials and $R$ columns repeat the group
totals. The four score columns are contributions to be summed.

The interval option uses the integer comparisons $d^{16}\le b$,
$d^4\le b$ and $d^5\le b^2$. The [tests](checks/test_two_block.py)
verify these cutoffs, recover the original prime-block totals from
the intervals and compare the moment method with
a direct double sum including exact squares, enumerate divisors
independently on small examples, and check all ten counts, repeated
counts and scores against [complement.csv](checks/complement.csv).
For three small endpoints they also factor every individual shifted
partner directly and compare all four exponent combinations with
the product enumeration.
