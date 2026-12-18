# Rough cofactors with no prime in a prescribed interval

This addresses the [missing-hit term](FACTOR_CONTRAST.md#what-remains)
in the exact sample $abc+2=pqjf$. All four prime conditions on
$p,q,j,f$ and the original mesh are imposed in the counts below.
The full no-hit lower bound with the original $a,b$ is **open**.

The [subsequent single-hit analysis](SINGLE_HIT.md) raises
the bound for at most one hit to $5.297$ and isolates a prime
and semiprime count whose upper bound would suffice for $4.76$.

The results proved here are as follows.

* There is a positive lower bound for absence throughout
  $(X^{.1929},X^{.194}]$. The bound for the shorter interval
  ending at $X^{.1933}$ is over $2.17$ in the normalization below.
* Across the entire interval $(X^{.1929},X^{.2}]$, a normalized
  count greater than $4.79$ has **at most one** hit. We can
  restrict where that one hit occurs while keeping a positive bound.
* A positive lower bound holds for absence on any subset of the
  full interval of limiting upper reciprocal mass at most $.0028$,
  even when the subset varies with $X$.
* Section 6 gives a sufficient signed estimate for the full no-hit
  count involving only short extra divisors. It quantifies exactly
  which inequality in the distribution input is missing.

For comparison, changing just the exponent range of $a$ from
$[.201,.202)$ to $[.190,.191)$ gives an unconditional no-hit lower
bound greater than $.20$ on the **full** interval. This last result
is for a different family and does not transfer back to the original
one. The change allows the two smaller modulus factors to exchange
roles in the distribution estimate.

## 1. The count

Use $L=\log X$, $\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$
over primes and the [original intervals](BAND_CORRELATION.md#1-the-setup).
The exponents $A,B,P,Q,J$ of $a,b,p,q,j$ to base $X$ range over

$$
 [.201,.202),\quad [.203,.204),\quad [.205,.206),\quad
 [.230,.240),\quad [.250,.260).
$$

For $p,q,j$ use full geometric cells of ratio $1.01$ with left
endpoints $p_0,q_0,j_0$. Require $f$ prime in
$[X/(2p_0q_0j_0),.6X/(p_0q_0j_0))$. Write $\mathcal T$ for the
resulting products $t=pqjf$. The representation is unique. Put

$$
 \begin{aligned}
 Y&=|\mathcal T|\sum_{a,b}\frac1{(a-1)(b-1)},\\
 [H]_w&=\frac{L}{\mathfrak S Y}\sum_{a,b,c}
          \mathbf1_{abc+2\in\mathcal T}H(c),\\
 b_0&=.22/3,\quad I(c)=\mathbf1_{P^-(c)>X^{b_0}},\\
 \mathcal B_v&=\{\ell\text{ prime}: X^{.1929}<\ell\le X^v\},
 \qquad \mathcal B=\mathcal B_{.2}.
 \end{aligned}
$$

Here $P^-$ denotes the least prime factor. The cofactor $c$ is
odd. A hit is a **distinct** prime divisor, so powers count only
once. For $V\subseteq\mathcal B$ write $N_V(c)=\#\{\ell\in V:\ell\mid c\}$,
$Z(V)=[I\mathbf1_{N_V=0}]_w$ and $Z=Z(\mathcal B)$.
These quantities depend on $X$. Since $Y\asymp X/L$, a fixed
positive normalized lower bound gives a count of order at least
$X/L^2$. No lower bound is claimed for each individual $p,q$.

The following table concerns the **original** family. Each row
is a lower bound on $\liminf Z(\mathcal B_v)$.

| $v$ | Lower bound |
|---:|---:|
| $.1933$ | $2.17$ |
| $.1934$ | $1.45$ |
| $.1935$ | $.89$ |
| $.1939$ | $.009$ |
| $.1940$ | $.00001$ |

## 2. First sieve the cofactor with the exact factorization

Split the $a,p$ ranges into fixed exponent rectangles. Write
$\bar A,\bar P$ for upper endpoints and use the mass $Y_{\rm cell}$
in place of $Y$ within a rectangle. Retain the full $p$ mesh cells
contained in the rectangle, discarding the boundary cells for a
lower bound. Their relative main mass tends to zero.

For $2b_0<d\le4b_0$ with $d<.625-\bar P-\bar A$, in the ranges
used below, we have

$$
 \liminf [I]_{w,{\rm cell}}\ge
       f_d=\frac2d\log(d/b_0-1). \tag{1}
$$

Use the lower [Iwaniec linear sieve in Matomäki and Shao,
Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30) at level
$X^d$ with odd primes through $X^{b_0}$ and density $1/(\ell-1)$.
The density product is asymptotic to
$\mathfrak S e^{-\gamma}/(b_0L)$ and the linear sieve parameter
$d/b_0$ is in the range giving (1).

Here and throughout the forward estimates use
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20).
The convolution is $n=p$, $m'=qjf$, with residue $2$.
The prime factor $p$ gives the required
[Siegel–Walfisz condition](HIT_SPLITS.md#2-why-the-short-factor-matters).
In exponent notation the three modulus factors must satisfy

$$
 Q_1<P,\qquad 2P+Q_2+2Q_3<1,\qquad
 2P+5Q_2+2Q_3<2 \tag{2}
$$

with fixed margins. Split each well-factorable weight at exponents
$h=.25-\bar A$, $d-h$. Use the three factors $b,au,v$ where
$u\le X^h$, $v\le X^{d-h}$. Then $B<P$, $Q_2\le.25$ and
$2\bar P+.25+2(d-h)=2(\bar P+\bar A+d)-.25<1$.
The third inequality follows by adding $4(.25)$.
Here $h>0$, $d-h>0$ and $a$ can be recovered uniquely from $au$.
The [coprimality separation for the two sieve factors](PARITY_SIEVE.md#3-proof-of-the-cancellation-in-6)
applies without the Fourier cutoff. In particular open $(u,v)=1$
by Möbius inversion, discard common divisors larger than a
sufficient power of $L$ by the reciprocal-square tail there, and
apply (2) to the remaining independent coefficients. The sieve
factors are below $p$, as are $a,b$, so the coprime main term is
exact. All prime cells and dyadic subdivisions cost only powers
of $L$. Arbitrary logarithmic saving absorbs them. The sieve
precision is fixed first and may tend to zero after the liminf.

On the entire original rectangle take $d=.2169$. Thus

$$
 \liminf [I]_w\ge f_{.2169}>6.194 . \tag{3}
$$

## 3. Upper bound for a hit by varying the sieve level

This step keeps the condition $t=pqjf$ exactly. Pay for each
hit $\ell$ only after requiring divisibility by $ab\ell$.
For primes in a fixed exponent block $E=\log_X\ell\in(l,r]$,
let $\bar M=\max(\bar A,r)$ and $\bar N=\min(\bar A,r)$.
In each application $a$ and $\ell$ are in disjoint exponent ranges
with a fixed order. The extra level available is

$$
 k_* = 1-2\bar P-\bar M-2\bar N . \tag{4}
$$

When $k_*>0$ choose $0<k<k_*$. In all the applications below
$k_*<b_0$ and $\bar M+k_*<.25$.
On the positions with $\ell\mid c$ apply the upper linear sieve
with level $X^k$ and cutoff $X^{k/2.5}$ to $c/\ell$.
This weaker roughness condition includes every required hit.
The main mass for this block before sifting is
$Y_{\rm cell}\sum_{\ell}1/(\ell-1)$ by the disjoint prime ranges.

The additional divisor $s$ of that sieve belongs in the **second**
modulus factor. The three factors are

$$
 b,\quad \max(a,\ell)s,\quad \min(a,\ell).
$$

For the original interval this is $b,as,\ell$. In Section 4 with
the changed $a$ it is $b,\ell s,a$. The prime and $s$ are uniquely
recovered from the middle factor, since the prime exceeds $X^k$.
Thus the three coefficients are independent on the block,
including the upper sieve coefficient at $s$. Conditions (2)
follow from (4) and $4(\bar M+k)<1$. All factors are coprime to
$t$ and distinct across the three groups. The upper linear sieve
constant in our units is $2/k$ since the parameter is $2.5$.
This proves an upper bound of $(2/k)\log(r/l)$ for the normalized
limsup of the hit count on this block, with multiplicity.

For a fixed rectangle let
$k_*(E)=1-2\bar P-\max(\bar A,E)-2\min(\bar A,E)$.
If $k_*(v)>0$, first take the limits for fixed blocks, let $k$
approach the block endpoint in (4), and then refine the partition.
The prime reciprocal sum and the union bound give

$$
 \liminf Z_{\rm cell}(\mathcal B_v)\ge
 \max\left(0,\ f_d-\int_{.1929}^v\frac{2\,dE}{E\,k_*(E)}\right).
 \tag{5}
$$

When the level is unavailable we use zero on that rectangle.
The positive part is taken **inside** the average over rectangles.
No distribution theorem at a vanishing exponent gap is required.

For the original $a$ put $T=(1-2\bar P-\bar A)/2$. Then
$k_*(E)=2(T-E)$ and the integral equals

$$
 \frac1T\log\frac{v(T-.1929)}{.1929(T-v)} . \tag{6}
$$

For example restrict to the first $1/100$ of each of the $a,p$
exponent ranges. Here $T=.194485$ and at $v=.194$ the cost in
(6) is below $6.12$. Together with (3), applicable on every
such rectangle, this already gives a positive result using just
one rectangle. The full grid improves the constant.

For the original family, even the most favorable $A,P$ give
$2P+A+2E\ge1$ for $E\ge.1945$. Among allocations of the three
prime moduli to three separate factors, using $b$ first, $a$
second and $\ell$ third minimizes the second test in (2).
This explains why this argument stops short of $.2$.

## 4. Integrating the rectangles and exchanging the two primes

For the variant $A\in[.190,.191)$ keep the exact set $\mathcal T$,
the $b$ range and the cutoff $b_0$. Recompute $Y$ with these new
$a$ primes. Take $d=.2279$ in (1). Now $T=1-2\bar P-2\bar A$
and $k_*(E)=T-E\ge.006$ for every $E\le.2$. The integral in (5)
is **twice** the expression in (6) with this new $T$. In particular
the largest prime of the pair $a,\ell$ now costs its exponent
only once in (2). The smaller one costs twice its exponent.

Here are details certifying the numerical lower bounds in both
families. Take $100$ equal exponent intervals on each of $a,p$.
Every rectangle has limiting mass at least $.92/100^2$ of the
total. Indeed the [mesh calculation](BAND_CORRELATION.md#5-comparing-the-main-masses)
gives limiting density proportional to

$$
 \frac{dA\,dP\,dQ\,dJ}{APQJ(1-P-Q-J)} .
$$

The omitted boundary cells have negligible main mass. If
$A_0=.201$ or $.190$, the ratio to the uniform probability density
in $A,P$, after integrating out $Q,J$, is at least

$$
 \frac{A_0}{A_0+.001}\frac{.205}{.206}\frac{.294}{.315}>.92 .
$$

In [the exact calculation](checks/test_no_band_hit.py) each positive
part in (5) is rounded down to a multiple of $10^{-8}$ before
addition. For $y>1$ put $x=(y-1)/(y+1)$. The logarithm is enclosed
by the first $n$ terms of $2\sum_{j\ge0}x^{2j+1}/(2j+1)$ and that
sum plus $2x^{2n+1}/((2n+1)(1-x^2))$. Using $12$ terms for the
lower bound and $20$ for the cost suffices. This proves the
table in Section 1 and gives for the changed family

$$
 \boxed{\liminf Z_{[.190,.191)}(\mathcal B)>.20.} \tag{7}
$$

In particular the changed family still has two prescribed prime
factors of $t-2$, but one of them lies **below** the original
fifth-root cutoff. Equation (7) cannot be used as a supply of
fifth-root survivors.

## 5. The original full band reduces to single hits

Return to $A\in[.201,.202)$. Use the [comparison with $p,q$
retained](FACTOR_CONTRAST.md#1-keeping-the-two-prescribed-primes)
only for upper bounds. It gives $w=WJ$ after summing out $p,q$,
where $J$ is the exact $jf$ test. Use $\rho=Y_W/Y\le276.5$.
For any $V\subseteq\mathcal B$ put $g(V)=\sum_{\ell\in V}1/\ell$.
The [reverse count of rough cofactors](FACTOR_CONTRAST.md#5-counting-the-recovered-part-in-the-comparison)
gives uniformly

$$
 \begin{aligned}
 [I N_V]_w &\le [I N_V]_W
            \le \rho\,\frac{.568}{b_0}g(V)+o(1),\\
 \left[I\binom{N_V}2\right]_w
 &\le\left[I\binom{N_V}2\right]_W
            \le \rho\,\frac{.568}{2b_0}g(V)^2+o(1).
 \end{aligned} \tag{8}
$$

To see the numerical factors, divide $c$ by one or two distinct
band primes. Its exponent before division is between $.594+o(1)$
and $.596+o(1)$. After either division the exponent divided by
$b_0$ exceeds two. The upper bound $.568$ for Buchstab's function
on $[2,3]$ propagates to all larger arguments by its integral
recurrence. This gives (8) on the ordinary intervals after the
reverse distribution step. For each line apply that step once
to the whole test, which is bounded by a fixed divisor power
independent of the choice of $V$.

For example, (3) and (8) give
$\liminf Z(V)>.19$ whenever $\limsup g(V)\le.0028$. This includes
all primes of the interval $(X^{.19945},X^{.2}]$.
This statement and the table concern separate sets of cofactors.
Their positive lower bounds do not imply a positive intersection.

Let
$S_1(V)=[I\mathbf1_{\{N_{\mathcal B}=1,\ N_V=1\}}]_w$.
For an early part $A'$ and its complement $V=\mathcal B\setminus A'$
we have the finite inequality

$$
 Z+S_1(V)\ \ge\ Z(A')-\left[I\binom{N_V}2\right]_w. \tag{9}
$$

Indeed among positions avoiding $A'$, those with at least two
remaining hits each contribute at least one pair. This works also
for nonsquarefree cofactors. Insert (8) and the table to obtain

| $A'$ | Upper bound on $\limsup g(V)$ | Lower bound on $\liminf(Z+S_1(V))$ |
|---|---:|---:|
| $\varnothing$ | $.03615$ | $4.79$ |
| $\mathcal B_{.1933}$ | $.03408$ | $.92$ |
| $\mathcal B_{.1934}$ | $.03356$ | $.24$ |

For the first line the explicit comparison is
$6.194-276.5(.568)(.03615)^2/(2b_0)>4.79$.
Thus **a bound $\limsup S_1(\mathcal B)\le4.76$ suffices for
$\liminf Z>.03$**. Alternatively, only single hits above
$X^{.1933}$ need be bounded if their upper constant is at most $.9$.
In each case the single hit is unique in the entire band.

For the signed comparison write
$\Delta(H)=[H]_w-[H]_W/\rho$ as before. By (8) the normalized
comparison mean of $I\mathbf1_{N_{\mathcal B}\ge1}$ is below $.28$
in the limit. Consequently a one-sided upper bound of $5.91$
on the limsup of its contrast would suffice for $\liminf Z>.004$.
Alternatively one can work with an upper bound on the relative
frequency of the exact $jf$ factorization on these positions.
For $H=I\mathbf1_{N_{\mathcal B}\ge1}$ even the one-sided estimate

$$
 [JH]_W\le\frac{22}{\rho}[H]_W+o(1)
$$

would imply $\liminf Z>6.194-22\cdot.28=.034$ directly by (3)
and (8). This allows a factor of $22$ over the comparison prediction.
Neither this estimate nor the contrast bound is established here.

### How absence enters the previous signed bound

In the [large-prime estimate](FACTOR_CONTRAST.md#6-the-signed-correlation)
one can retain the zero-hit indicator pointwise,

$$
 N_{\mathcal B}+\mathbf1_{N_{\mathcal B}=0}
              \le1+\binom{N_{\mathcal B}}2 .
$$

Indeed the two sides agree for zero, one or two hits. In the
notation there replace the recovered term $R$ in the inequality
$R\le Q+E$ by $R+.991 I\mathbf1_{N_{\mathcal B}=0}$.
This stronger inequality follows from the display and
$I_\ell\le I\le U$. Use the extra term **only on the exact side**,
leaving the bound $R\le G+e$ unchanged. More explicitly
$H+.991 I\mathbf1_{N_{\mathcal B}=0}-Q\le G-R+E+2e$
and the right side is nonnegative. It follows that

$$
 \boxed{\limsup\left(\sum_{\ell\in\mathcal B}|C_\ell|+.991 Z\right)
 \le26.9128139697.} \tag{10}
$$

In particular the remaining gain in this inequality is proportional
to the full no-hit count. Substituting a shorter-interval count for
$Z$ would reverse the needed inequality.

## 6. A short signed estimate sufficient for the full band

Here is a different remaining estimate, using the original
$p,q,j,f$ in **every term**. It requires no sieve divisor as large
as $X^{.42}$. For a block of band primes of upper exponent $r$,
replace (4) by

$$
 k=.406-2r,\qquad .006\le k\le.0202.
$$

Use the same upper sieve on $c/\ell$ with this fixed block level
and parameter $2.5$. Let $\lambda_r^+(s)$ be its upper remainder
coefficients, extended by zero off the odd squarefree sieve
support. Define the signed error for this fixed partition by

$$
 \mathcal E_X=\frac{L}{\mathfrak S Y}
 \sum_{\text{blocks}}\ \sum_{\ell\text{ in block}}\ \sum_s
 \lambda_r^+(s)\sum_{a,b}\left(
   \#\{t\in\mathcal T:t\equiv2\bmod ab\ell s\}
              -\frac{|\mathcal T|}{\varphi(ab\ell s)}
 \right).
$$

No estimate on the sum of absolute values is needed. The limiting
upper main term as the partition is refined and precision improved is

$$
 \int_{.1929}^{.2}\frac{2\,dE}{E(.406-2E)}
 =\frac{2}{.406}\log\frac{.2(.406-.3858)}{.1929(.406-.4)}
 <6.159 .
$$

Choose a sufficiently fine **fixed** partition and sufficiently
small **fixed** upper-sieve precision so that the upper main term
has limsup below $6.16$. The union bound and (3) imply

$$
 \boxed{\limsup\mathcal E_X\le.03
      \quad\Longrightarrow\quad\liminf Z>.004.} \tag{11}
$$

This is a sufficient condition. It is not an application of
Pascadi beyond its range. Here $Q_1=B<P$ and
$2P+5(A+k)+2E<2$, but the middle test in (2) only gives
$2P+A+k+2E\le1.020$.

A smaller extension of that middle test suffices if all that
is needed is positivity. Restrict $A,P$ to their first $1/100$
intervals as in Section 3, renormalize by their main mass and use
$d=.2189$ and $k=.4059-2r$. Now $d<.625-.20501-.20101$,
the difference of the limiting main terms exceeds $.046$,
and $2P+A+k+2E\le1.01693$. A signed error at most $.04$ in
these local units for sufficiently fine fixed parameters would
therefore suffice. The unresolved analytic problem is the
one-sided distribution estimate on these products of moduli.

## 7. Verification

[NoBandHit.lean](BitstringSieve/NoBandHit.lean) contains the
following finite proofs.

* `hits`, `noneIn` and `singleIn` specify the events.
  `none_iff`, `union_bound`, `sieve_point`, `sieve_sum`, `split`,
  `single_reduction` and `release` give the counting and sign
  inequalities, allowing arbitrary nonnegative position weights.
* `lower_room`, `upper_room`, `original_room`, `top_obstruction`,
  `exchanged_room` and `proposed_level` give the exponent tests.
* `integral_kernel`, `log_minor`, `rough_lower`, `first_cell`,
  `first_gain`, `full_cost` and `single_bounds` check the partial
  fractions, logarithms and finite comparisons. The first rectangle
  alone certifies the numerical margin for a positive bound through
  $X^{.194}$ once the analytic inputs are supplied.
* `signed_target` and `single_target` prove the transfers with
  their remaining assumptions explicit.

[The independent checks](checks/test_no_band_hit.py) calculate the
grid in rational arithmetic and test the finite inequalities on
all partitions of a small prime set. They also verify the
following exact positions at $X=10^{20}$ with $a=10501$, $b=11617$,
including all mesh conditions and primality tests.

| $p$ | $q$ | $j$ | $f$ | $c$ | Band hits |
|---:|---:|---:|---:|---:|---|
| 12601 | 39983 | 152077 | 777173 | 488131665473 | none |
| 12601 | 41189 | 102679 | 1100381 | 480713507177 | 9907 |
| 12671 | 58043 | 148781 | 478871 | 429538508753 | 7433, 8161 |

The samples illustrate the three cases in (9). They give no
asymptotic information. The sieve, distribution, limiting
counts and integrals are paper arguments. Run `lake build` and
`python3 -B checks/test_no_band_hit.py` here.
