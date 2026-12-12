# The linear term for mixed pairs at gap two

Write $P=p_N$, $X=P^2$, $L=\log X$, and $E_N$ for the cumulative
full-depth twin expectation
$\sum_{n<N}(p_{n+1}^2-p_n^2)\rho_2(p_n)$, with the convention $p_0=1$
and $\rho_2(y)=\prod_{\ell\le y,\,\ell\ {\rm prime}}(1-\min(2,\ell-1)/\ell)$.
Use the window of the larger member,
$p_n^2\le a+2<p_{n+1}^2$, starting at $p_n=5$ as in the experiments.
Let $\alpha=1-\delta$. Consider either orientation separately.

* **CP** counts a composite $c=a$ with $P^-(c)>p_n^\alpha$ and prime $b=c+2$.
* **PC** counts a composite $c=a+2$ with $P^-(c)>p_n^\alpha$ and prime $b=c-2$.

$P^-$ denotes the least prime factor. Call the count in one orientation
$M_N(\alpha)$. A **trial** is a start satisfying the composite-side
conditions, before testing $b$. Write $\mathcal T$ for this set of starts.
For $n\ge3$ a prime partner automatically survives the sieve through $p_n$.

The [short prime shifts study](SHORT_SHIFTS.md) returns to these
same trials. It evaluates a shorter signed average over gaps and
gives a within-window covariance test for the fixed-gap slope.

## What is established

1. **Fixed gap, unconditional Lean proof.** For either orientation, uniformly
   for $1/2\le\alpha\le\beta\le1$ and $\log P\ge20$,

   $$
   0\le \frac{M_N(\alpha)-M_N(\beta)}{E_N}
   \le C\left(\beta-\alpha+\frac1{\log P}\right).
   $$

   In particular $M_N(1)=0$. This controls every interval of sieve depths.
   The proof does not use the distribution input from [the quadratic study](QUADRATIC.md).

2. **Fixed gap, analytic bound with a smaller constant.** Write
   $\lambda(\alpha)=\log((2-\alpha)/\alpha)$. Define

   $$
   Z=\mathfrak S\,\lambda(\alpha)\frac X{L^2},\qquad
   \mathfrak S=2\prod_{\ell>2\ {\rm prime}}\left(1-\frac1{(\ell-1)^2}\right).
   $$

   The argument below gives $M_N(\alpha)\le(4+o(1))Z$. Its more
   informative conclusion is an asymptotic for a signed divisor sum and
   an exact description of the remainder at gap two.

3. **Averaged gaps.** Keeping the composite member fixed and varying
   the gap in a short progression congruent to two modulo a growing
   primorial gives mean $(1+o(1))Z$. This proves the predicted coefficient
   in an average that preserves every fixed small-prime condition eventually.

For items 2–3 and the short divisor asymptotic below, the range is
$L^{-A}\le\delta\le1/10$ for any fixed $A>0$, as $X\to\infty$.
These are mathematical arguments outside Lean. No positive lower bound
for $M_N$ at the single gap two follows from this analysis.

By the twin density product and Mertens' theorem,
$E_N\sim4e^{-2\gamma}\mathfrak S X/L^2$. Indeed,
$\rho_2(p_n)\sim e^{-2\gamma}\mathfrak S/(\log p_n)^2$.
On the windows above $X/L^B$ the logarithms are uniformly
$(1+o(1))L/2$ by Bertrand's postulate. The omitted length is
$O(X/L^B)$, negligible for $B>2$. Hence

$$
\frac Z{E_N}\sim\frac{e^{2\gamma}}4\lambda(\alpha),\qquad
\lambda(1-\delta)=2\delta+\tfrac23\delta^3+O(\delta^5).
$$

For $\delta\to0$ the prediction for $M_N/(\delta E_N)$ per orientation is $e^{2\gamma}/2=1.586109479\ldots$.
The two orientations together would have slope $e^{2\gamma}$.
This normalization never divides by the observed number of twin primes.

## A finite identity and the precise cancellation question

Our default is $D=\lfloor X^{2/5}\rfloor$. For any positive integer $D$ define

$$
w_D(b)=\sum_{\substack{d\mid b\\d\le D}}\mu(d)\frac{\log(b/d)}{\log b},
\qquad
t_D(b)=\sum_{\substack{d\mid b\\D<d<b}}\mu(d)\frac{\log(b/d)}{\log b}.
$$

Write $S_D,T_D$ for the sums of these weights over $\mathcal T$, and
$Q$ for the sum of $1/k$ over trials with $b=r^k$, prime $r$ and $k\ge2$.
Möbius inversion gives the exact identity

$$
\boxed{M_N(\alpha)=S_D+T_D-Q.}
$$

Indeed $w_D(b)+t_D(b)=\Lambda(b)/\log b$ for $b>1$ and the omitted
divisor $d=b$ has zero weight. For prime $b$ the tail vanishes identically.
The map from trial to partner is injective. Since $r<P$ and
$k\le2\log P/\log2$, the elementary prime-counting bound gives $0\le Q\le20P$.

Sections 2–4 below give $S_D=(1+o(1))Z$ for the indicated choice of $D$.
Thus for either sign at the actual gap two,

$$
 M_N(\alpha)\sim Z\quad\Longleftrightarrow\quad T_D=o(Z).
$$

In particular for $\delta\to0$ in the stated range, the linear coefficient
is correct exactly when $T_D/(\delta E_N)\to0$. For fixed $\alpha$ the
normalization is $Z$, with the full logarithmic factor $\lambda(\alpha)$.
The cancellation condition involves only **proper divisors of composite
partners**. Its terms have both signs. A bound for the sum of their
absolute values would lose the cancellation we need.

The [cancellation study](CANCELLATION.md) replaces this tail by a sum
over squarefree composite partners with large prime factors. It proves
that a suitable signed weight cancels on the discarded small-factor
set and specifies which remaining products can have negative weight.

### Lean status

All names below are in `BitstringSieve.Mixed`.

* [Mixed.lean](BitstringSieve/Mixed.lean) defines the trial and pair
  sets and identifies the first eliminating prime for a change of depth.
* [MixedBands.lean](BitstringSieve/MixedBands.lean) and
  [MixedLinear.lean](BitstringSieve/MixedLinear.lean) prove
  `increment_bound` and `linear_bound` unconditionally with an explicit
  but impractically large $C$.
* [MixedDivisors.lean](BitstringSieve/MixedDivisors.lean) proves
  `mixed_identity`, `tailSum_composite` and `limit_iff_tail`.
* [MixedSlope.lean](BitstringSieve/MixedSlope.lean) proves
  $Q\le20P$ and `slope_iff_tail`. The latter assumes the short-sum
  limit and $\delta\log^2 P\to\infty$ and proves the equivalence on the
  linear scale. The statement covers $\delta=1/\log P$, for example.
  The asymptotic for $E_N$ above and the bound on $Q$ give
  $Q=o(\delta E_N)$ even for thinner logarithmic widths. The Lean denominator includes the finitely
  many initial expectations. The numerical denominator starts at $5^2$.
* [MixedLoss.lean](BitstringSieve/MixedLoss.lean) proves `lost_bounds`
  and `lost_remainder`, the finite link to the original sieve in Section 7.

## 1. Why each interval of exponents costs at most linearly

A start counted at $\alpha$ and lost at $\beta$ has a prime
$q=P^-(c)$ satisfying $p_n^\alpha<q\le p_n^\beta$. The prime partner
is greater than $p_n$. Thus both members survive every sieve prime below $q$.

Count last members below $Y^2$, starting with $Y=P$, and halve $Y$
until $Y^2\le P$. On the portion with $4p_n\ge Y$ we have

$$
Y^\alpha/4<q\le Y^\beta,\qquad q<Y.
$$

Partition this interval starting at $\lfloor Y^\alpha/4\rfloor+1$ into
$O(1+(\beta-\alpha)\log P)$ bands $[B,2B)$. For $Y^2>P$ the largest
prime $R\le Y^\alpha/4$ has $\log R\gg\log P$. In a fixed orientation
$q$ specifies one residue class for $a$ modulo $q$. The
[class estimate](BitstringSieve/ClassSieve.lean) bounds the count there
by $O(Y^2\rho_2(R)/q)$ because $Y^2/q\ge R$. The weighted density
comparison gives $\rho_2(R)\ll\rho_2(P)$, and each band contains
$O(B/\log P)$ primes. This is the first-order saving.

The remaining starts have $4p_n<Y$ and therefore
$p_{n+1}\le\lfloor Y/2\rfloor$. The sum of the squares of the successive
endpoints is at most $2P^2$. The final segment contributes at most $P$,
absorbed by the [initial estimate](BitstringSieve/Quadratic.lean).
Divide by $E_N\ge(P^2-1)\rho_2(P)$ to obtain item 1.

## 2. Counting the trials

Fix $A$ as above. Whenever an error $O_K(X/L^K)$ is requested, take $K$
as large as needed compared with $A$. First omit $c<Y=X/L^B$ for
sufficiently large fixed $B$. Even for the divisor sums this costs
$O(YL)$, since $|w_D(b)|+|t_D(b)|\le\tau(b)$ and $b=c\pm2$.

In the rest, $p_n\gg\sqrt c$ by Bertrand's postulate. Consequently
$P^-(c)\gg c^{0.45}$ and three prime factors are impossible for large $X$.
Write $c=pq$ with primes $p\le q$, allowing equality. Both factors lie
between $X^{0.43}$ and $X^{0.57}$. The prime number theorem with arbitrary
logarithmic saving gives
$p_n=\sqrt c(1+O_J(L^{-2J}))$ for every fixed $J$. Indeed $p_n$ is
the last prime up to $\sqrt{a+2}$, and the final relative interval
of length $L^{-2J}$ contains a prime. The offset of at most two is harmless.

Use a geometric grid with ratio $1+\eta$, where $\eta=L^{-J}$. Take
the rectangles wholly inside

$$
Y\le uv<X,\qquad u\le v,\qquad u>(uv)^{\alpha/2}.
$$

The discrepancy between these rectangles and the actual prime pairs
lies in a bounded number of layers of boundary cells. To see the cost, put
$t=uv$ and $s=\log u/\log t$. The area element is $\log t\,dt\,ds$.
The two product boundaries have thickness $O(\eta)$ in $\log t$ and
the two slope boundaries have thickness $O(\eta/L)$ in $s$. Thus their
cells have area $O(\eta XL)$ in total. Each cell has both side lengths
tending to infinity, so this also bounds the number of integer pairs.
This argument includes $p=q$ and the shift of the upper endpoint for CP.

Each product of two primes occurs at most twice even without ordering.
For the weighted error use Cauchy–Schwarz and
$\sum_{b\le2X}\tau(b)^2\le\sum_{b\le2X}\tau_4(b)\ll XL^3$,
where $\tau_4$ counts ordered factorizations into four factors.
Choosing $B,J$ sufficiently large makes the total discarded error
$O_K(X/L^K)$.

There are only polynomially many cells in $L$. In each retained cell the
prime number theorem in the two coordinates replaces the count by
the integral of $du\,dv/(\log u\log v)$, with any desired logarithmic
saving after summation. The same change of variables gives

$$
|\mathcal T|=\int_Y^X\frac{dt}{\log t}
 \int_{\alpha/2}^{1/2}\frac{ds}{s(1-s)}+O_K(X/L^K)
 \sim\lambda(\alpha)\frac X L,\qquad
 R:=\sum_{a\in\mathcal T}\frac1{\log b}\sim\lambda(\alpha)\frac X{L^2}.
$$

For the second estimate, $\log b=L+O_B(\log L)$ throughout the retained
range. More generally, for $W\le L^C$ with fixed $C$, the trials in
each reduced class of $c\bmod W$ number
$|\mathcal T|/\varphi(W)+O_{K,C}(X/L^K)$. Apply
[Siegel–Walfisz in each coordinate](https://kskedlaya.org/ant/chapter-11.html)
and sum over the $\varphi(W)$ pairs of units with the prescribed product.
All prime factors in the retained cells exceed $W$.

## 3. Divisibility of the partner in a rectangle

Let $U\le p<2U$, $V\le q<2V$ contain the respective intervals in one
cell. Let $F$ be the number of prime pairs in the cell and $F(d)$ the
number with $d\mid pq\pm2$, using one fixed sign. For odd $d$ put
$r(d)=F(d)-F/\varphi(d)$. For every $K$ there is $C_K$ such that

$$
\sum_{\substack{d\le D_0\\d\ {\rm odd}}}3^{\omega(d)}|r(d)|
 \ll_K X/L^K,\qquad D_0\le \sqrt X/L^{C_K}.
$$

Here $\omega$ counts distinct prime factors. The following proof uses
the [multiplicative large sieve as in the proof of Theorem 18.3](https://kskedlaya.org/ant/chap-bombieri2.html).

First omit the weight. Apply character orthogonality to
$pq\equiv\mp2\bmod d$. Replace every character by its inducing primitive
character, including the principal character of conductor one.
Normalized by $\varphi(d)$, the total error per $d$ is at most the
number of pairs with $(pq,d)>1$. Summed over $d$, this is

$$
 \ll X\sum_{\substack{\ell\ge X^{0.43}\\\ell\ {\rm prime}}}
          \frac1\ell\sum_{\substack{d\le D_0\\\ell\mid d}}\frac1d
 \ll XL X^{-0.43}.
$$

Indeed $F$ counts products of size $O(X)$ with bounded multiplicity.
The conductor-one term now gives $F/\varphi(d)$. For each conductor $r>1$
the sum of the weights $1/\varphi(d)$ over its multiples is
$\ll L^2/\varphi(r)$ by $\varphi(rs)\ge\varphi(r)\varphi(s)$ and
$\sum_{s\le X}1/\varphi(s)\ll L^2$.

For $r\le L^M$ use Siegel–Walfisz for the prime character sums with
arbitrary logarithmic saving. For $R_0<r\le2R_0$ above this range,
Cauchy–Schwarz and the multiplicative large sieve on the two intervals
give, before the factor $O(L^2)$,

$$
 \sum_{R_0<r\le 2R_0}\frac1{\varphi(r)}
 \sum_{\chi\bmod r}^{*}\left|\sum_p\chi(p)\sum_q\chi(q)\right|
 \ll \frac{\sqrt{UV(U+R_0^2)(V+R_0^2)}}{R_0}
 \ll \frac X{R_0}+\sqrt X(\sqrt U+\sqrt V+R_0).
$$

The star restricts to primitive characters. Since $UV\ll X$ and
$U,V\le X^{0.57}$, the dyadic sum suffices on taking $M,C_K$ large.
Finally $|r(d)|\ll X/\varphi(d)$ by the same product multiplicity bound.
Cauchy–Schwarz with $\sum_{d\le D_0}9^{\omega(d)}/\varphi(d)\ll L^{O(1)}$
restores the weight, starting with a larger saving in the unweighted
estimate. The last bound follows by multiplying the Euler factors
$1+O(1/\ell)$ over primes $\ell\le D_0$.

## 4. The short sum and its finite cutoff effect

Put

$$
 A_D=\sum_{\substack{d\le D\\d\ {\rm odd}}}\frac{\mu(d)}{\varphi(d)},
 \qquad B_D=-\sum_{\substack{d\le D\\d\ {\rm odd}}}
                  \frac{\mu(d)\log d}{\varphi(d)}.
$$

For $D=\lfloor X^{2/5}\rfloor$, Section 3 gives

$$
 S_D=A_D|\mathcal T|+B_D R+O_K(X/L^K).
$$

Indeed $b$ is odd in every retained cell. Freeze $\log b$ at one
value in each cell. Its variation is $O(\eta)$, so the resulting
error in $w_D(b)$ is $O(\eta\tau(b))$. Summing first over $d$,
replace $F(d)$ by $F/\varphi(d)$ at the cost in Section 3. Recover
the varying $1/\log b$ in the main term, using $|B_D|\ll L^3$.
The discarded cells and initial range are negligible by Section 2,
allowing extra powers of $L$ in all choices to cover the number of cells
and the bounds for $A_D,B_D$.

Here $A_D=O_K(L^{-K})$ and $B_D=\mathfrak S+O_K(L^{-K})$ for all $K$.
To verify the signs and the factor of two, factor the Dirichlet series

$$
 \prod_{\ell>2}\left(1-\frac{\ell^{-s}}{\ell-1}\right)
   =\frac{H(s)}{\zeta(1+s)},\qquad H(0)=\mathfrak S.
$$

The products over $\ell$ run over primes. The factor at two in $H$ is
$(1-2^{-1-s})^{-1}$. At an odd prime the ratio of the two linear
factors differs from one by $O(\ell^{-2-\Re s})$ near zero. Thus
the Dirichlet coefficients of $H$ are absolutely summable even with
a small positive power weight. Convolve these coefficients with
$\mu(n)/n$. The [classical bound for the Mertens function](https://webpages.charlotte.edu/aroy15/image/krr-class.pdf#page=1)
and partial summation give arbitrary logarithmic saving in truncating
the series for $1/\zeta(1+s)$ and its first derivative at zero.
Split the $H$ factor at $\sqrt D$ to obtain the same saving for the
product. Its value at zero is zero and its derivative is $\mathfrak S$.

Consequently $S_D=\mathfrak S R+O_K(X/L^K)\sim Z$. In fact, for
each desired $K$, the proof works uniformly for
$X^{2/5}\le D\le\sqrt X/L^{C'_K}$ with a suitable fixed $C'_K$.
Subtracting the endpoint estimates proves cancellation throughout this
part of the signed divisor sum. The remaining range reaches all the
way up to $b$.

For computation, keep the exact finite coefficients and define

$$
 \Delta_D=(\mathfrak S-B_D)R-A_D|\mathcal T|,\qquad
 \varepsilon_D=S_D-A_D|\mathcal T|-B_D R.
$$

Then the following decomposition is exact.

$$
 M_N(\alpha)-\mathfrak S R
   = \varepsilon_D+(T_D-\Delta_D)-Q.
$$

$\Delta_D$ uses only the trials and their partner sizes, with no
primality test on $b$. It measures how far the main term of the
truncated divisor sum lies below $\mathfrak S R$. Both $\Delta_D$ and
$\varepsilon_D$ are $O_K(X/L^K)$ asymptotically at the default cutoff.
They can differ substantially at practical endpoints. The table below
compares the observed tail with this cutoff effect.

## 5. Upper bound with constant four

Choose $0<\epsilon<1/8$, $z=X^{1/4-\epsilon}$ and $D_0=z^2$.
In each rectangle sieve $b$ by the odd primes up to $z$. Every prime
partner in the retained range survives. On squarefree odd moduli the
local density is $g(d)=1/\varphi(d)$. By
[Selberg's upper bound sieve, Ford, Theorem 4.1](https://ford126.web.illinois.edu/sieve2023.pdf#page=45),
the count is at most $F/J(z)$ plus the weighted error of Section 3, with

$$
 J(z)=\sum_{\substack{d\le z\\d\ {\rm odd}}}
         \mu^2(d)\prod_{\ell\mid d}\frac1{\ell-2}
 \sim \frac{\log z}{\mathfrak S}.
$$

Indeed the Dirichlet series of the summand factors as $\zeta(1+s)$
times a product absolutely convergent near zero with value
$\frac12\prod_{\ell>2}(1-1/\ell)(1+1/(\ell-2))=1/\mathfrak S$ there.
Convolution with the harmonic series gives the displayed estimate.
Summing the rectangles gives
$M_N(\alpha)\le((1/4-\epsilon)^{-1}+o(1))Z$.
Take a uniform upper limit first, then let $\epsilon$ decrease to zero.

The proof also works on **any strip** $0.9\le\alpha<\beta\le1$ with
$\beta-\alpha\ge L^{-A}$. Replace $s\le1/2$ in Section 2 by
$s\le\beta/2$ and use the moving upper cutoff as well as the lower one.
This replaces $\lambda(\alpha)$ by $\lambda(\alpha)-\lambda(\beta)$.
It gives an upper bound proportional to the strip width even below
the $1/\log P$ error scale in the Lean theorem.

## 6. The coefficient on average over nearby gaps

Let $W$ be the largest primorial at most $L$, ending at the prime $w$.
Put $m=\lfloor X^{1/4}/W\rfloor$ and $H=mW$. For $1\le j\le m$ let
$M_j$ count trials whose shifted partner is prime. Use $b+jW$ for CP
and $b-jW$ for PC. The positive gap is $2+jW$ in both orientations.
Then

$$
 \frac1m\sum_{j=1}^m M_j\sim Z.
$$

This holds also if we require both members to stay in the original
prime-square window. At most $O(P(H+2))=o(Z)$ starts per shift are
near enough to a boundary to matter. The same argument permits assigning
the window afresh by the larger member.

To prove this, discard $c<Y$ as before. If $(b,W)>1$ no shifted
partner can be prime in the retained range. Otherwise let
$\pi(u;W,r)$ count primes through $u$ congruent to $r\bmod W$, and set

$$
 D_r(u)=\pi(u;W,r)-\pi(u-H;W,r)
         -\frac1{\varphi(W)}\int_{u-H}^u\frac{dt}{\log t}.
$$

Use the mean square estimate for primes in short progressions in
[Harm, Corollary 2.12 and the remark following Corollary 2.13](https://arxiv.org/pdf/2507.15334#page=8).
For $Y/4\le T\le 2X$ and every fixed $K$ it gives

$$
 \sum_{r\bmod W}^{*}\int_T^{2T}|D_r(u)|^2\,du\ll_K H^2T/L^K,
$$

where the star denotes reduced classes. Here $W\le L$ is within the
polylogarithmic range. The zero-density exponent $7/3$ cited there
allows $H\ge T^{1/7+\epsilon}$ for small fixed $\epsilon>0$, which
holds since $H\sim X^{1/4}$, and $H<T$ throughout.

Take $r=b\bmod W$, $u=b+H$ for CP and $u=b-1$ for PC. In both cases
the difference of the two prime counts tests exactly the $m$ shifts.
The estimate transfers to integer $u$ by integration on $[u,u+1)$,
where the counts are constant and the integral term varies by $O(1)$.
Each trial gives a distinct $u$. Summing over dyadic intervals and
applying Cauchy–Schwarz bounds the total error after division by $m$
by $O_K(WX/L^{K/2}+X/m)$. This is $o(Z)$ for sufficiently large $K$.

Each eligible trial therefore contributes a main term
$(1+O_B(\log L/L))W/(\varphi(W)L)$ to the mean. Section 2 counts
eligible trials. Of the unit classes of $c$ modulo an odd prime
$\ell\mid W$, exactly one is forbidden by $c\pm2\equiv0\bmod\ell$.
At two there is no further restriction. The net multiplier is

$$
 \frac W{\varphi(W)}
 \prod_{2<\ell\le w}\frac{\ell-2}{\ell-1}
 =2\prod_{2<\ell\le w}\left(1-\frac1{(\ell-1)^2}\right)
 \longrightarrow\mathfrak S.
$$

Multiplying by $|\mathcal T|/L$ proves the assertion. This argument
also applies to the strips of Section 5. Every fixed prime eventually
sees exactly the gap-two residues, but the average gives no estimate
for the individual shift $j=0$.

## 7. What this would imply for the original sieve

Let $U_N(\alpha)$ count starts in the experimental windows that survive
through $p_n^\alpha$ on both sides and are lost by $p_n$. For each
start, either exactly one member is composite or both are. The prime
partner always survives. Hence

$$
 0\le U_N-M_N^{CP}-M_N^{PC}\le CC_N(\alpha,\alpha).
$$

The upper bound allows the extra initial windows in the Lean definition
of $CC_N$. The [finite partition](BitstringSieve/MixedLoss.lean) is
unconditional. Applying the [quadratic estimate](QUADRATIC.md) to
the remainder uses its distribution input. It gives

$$
 \frac{U_N-M_N^{CP}-M_N^{PC}}{\delta E_N}
 \ll \delta+\frac2{\log P}+\frac1{\delta\log^2 P}.
$$

Thus, if $\delta\to0$ and $\delta\log^2 P\to\infty$, the remainder
vanishes on the linear scale. Combining this with Sections 2–4 gives

$$
 \frac{U_N}{\delta E_N}\to e^{2\gamma}
 \quad\Longleftrightarrow\quad
 \frac{T_D^{CP}+T_D^{PC}}{\delta E_N}\to0.
$$

For total loss it is enough to control the **sum** of the two signed
tails. They need not be estimated separately. This equivalence concerns
the loss between two depths and assumes no asymptotic for the surviving
prime pairs.

## 8. Numerical checks at gap two

All entries use $\alpha=0.99$ and $D=\lfloor X^{2/5}\rfloor$.
The four rightmost columns divide the indicated quantity by
$(1-\alpha)E$, where the numerical $E$ starts at $5^2$.
Compare the signed tail with the finite cutoff effect from Section 4.

| $P$ | Side | $M$ | $M/(\delta E)$ | $T_D/(\delta E)$ | $\Delta_D/(\delta E)$ | $(T_D-\Delta_D)/(\delta E)$ |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 1009 | CP | 194 | 1.86460 | 0.12187 | 0.09488 | 0.02699 |
| 1009 | PC | 221 | 2.12411 | -0.11393 | 0.09479 | -0.20873 |
| 3163 | CP | 1,179 | 1.60178 | 0.09564 | 0.09895 | -0.00331 |
| 3163 | PC | 1,251 | 1.69960 | 0.03487 | 0.09893 | -0.06407 |
| 9973 | CP | 8,803 | 1.59800 | 0.03402 | 0.04333 | -0.00931 |
| 9973 | PC | 9,056 | 1.64393 | 0.06059 | 0.04333 | 0.01726 |
| 31607 | CP | 68,326 | 1.58580 | -0.00400 | 0.00490 | -0.00890 |
| 31607 | PC | 68,770 | 1.59610 | 0.01160 | 0.00490 | 0.00670 |
| 100003 | CP | 547,246 | 1.58441 | 0.03942 | 0.04079 | -0.00137 |
| 100003 | PC | 548,337 | 1.58757 | 0.04265 | 0.04079 | 0.00186 |

At $P=100003$ the upper endpoint is $10\,000\,600\,009$ (excluded),
$E=34\,539\,484.4884\ldots$ and $D=10000$. At $\alpha=0.99$ the two
mixed slopes sum to $3.171973$, close to $e^{2\gamma}=3.172219\ldots$.
The short sums alone give $1.54504$ and $1.54492$. The finite cutoff
effect predicts a shift of $0.04079$ for each side using only the trial
set. Across [all eight exponents at this endpoint](checks/mixed.csv)
the absolute centered tail divided by $\delta E$ stays below $0.0021$
on both sides. The smaller endpoints show why a single close match
cannot establish convergence.

As a check, hold $P=9973$ and $\alpha=0.90$ fixed and vary only $D$.
The counts stay at $86\,335$ CP and $86\,836$ PC. All entries after
the cutoff are again divided by $\delta E$.

| $D$ | CP tail | PC tail | CP cutoff effect | PC cutoff effect | CP centered | PC centered |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 252 | 0.15189 | 0.15438 | 0.15467 | 0.15467 | -0.00278 | -0.00029 |
| 631 | 0.12320 | 0.12497 | 0.12421 | 0.12421 | -0.00101 | 0.00076 |
| 1581 | 0.04097 | 0.04117 | 0.04241 | 0.04241 | -0.00144 | -0.00125 |
| 3979 | 0.00047 | 0.00344 | 0.00375 | 0.00375 | -0.00327 | -0.00031 |
| 9973 | 0.03511 | 0.03601 | 0.03721 | 0.03721 | -0.00209 | -0.00119 |

The uncentered tails drop sharply and then rise as the cutoff increases.
The change is largely accounted for by $A_D,B_D$. This is a finite
diagnostic. The argument in Section 4 does not extend to $D=\sqrt X$.

### Reproduce

[The program](checks/mixed.py) uses integer comparisons for the
cutoffs and sieves odd numbers in blocks. It accumulates the count,
$S_D$, $Q$ and $R$ directly. At large endpoints it obtains $T_D$
by subtraction. For the numerical $\Delta_D$ it approximates
$\mathfrak S$ by the product through one million. The omitted factors
change the result by less than $1.1\times10^{-6}$ in relative terms
for the product, by comparison with the telescoping product over
all integers above that cutoff.

[The tests](checks/test_mixed.py) enumerate the large proper divisors
independently for $P=47$, compare the two mixed counts with the earlier
joint histogram, and check $A_D,B_D$ by counting reduced residues.
All 80 mixed counts across the five endpoints and eight exponents also
matched the diagonal of the [quadratic experiment](checks/quadratic.py).

From the Lean directory, with Python and NumPy,

```sh
python -B -m unittest discover -s checks -p "test_*.py"
python -B checks/mixed.py 100003
python -B checks/quadratic.py 1009 3163 9973 31607 100003 --grid
lake build
```

Run the mixed program once per endpoint to reproduce the whole table.
Its optional `--D` argument changes the divisor cutoff.
