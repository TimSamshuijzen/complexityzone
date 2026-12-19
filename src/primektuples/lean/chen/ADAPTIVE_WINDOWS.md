# Real frequency bands and shorter gap averages

[SignedBands](MeanSquare/SignedBands.lean) proves `real_band_adaptive`.
There is a single lower endpoint $H_0(x)$ such that for every sufficiently
large $x$ and simultaneously for all $H_0(x)\le H\le x$, the real-part
estimate `RealBandBound` holds. For **each fixed** nonnegative integer $A$,

$$
\lim_{x\to\infty}\frac{H_0(x)(\log x)^A}{x}=0.
$$

[Adaptive](MeanSquare/Adaptive.lean) proves the limit and carries
the estimate to the actual count $P_x(h)$ of primes $p\le x$ for which
$p+h$ is prime. Writing $S(h)=\mathfrak S(\{0,h\})$ and
$E_H=\{h:1\le h\le H,\ 2\mid h\}$, the uniform conclusion is

$$
\frac1{|E_H|}\sum_{h\in E_H}
 \left(\frac{P_x(h)(\log x)^2}{x S(h)}-1\right)^2
 \ll \left(\frac{\log\log x}{\log x}\right)^2.
$$

This includes $H=H_0(x)$ itself. The absolute mean square over all
positive gaps also tends to zero. The variable endpoint is defined by
finite data from a single prime weight. The proof gives no fixed
$\delta>0$ with $H_0(x)\le x^{1-\delta}$ and does not settle any
prescribed gap.

The previous [fixed-power results](SHORT_WINDOWS.md) already allow a
diagonal argument choosing an exponent that grows sufficiently slowly.
That argument needs the unknown thresholds for successive exponents.
Here the two length formulas below use no such thresholds. Their
definitions involve exact real inequalities. No practical numerical
onset or algorithm for deciding equality of real expressions is claimed.

The [subsequent separation argument](POWER_WINDOWS.md) improves
the progression-based width from $k^7$ to $k^{43}$ and proves a
further sufficient cutoff using root-mean-square prefix errors.
It also isolates the short-interval estimate needed for a fixed
power range. The original definition of $H_0$ is unchanged.

## 1. Two ways to determine the length

Put $N=2x$, $M=N+1$, $L=(\log N)^2$, $w(n)=1_{\mathbb P}(n)\log n$,
and $g=w-F_L$, with $F_L$ the [model](MEAN_SQUARE.md) of radius
$\lfloor L^{16}\rfloor$. For a real function $f$ write
$\widehat f_n(\alpha)=\sum_{m=1}^n f(m)e^{2\pi i m\alpha}$.
All frequency indices below are taken modulo $M$.

**Local Fourier test.** Let $W(x)$ be the largest integer $0\le J\le x$
for which every starting index $j$ satisfies

$$
\sum_{t=0}^{J-1}|\widehat g_N((j+t)/M)|^2 \le x^2/L^4.
$$

The zero width always qualifies. Eventually $W(x)>0$. For $J>0$ write

$$
h_x(J)=1+\left\lfloor \frac{M}{16J}\right\rfloor,\qquad
H_0(x)=h_x(W(x)).
$$

[QuietWidth](MeanSquare/QuietWidth.lean) calls these `firstLength` and
`shortStart`. When $J=0$ the Lean definition returns 1 by the convention
for natural division by zero. All range claims use positive widths.
The rounding is exact. For $H,J>0$ the condition
$h_x(J)\le H$ is equivalent to $1+\lfloor M/(16H)\rfloor\le J$.
The test uses the transform of $w-F_L$ alone. It does not use a
prime-pair estimate or test `RealBandBound` itself.

**Progression test.** The alternative endpoint uses just prime sums
in residue classes. Let $k=k(N)$ be the greatest integer at most $N$
with $k^{132}\le N$ and

$$
\left|\sum_{\substack{p\le t\\ p\equiv a\bmod q}}\log p
 - \frac{t\,1_{(a,q)=1}}{\varphi(q)}\right|\le N/k^{100}
$$

for $0\le t\le N$, $1\le q\le k^{16}$ and $0\le a<q$.
The test at $k=0$ has no moduli. [ProgressionLevel](MeanSquare/ProgressionLevel.lean)
defines `Checks` and `levelAt`. The predicted density is the project's
`rate`, evaluated by `rate_eq` in [Local](MeanSquare/Local.lean).

Eventually $W(x)\ge k(2x)^7$, so

$$
H_0(x)\le H_1(x)=h_x(k(2x)^7).
$$

In Lean $H_1$ is `progressionStart`. Both lower endpoints are
$o(x/(\log x)^A)$ for every fixed $A$. In fact `level_grows` shows that
$k(N)$ eventually exceeds each fixed log power, using the verified
`theta_power` with two larger fixed exponents. The cap $k^{132}\le N$
gives $k^7\le x$ eventually. Multiplying $H_1$ by $k^7$ therefore
gives at most $4x$. Applying the growth bound with spare log powers
gives the limit, first for $H_1$, then for $H_0$.

There is also a finite implication `real_of_checks`. Given $x>0$,
$\log x\ge1$, $\log N\ge20$, any passing $k\ge(\log N)^{16}$ suffices
for `RealBandBound` at every $H\ge h_x(k^7)$. The large exponents keep
the proof elementary after the distribution estimates.

## 2. Why a whole band costs only one large squarefree term

Assume the finite conditions above and $J\le k^7$. Split

$$
g=(w-F_k)+(F_k-F_L).
$$

The progression tests and Vaughan estimate give
$\sup_\alpha|\widehat{(w-F_k)}_N(\alpha)|\le4000N/k^4$.
The second term is a sum of squarefree products $f_s$ of period
$d_s=\prod_{p\in s}p$, with $L^{16}<d_s\le k^{16}$.

[Resonance](MeanSquare/Resonance.lean) shows that in one band **at most
one** such product has Fourier magnitude greater than $N/k^{32}$
anywhere. The two large values being compared may occur at different
frequencies.

1. If $f_t$ is large, the elementary period bound places its frequency
   within $k^{48}/N$ of some $a/d_t$. All frequencies of the band are
   then within $2k^{48}/N$ of that same rational.
2. If $s\not\subseteq t$, an unmatched prime makes $f_s$ orthogonal to
   every $d_t$-periodic test over a common period. At $a/d_t$ all
   its Fourier prefix sums have magnitude at most $4d_sd_t$.
3. Summation by parts transfers this estimate to the entire band,
   with bound $68k^{80}\le N/k^{32}$. Thus another large product
   would require $s\subseteq t$. Reversing the argument gives equality.

[TermEnergy](MeanSquare/TermEnergy.lean) bounds the energy of the
possible exceptional term. Its period mean square is
$\prod_{p\in s}(p-1)^{-1}\le\sqrt{2/d_s}$. Parseval bounds its
contribution over the entire band at once. The other terms cost at
most $N/k^{16}$ in amplitude at each frequency. Combining the two,
[Isolate](MeanSquare/Isolate.lean) proves

$$
\sum_{t<J}|\widehat g_N((j+t)/M)|^2
\le \frac{8MN}{L^8}+\frac{2\cdot4001^2 N^2}{k}.
$$

Since $k\ge L^8$ and $L\ge400$, this is within $x^2/L^4$.
This step lets the final model stay fixed even as the certified
width grows faster than every fixed log power.

## 3. The real cross term with the full singular series

Let $U_j$ denote the sum of $J$ consecutive coefficients of the
[centered prime-prime spectrum](PRIME_BANDS.md), with both weights
equal to $w$. To form the prediction, assign to each $1\le r\le x$

$$
d_r=xS(r),\qquad d_{M-r}=(x-r)S(r)+(r-1)S(M-r).
$$

The second summand accounts for the wrapped starts on the negative
side of the grid. Omit lag zero. Let $V_j$ be the sum of
$\widehat d_{M-1}(-(j+t)/M)$ over $0\le t<J$.
Set $Q=M^2x^2J$. The theorem `signed_power_adaptive` proves, for
all $1\le J\le W(x)$ at sufficiently large $x$,

$$
\sum_j(\Re U_j)^2+\sum_j(\Re V_j)^2
 -2\sum_j \Re U_j\,\Re V_j
 \le 4Q/L^3 .
$$

This retains the cross term with its sign. The prediction in this
inequality has no truncated series. The following two estimates
explain the bound.

* [LocalEnergy](MeanSquare/LocalEnergy.lean) applies Cauchy–Schwarz
  inside each band **after** subtracting the finite model. Summing
  the first weight's local energies costs $JM\sum_{n\le x}w(n)^2$.
  Centering removes the diagonal exactly. The local test therefore
  bounds the full residual band power by $Q/L^3$.
* [SeriesBands](MeanSquare/SeriesBands.lean) compares the model
  spectrum to $V$ using the progression tests, the series tail on
  every prefix, and the two lengths $x-r,r-1$ on the negative side.
  The squared cost is at most $64Q((\mathrm{cap}+6)/L^4)^2$ for
  every $J\ge1$. Eventually this is at most $Q/L^3$.

The inequality $(a+b)^2\le2a^2+2b^2$ gives the displayed signed
bound. In the reverse direction, `real_of_signed` turns that bound
into `RealBandBound` for **any** length, since $10Q/L^3\le Q/L^2$
eventually. This gives a target for further shortening even if the
sufficient local-energy test fails. The present proof obtains the
signed estimate from the stronger one-weight test. It does not
establish an independent lower bound on the cross term at still
shorter lengths.

## Verification

Run `lake build MeanSquare` in this directory. The namespace is
`TupleTransfer.MeanSquare`. The [audit](MeanSquare.lean) checks the
unweighted mean square at $H_0$ itself. The [replay list](verify.py)
includes the separation, signed comparison, length limits and final
mean-square theorems. See the [verification record](README.md#verification).
