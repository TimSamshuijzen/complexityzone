# Cancellation in the prime-error bands

[PrimeBands](MeanSquare/PrimeBands.lean) proves a bound linear in the width
$J$ for the **full centered prime error**. It also proves an extra
logarithmic saving on the imaginary part, uniformly in $J$.
[RealBands](MeanSquare/RealBands.lean) uses this to isolate a sufficient
estimate on the real part for shorter gap averages.
The [next proof](ADAPTIVE_WINDOWS.md) establishes that estimate down
to one endpoint $H_0(x)=o(x/(\log x)^A)$ for every fixed natural $A$.

## Statement

Fix a positive integer $b$. Write $M=2x+1$, $L=(\log(2x))^b$,
$w(n)=1_{\mathbb P}(n)\log n$ and $g=w-F_L$, with $F_L$ the
[squarefree model](MEAN_SQUARE.md) of radius $\lfloor L^{16}\rfloor$.
Using the [Fourier conventions](SHORT_WINDOWS.md#1-the-finite-frequency-calculation)
of the short-window proof, put

$$
A_j=\widehat w_x(j/M)\widehat g_{2x}(-j/M)-\sum_{n\le x}w(n)g(n),
\qquad B_j=\sum_{t=0}^{J-1} A_{j+t},
\qquad Q=M^2x^2 J.
$$

Here $A$ already has mean zero. The grid is cyclic and all power sums
run over $0\le j<M$. For sufficiently large $x$ depending on $b$,
`prime_band_power` gives **simultaneously for all $J\ge1$**

$$
\sum_j |B_j|^2 \le C Q,\qquad
\sum_j (\Im B_j)^2 \le C Q/L^8.
$$

The constant `bandCost` is absolute. For $J\le(\log(2x))^D$ with any
fixed natural $D$, `logarithmic_band_power` gives the stronger
$O(Q/L^8)$ for the full power as well. This last threshold can depend
on $D$. For larger widths the first bound still applies. For instance
at $J=\lfloor x^\delta\rfloor$, $0<\delta<1$, it saves a factor
of order $J/(\log(2x))^{6b}$ compared with applying the uniform
$O(x/L^4)$ Fourier estimate separately to every term and using
$\sum_{n\le x} w(n)^2\le xL^2$.

An equivalent lower bound on squared differences follows from
`prime_variation`, which rewrites the first estimate as

$$
\frac12\sum_j\sum_{t,u<J}|A_{j+t}-A_{j+u}|^2
\ge J^2\sum_j |A_j|^2 - C Q.
$$

At some widths the right side can be negative. The bound controls
the remainder in absolute terms, with no assumed lower bound on
$\sum_j |A_j|^2$.

## What remains for shorter windows

Take $b=2$ and $J=1+\lfloor M/(16H)\rfloor$. The single sufficient
condition `RealBandBound` is

$$
\sum_j(\Re B_j)^2 \le Q/L^2 .
$$

For all sufficiently large $x$, `count_of_real_band` deduces the
existing unweighted RMS estimate from this condition for every
$1\le H\le x$. The imaginary power already fits inside $Q/L^2$
eventually, and $M\le16JH$ converts the sum of both bounds to
the input of `count_of_band`. The theorem `real_band_logarithmic`
verifies the condition for $x/(\log x)^D\le H\le x$ for every fixed
natural $D$.

The limitation is visible in the short Bessel inequality. With
$c_r=\sum_{n\le x}w(n)g(n+r)$, it gives

$$
\frac{1}{H}\sum_{r=1}^H (c_r/x)^2
\le \frac{4M}{JH}\,\frac{\sum_j |B_j|^2}{Q}
\le 64\,\frac{\sum_j |B_j|^2}{Q}.
$$

Outside the logarithmic range, the unconditional $C Q$ estimate
therefore gives only bounded normalized mean square. The [signed
comparison](ADAPTIVE_WINDOWS.md) supplies a vanishing factor on the
real part over an additional data-dependent range. These results
do not establish the asymptotic down to $H=x^{1-\delta}$ or at gap two.

## Direct estimate at large widths

### A sieve for the forward prime pairs

For a gap $h$ let $v_p$ be $1/p$ when $p\mid h$ and $2/p$ otherwise.
[PairTest](MeanSquare/PairTest.lean) centers the exclusion at $p$ by
using $v_p-1_{p\mid n(n+h)}$. This has mean zero, absolute value at
most one and mean square at most $v_p$. A product of the tests over
a set $s$ of distinct primes has period $d_s=\prod_{p\in s}p$.
Two different products are orthogonal over a common period, since
some prime occurs on just one side.

[Detector](MeanSquare/Detector.lean) sums the products with $d_s\le R$
to obtain $D_R(n)$. At a pair of primes $n,n+h$ with $n>R$, its
value is $W=\sum_{d_s\le R}\prod_{p\in s}v_p$. Summing squares, the
errors from incomplete periods give

$$
\sum_{n\le x}D_R(n)^2 \le xW+2R^4.
$$

Take $T=\lfloor x^{1/8}\rfloor$, $R=T^2$ and
$Z=\sum_{m\ge1}m^{-2}$. The normalization uses the existing pair
series terms $u_s(h)$, with $P_T(h)=\sum_{d_s\le T}|u_s(h)|$.
Their summable RMS bounds control $P_T$ on every prefix.
[Harmonic](MeanSquare/Harmonic.lean) and
[Normalizer](MeanSquare/Normalizer.lean) prove

$$
\log^2(T+1) \le W Z^3 P_T(h).
$$

To see the three factors of $Z$, write each of two harmonic-sum
indices as a square times a squarefree number. The two squares cost
$Z^2$. Strip the primes dividing $h$ from the second squarefree
number, at cost $P_T(h)$. Common primes of the two remaining
numbers cost a further $Z$. Every other prime has a label recording
which number it divides. The weights of the allowed labels sum to
$v_p$, and their product of primes is at most $T^2$.

[PairCeiling](MeanSquare/PairCeiling.lean) includes the starts $n\le R$
and restores both log weights. It gives the finite bound for $0\le h\le x$

$$
\sum_{n\le x}w(n)w(n+h)\le x(81+243Z^3P_T(h)).
$$

The constants here were chosen to simplify the proof. Only a uniform prefix
second moment on positive lags is needed.

### Why the imaginary part saves more

For $1\le r\le x$ the two Fourier coefficients of $A$ at opposite
lags, divided by $M$, are

$$
c_r=\sum_{n\le x}w(n)g(n+r),\qquad
c_{-r}=\sum_{n=r+1}^x w(n)g(n-r)
       +\sum_{n=1}^{r-1}w(n)g(n+M-r).
$$

[OddBands](MeanSquare/OddBands.lean) takes the difference using
$A-\overline A=2i\Im A$. In the prime-prime part of $c_r-c_{-r}$,
all starts up to $x-r$ cancel. Only $r$ starts at the top and the
$r-1$ wrapped starts remain. In the model part, the reflected
main term equals the forward main term. Writing $S_L$ for the
truncated pair series, [PrimeEdges](MeanSquare/PrimeEdges.lean)
proves

$$
|c_r-c_{-r}|
\le 8x/L^{68}+r(2L^2+|S_L(r)|+|S_L(M-r)|).
$$

[EdgePower](MeanSquare/EdgePower.lean) uses the bound
$\min(J,M/r)$ for the band multiplier. The factor $r$ cancels the
denominator in $M/r$, so the endpoint contribution is independent
of $J$. For the other term one sums the squared multiplier against
the prefix second moments. [PrimePower](MeanSquare/PrimePower.lean)
therefore gives the following bounds when $L\ge\max(1,\log(2x))$
and the periodic tests at $L$ hold.

$$
\begin{aligned}
\sum_j |B_j|^2
&\le M^2x^2\big(16J C_1^2+12(2L^2+3C_2)^2\big),\\
\sum_j(\Im B_j)^2
&\le M^2x^2\big(4J(8/L^{68})^2+3(2L^2+3C_2)^2\big),
\end{aligned}
$$

where $C_1$ and $C_2$ are `bulkRMS` and `total`. These direct
bounds already suffice for $J\ge L^{12}$. For smaller $J$ the
[change of model](SHORT_WINDOWS.md#2-a-saving-for-the-change-of-model)
and the uniform bound at $K=L^4$ give $O(Q/L^8)$ for the full power.
The estimates overlap. The real part uses $c_r+c_{-r}$, so the common
prime pairs are counted twice. This is where the reflection argument
stops.

## Checking the proofs

All names are in `TupleTransfer.MeanSquare`, with the sieve in
its `PairTest` namespace. Run `lake build MeanSquare` in this
directory. [MeanSquare.lean](MeanSquare.lean) audits the declarations.
The [verification instructions](README.md#verification) describe the
independent kernel replay, including the new endpoints in [verify.py](verify.py).
