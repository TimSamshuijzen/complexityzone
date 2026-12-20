# Hardy–Littlewood for almost all gaps

Let $P_x(h)$ be the number of primes $p\le x$ for which $p+h$ is
prime. The upper endpoint for the second prime is $x+h$. Write
$S(h)=\mathfrak S(\{0,h\})$ and $A_x(h)=P_x(h)(\log x)^2/x$.
The Lean statements use the shared
[tupleCount](../BitstringSieve/Counting.lean) and
[singularSeries](../BitstringSieve/SingularSeries.lean) definitions.

**A single shorter range.** The [real-band proof](ADAPTIVE_WINDOWS.md)
gives the absolute and relative results for $H_0(x)\le H\le x$, with
$H_0(x)(\log x)^A/x\to0$ for every fixed natural $A$. The endpoint
uses finite data from the single prime weight. The proof does not give
a fixed power saving in $x$.

**Separated rational frequencies.** The [new progression cutoff](POWER_WINDOWS.md)
uses root-mean-square discrepancies for $q\le\log^{32}(2x)$. It
unconditionally certifies at least $k^{43}$ neighboring frequencies
eventually, where $k$ is the measured progression level.

**Power ranges.** The [Lean 4.33.1 proof](../power/README.md)
derives the prime variance estimate at length
$\lfloor(2x)^{2/3}\rfloor$ from the Riemann hypothesis for Dirichlet
$L$-functions ([Dirichlet GRH](../DIRICHLET_BOUNDS.md#1-which-result-is-available)).
That statement is imported from an external Lean proof and is not
proved in this project. The [local large sieve](../power/ROOT_BANDS.md)
uses the same progression bound at a shorter length. Both the absolute
and relative results hold for
$\sqrt{2x}\log^{19}(2x)\log\log(2x)\le H\le x$ for sufficiently large $x$.
This covers each fixed power $x^{1/2+\varepsilon}$ with
$0<\varepsilon\le1/2$.

**Fixed logarithmic intervals and subsets.** The [nearby-frequency proof](SHORT_WINDOWS.md)
now gives the absolute and relative results for every fixed nonnegative
integer $A$ in the range $x/(\log x)^A\le H\le x$. It also controls
arbitrary selections of at least $x/(\log x)^A$ even gaps through $x$.
The threshold can depend on $A$. The original proof below gives the
special case $A=4$ and introduces the model used in the extension.

For any integer length $H=H(x)$ satisfying, eventually,

$$
\frac{x}{(\log x)^4}\le H\le x,
$$

[Results.lean](MeanSquare/Results.lean) proves unconditionally

$$
\frac1H\sum_{1\le h\le H}\big(A_x(h)-S(h)\big)^2\longrightarrow 0.
$$

On the positive **even** gaps $E_H$, [Rate.lean](MeanSquare/Rate.lean)
also proves the uniform relative estimate

$$
\frac1{|E_H|}\sum_{h\in E_H}
 \left(\frac{A_x(h)}{S(h)}-1\right)^2
 \le C\left(\frac{\log\log x}{\log x}\right)^2.
$$

One constant $C$ and one threshold for $x$ work for every allowed $H$.
Neither is evaluated numerically. Put $\eta_x=\log\log x/\log x$.
Outside a fraction at most $C\eta_x$ of the even gaps,

$$
\left|\frac{P_x(h)}{S(h)x/(\log x)^2}-1\right| < \sqrt{\eta_x}.
$$

For instance one can take $H=x$ or $H=\lceil x/(\log x)^4\rceil$.
The absolute version includes odd gaps, for which $S(h)=0$ and the
only possible smaller prime is 2. Gap zero is excluded.

## Scope and parity

The exceptional set may contain 2 for every $x$. Even a permanent
exception with relative error 1 costs only $1/|E_H|$ in the relative
mean square. This leaves the fixed-gap conjecture open. The
[short-gap lower bounds](../transfer/GAPS.md) still serve a different
purpose at $H$ of order $\log x$. The shorter power ranges discussed in
[PAIR_RESULTS](../transfer/PAIR_RESULTS.md#comparison-with-the-other-averages)
are external comparisons.

The proof uses cancellation of the prime exponential sum away from
small denominators and orthogonality in the variable $h$. Keeping one
gap fixed loses that orthogonality. The Lean 4.32.2 results use no
assumption about parity equidistribution, RH, GRH or any fixed-shift
correlation. The separate Lean 4.33.1 power ranges use Dirichlet GRH.

## How the proof works

1. **A finite model with the correct local averages.** Set $N=2x$,
   $L=\log N$ and $R=\lfloor L^{16}\rfloor$. For a prime $p$, put
   $g_p(n)=-1$ if $p\mid n$ and $g_p(n)=1/(p-1)$ otherwise.
   For a finite prime set $s$, write $d_s=\prod_{p\in s}p$. Include
   the empty set, with product 1. [Model](MeanSquare/Model.lean) defines

   $$
   F_R(n)=\sum_{d_s\le R}\prod_{p\in s}g_p(n),\qquad
   S_R(h)=\sum_{d_s\le R}\prod_{p\in s}\frac{-g_p(h)}{p-1}.
   $$

   [Periods](MeanSquare/Periods.lean) and [Local](MeanSquare/Local.lean)
   average a test of period $q\le R$ against $F_R$. Terms with a prime
   outside $q$ have mean zero. The remaining terms give exactly the
   uniform probability on reduced residue classes. For an incomplete
   period and a test bounded by one, the total discrepancy is at most
   $2R^3$. Testing the translated factors on the reduced classes
   modulo $d_s$ gives the displayed expression for $S_R(h)$.

2. **Uniform Fourier approximation.** Let $w(n)=1_{\mathbb P}(n)\log n$.
   [Distribution](MeanSquare/Distribution.lean) uses the pinned
   [Bombieri–Vinogradov proof](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/FinalEstimate.lean)
   to match those test averages for $w$ on all prefixes of $[1,N]$.
   If $|q\alpha-a|\le L^{48}/N$ for some $1\le q\le R$, summation
   by parts applies. Otherwise Dirichlet approximation supplies a
   reduced fraction with $R<q\le N/L^{48}$. Here the
   [ported Vaughan–Vinogradov estimate](MeanSquare/Vaughan/SOURCES.md)
   controls the von Mangoldt sum. Prime powers contribute at most
   $2\sqrt N\log N$. Translating each model term by its period controls
   its Fourier sum. [Uniform](MeanSquare/Uniform.lean) concludes that
   for all sufficiently large $N$,

   $$
   \sup_{\alpha\in\mathbb R}
   \left|\sum_{n\le N}(w(n)-F_R(n))e^{2\pi i\alpha n}\right|
   \le 4000 N/L^4 .
   $$

3. **Average over the gaps.** [Parseval](MeanSquare/Parseval.lean)
   samples at $j/(2x+1)$. Since $1\le n+h\le 2x$, inversion recovers
   the intended integer without wraparound. With $b=w-F_R$ the
   squared errors $\left|\sum_{n\le x}w(n)b(n+h)\right|^2$ summed
   over $1\le h\le x$ are bounded by the square of the preceding
   supremum times $\sum_{n\le x}w(n)^2$. Replacing just the second
   weight suffices. The periodic test for the first weight supplies
   $xS_R(h)$ with error at most $N/L^{68}$ uniformly in $h$.
   [Weighted](MeanSquare/Weighted.lean) restricts to $h\le H$ at a
   cost of $\sqrt{x/H}$ in root mean square.

4. **Control the singular series in mean square.**
   [Tail](MeanSquare/Tail.lean) bounds the root mean square of the
   term indexed by $s$ by $\prod_{p\in s}6p^{-3/2}$. The key observation
   is that on multiples $h=pj$, replacing $h$ by $j$ preserves all
   other local factors. This works even if $d_s>H$.
   [Series](MeanSquare/Series.lean) passes from finite products to
   the project's singular series. Multiplication by $d_s^{1/4}$
   still gives a summable majorant, with factors $6p^{-5/4}$.
   Thus the tail has root mean square $O(L^{-4})$.
   For even $h>0$ the proof also gives $S(h)\ge S(2)>0$.

5. **Remove both log weights.** [Counts](MeanSquare/Counts.lean)
   separates the first $x/(\log x)^4$ possible starts. Their normalized
   contribution is $O(1/\log^2 x)$. At all other starts both log weights
   are within $4(1+\log\log x)$ of $\log x$. The bounded second moment
   of the weighted count gives the stated relative error rate.
   The exceptional-set estimate then follows by summing squares over
   the exceptional gaps.

## Lean entry points

For the square-root range use the [separate build](../power/README.md#reproduce).
Its [entry point](../power/PowerRange.lean) provides `real_band_log19`,
`real_band_iterated`, `real_band_above_half`,
`iterated_range.mean_square` and `iterated_range.relative`.

For the table below run `lake build MeanSquare` from this directory.
Both builds use the namespace `TupleTransfer.MeanSquare`.

| Theorem | Conclusion |
|---|---|
| [`mean_square_adaptive`](MeanSquare/Adaptive.lean) | Absolute mean square down to the data-dependent endpoint |
| [`relative_rate_adaptive`](MeanSquare/Adaptive.lean) | Uniform relative rate over this range |
| [`real_band_adaptive`](MeanSquare/SignedBands.lean) | Real band estimate via the signed singular-series comparison |
| [`real_band_rms`](MeanSquare/RmsRange.lean) | Unconditional real band estimate above the RMS cutoff |
| [`rms_ordered`](MeanSquare/RmsComparison.lean) | Comparison with the width $k^{43}$ |
| [`power_obstruction`](MeanSquare/PowerWindows.lean) | Unique rational witnessing any failure of the local test in the power range |
| [`real_band_of_selberg`](MeanSquare/Selberg.lean) | Conditional fixed power result from interior variance |
| [`mean_square_power`](MeanSquare/Lengths.lean) | Absolute mean square for any fixed log power |
| [`relative_rate_power`](MeanSquare/Lengths.lean) | Uniform relative rate for these lengths |
| [`window_exceptions`](MeanSquare/Exceptions.lean) | Any fixed inverse-log exceptional fraction |
| [`subset_mean_square`](MeanSquare/Subsets.lean) | Relative mean square over arbitrary sufficiently large selections |
| [`prime_band_power`](MeanSquare/PrimeBands.lean) | Linear growth with the band width and a further saving on the imaginary part |
| [`count_of_real_band`](MeanSquare/RealBands.lean) | Sufficient [real-part estimate](PRIME_BANDS.md) at every positive length through $x$ |
| `weighted_mean_square` | Two prime log weights, normalized by $x$ |
| `hardy_littlewood_mean_square` | Absolute mean square for the actual pair count |
| `full_mean_square` | Specialization $H=x$ |
| `relative_mean_square` | Relative mean square on even gaps |
| `almost_all_even` | Exceptional fraction tends to zero for every fixed positive tolerance |
| `relative_rate` | Uniform upper bound for the relative mean square |
| `exception_rate` | Shrinking tolerance and shrinking exceptional fraction |

[MeanSquare.lean](MeanSquare.lean) checks the main statement directly
against the shared definitions and audits all local modules, including
the ported proofs. See the [verification instructions](README.md#verification)
and [source notes](MeanSquare/Vaughan/SOURCES.md).

On 19 December 2026 the Lean 4.32.2 build checked 1,301 local declarations.
The separate Nanoda replay of 123 selected theorems, including the
separation and short-interval results, checked 80,070 declarations
with their dependencies and reported no errors. Both checks allowed
only `propext`, `Classical.choice` and `Quot.sound`.
