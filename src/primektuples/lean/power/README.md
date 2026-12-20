# Prime-pair averages down to a square root times a logarithmic factor

[PowerRange.lean](PowerRange.lean) assembles the proof on Lean 4.33.1.
Put $N=2x$. In the namespace `TupleTransfer.MeanSquare`, `block_range`
gives a constant $c\ge64$ and all the
[range conclusions](PowerRange/RootTransfer.lean) for the cutoff

$$
 H_c(x)=\sqrt N(c\log N)^{18}.
$$

The proof keeps the complex phases across each progression of product
frequencies. Averaging translated intervals removes a harmonic sum
and lowers the denominator cutoff from $G^{13}$ to $G^{12}$ with
$G=c\log N$. The constant $c$ depends on the existing progression
estimate, so there is no numerical value for $c$ here.
For a cutoff with no unspecified constant use

$$
 H_*(x)=\sqrt N\log^{18}N\log\log N.
$$

Eventually $H_c(x)\le H_*(x)$, and $H_*(x)/(\sqrt N\log^{19}N)$
tends to zero.

* `real_band_log18` gives `RealBandBound x H` eventually for every
  $H\ge H_c(x)$ for some fixed $c\ge64$. `real_band_iterated` gives
  the explicit version for $H\ge H_*(x)$.
  `log19_range` and `real_band_log19_plain` give the corresponding results
  for the simpler cutoff $\sqrt N\log^{19}N$.
  `real_band_above_half` gives the same estimate eventually for every
  $H\ge x^{1/2+\varepsilon}$, for each fixed $\varepsilon>0$.
* `iterated_range.mean_square` gives the Hardy–Littlewood mean-square limit
  for any $H(x)$ eventually satisfying $H_*(x)\le H(x)\le x$.
  The average is over $1\le h\le H(x)$ with the original
  `BitstringSieve.tupleCount` and `BitstringSieve.singularSeries`.
* `iterated_range.relative` bounds the mean square of the **relative** error
  over positive even gaps by $C(\log\log x/\log x)^2$ uniformly in that range.

The [proof notes](ROOT_BANDS.md#3-away-from-the-small-denominators)
explain how the phase estimate survives sharp truncation at $N/m$.
The earlier `real_band_log19`, `sharp_range` and `real_band_log20`
follow from the new result. A prescribed gap such as two can remain
exceptional.

The earlier `power_range` theorem of type [Conclusions](PowerRange/Transfer.lean)
is still available.

* `selbergInput_eventually` proves the reduced-class variance estimate at
  the single length $Y=\lfloor N^{2/3}\rfloor$ for all sufficiently large $N$.
* `real_band_power` proves `RealBandBound x H` eventually for every
  $H\ge 16(2x)^{2/3}\log^{32}(2x)$. In particular,
  `real_band_three_quarters_eventually` allows every $H\ge x^{3/4}$.

**Dependency.** The proof uses the Riemann hypothesis for Dirichlet
$L$-functions ([Dirichlet GRH](../DIRICHLET_BOUNDS.md#1-which-result-is-available)).
Every zero of $L(s,\chi)$ with $0<\Re s<1$ has $\Re s=1/2$. This
project proves the implication `conclusions_of_online` from that
statement, which Lean calls `OnLine`. It does not prove the statement.
`power_range` takes it from the theorem `LFunction_eq_zero_re` of an
[external Lean proof](SOURCES.md#dirichlet-l-functions).

## How the proofs fit

The [new transfer](PowerRange/RootTransfer.lean) starts from
`power_range.progression`. Put $N=2x$ and $G=c\log N$.
Near a reduced rational with denominator $q\le G^{12}$,
[BandScale](PowerRange/BandScale.lean) bounds the twisted block
directly at length $\lfloor q\sqrt N G^6/32\rfloor$.
On the other bands [BandRows](PowerRange/BandRows.lean) uses one
rational approximation and a [direct count](PowerRange/Crowding.lean).
[PhaseSieve](PowerRange/PhaseSieve.lean) proves a bound independent
of the number of frequencies in one progression.
[PhaseBlocks](PowerRange/PhaseBlocks.lean) uses that estimate for
nearby multipliers and two geometric sums for distant pairs.
[PhaseEndpoints](PowerRange/PhaseEndpoints.lean) controls the error
from removing the translations at the exact upper cutoff.
These finite results, including `RootBands.BlockData.sharp`, can be
used without an instance of `Fact RootBound`.

[Complement](PowerRange/Complement.lean) pairs Möbius divisors at the
least prime factor. The resulting Type II coefficient has second
moment at most $16D(1+\log D)$ up to $D$, uniformly in the positive
cutoff. [BandDual](PowerRange/BandDual.lean) and
[BandVaughan](PowerRange/BandVaughan.lean) use this and separate
bounds for the two Type I coefficients. [BandSwitch](PowerRange/BandSwitch.lean)
combines the initial segment with the change in the linear Type I
term as its cutoff moves from $\lfloor G^{12}\rfloor$ to
$\lfloor G^{11}\rfloor$. The energy of this transition saves one
more logarithm than the full long sums.
[BandIsolation](PowerRange/BandIsolation.lean) strengthens the variance
estimate for the one possible exceptional periodic term.

The earlier [endpoint proof](../chen/MeanSquare/EndpointCancellation.lean)
subtracts any common center before squaring the two progression
errors. Their cross term is kept exactly in `Sliding.endpoint_identity`.
The [variance calculation](../chen/POWER_WINDOWS.md#3-the-short-interval-estimate)
explains why a square-root bound already pays for the worst possible
cross term when $Y=\lfloor N^{2/3}\rfloor$. The proof uses center zero
in this application. It needs no stochastic assumption about the
two endpoints and gives no extra cancellation theorem at shorter lengths.

The square-root bound comes from Dirichlet GRH and a port of the
progression estimate from goldbach-proofs. Dirichlet GRH is the
theorem `LFunction_eq_zero_re` of the external package `GRHPort`.
See [sources and modifications](SOURCES.md).
[Transfer.lean](PowerRange/Transfer.lean) spells out the premise
`OnLine` in terms of Mathlib's L-functions. [PowerRange.lean](PowerRange.lean)
applies this theorem to `LFunction_eq_zero_re` directly. Lean checks the
match and rejects extra axioms in the final results.

The original Chen package is pinned to Lean 4.32.2. Its distribution
theorem suffices for the earlier logarithmic results. It also checks
`selberg_of_root`, the implication from the explicit square-root estimate.
This package builds the shared argument again on the GRH port's
Lean 4.33.1 pin. [prepare.py](prepare.py) generates `MeanSquare/` from
the shared sources. It replaces the use of Chen's distribution theorem
by [root_prefix](AP/Prefix.lean), passing the new input through the
proof as `Fact RootBound`. The generator leaves the elementary
Fourier identities and the spacing estimates free of this parameter.
The final assembly supplies the progression estimate
from `power_range.progression`. Its use as a local instance leaves
no implicit progression hypothesis in `block_range` or `iterated_range`.
Lean checks every step from L-functions to prime pairs in the same environment.

## Reproduce

Run from this directory in a fresh checkout. The default builds the
external GRH modules from source. The generated `MeanSquare/` directory
is ignored by Git. Edit the shared files in `../chen/MeanSquare/`.

```sh
lake exe cache get
python3 verify.py
```

For the faster route use the
[compiled archive](https://github.com/luizfneves404/grh-port/releases/tag/oleans-88a692271d09)
and Python 3.14 with zstd support. The script checks the release digest
and the source path of each module before using it.

```sh
lake exe cache get
python3 verify.py --archive /path/to/grh-port-oleans.tar.zst
```

Append `--replay /path/to/lean4export /path/to/nanoda_bin` to either
command for independent checks of `conclusions_of_online`,
`root_conclusions` (including `block_conclusions` and `signed_blocks`),
`RootBands.Switch.strict_cancel` and
`LFunction_eq_zero_re` separately. The final
applications and projections are checked by Lean. The GRH export is
large and can require substantially more memory than the ordinary build.

## Verification record

### Product-frequency phases and exponent 18

On 20 December 2026 lean4export and Nanoda checked the new
`root_conclusions` dependency tree, **46,788 declarations with no
errors**. The output shows exponent 18 in both `blockThreshold`
and `iteratedThreshold`. It also shows the finite statements
`RootBands.rectangle`, `RootBands.progression`,
`RootBands.BlockData.sharp`, `RootBands.inner_bound`,
`RootBands.signed_blocks` and `RootBands.mangoldt` without a
progression hypothesis. The transfer `block_conclusions` takes
`RootBound` as its sole premise.

Separate replays passed for `RootBands.Switch.strict_cancel`
(**19,662 declarations**) and `conclusions_of_online`
(**73,658 declarations**). The latter includes the derivation of
`RootBound` from the external zero statement. The counts overlap.
We reused the previous independent check of the unchanged GRH
release described below.

The Lean 4.33.1 command `python3 -B verify.py --archive cache.tar.zst`
completed 3,971 Lake jobs and checked the final application with the
pinned compiled release. The axiom checks for `block_range`,
`real_band_log18`, `iterated_range`, `real_band_iterated`,
`log19_range`, `real_band_log19_plain` and the earlier results
reported only `propext`, `Classical.choice` and `Quot.sound`.
The verification copy matched all 94 compared source and build
files after normalizing line endings and trailing whitespace.

### Signed dyadic blocks and exponent 19

The Lean 4.33.1 build using `python3 -B verify.py --archive cache.tar.zst`
completed 3,968 Lake jobs. The final assembly and axiom checks passed
for `block_range`, `real_band_log19`, `iterated_range`,
`real_band_iterated`, `RootBands.Switch.strict_cancel` and the earlier
results. Lean reported only `propext`, `Classical.choice` and
`Quot.sound`. This run reused the pinned GRH compiled release and the
previous independent checks of the GRH and progression proofs below.
The staging copy matched the project sources apart from line endings
and an extra blank line at the end of `AP/Prefix.lean`.

On 20 December 2026 lean4export and Nanoda independently checked
**46,733 declarations with no errors** for `root_conclusions`.
The output included `block_conclusions`, the definitions of
`blockThreshold` and `iteratedThreshold`, the signed estimate
`RootBands.signed_blocks` and the identity `RootBands.Switch.transfer`.
The threshold constant is quantified inside the conclusion.
The transfer has the single premise `RootBound`.

A separate replay of `RootBands.Switch.strict_cancel`, including
`RootBands.Switch.cancel`, checked **19,662 declarations with no errors**.
These two theorems have no progression hypothesis. The declaration
counts overlap in their dependencies.

### Short complementary divisors and the exponent 20

On 20 December 2026 the Lean 4.33.1 build using
`python3 -B verify.py --archive cache.tar.zst` completed 3,967 Lake jobs.
The final assembly and axiom checks passed for `sharp_range`,
`real_band_log20`, `log21_range`, `real_band_log21`, `real_band_log26`
and the earlier results. Lean reported only `propext`, `Classical.choice`
and `Quot.sound`. This run reused the pinned GRH compiled release
and the earlier independent checks of the progression and GRH proofs
recorded below.

For the updated transfer, lean4export and Nanoda independently checked
**46,705 declarations with no errors** in the proof of
`TupleTransfer.MeanSquare.root_conclusions`. The output included
`sharp_conclusions`, the definition of `sharpThreshold` with the factor
16 and exponent 20, and `log21_conclusions`. Each transfer has the
single premise `RootBound`. The printed statements of
`RootBands.Complement.moment` and `RootBands.crowd` require no such
premise. The replay permitted only `propext`, `Classical.choice` and
`Quot.sound`.

### Earlier reduction to exponent 26

On 20 December 2026 the Lean 4.33.1 build using the pinned archive
completed 3,965 Lake jobs. The final application and axiom checks in
`PowerRange.lean` passed for `sharp_range`, `real_band_log26` and the
earlier results. Only `propext`, `Classical.choice` and `Quot.sound`
were reported.

A separate lean4export and Nanoda replay of `root_conclusions`,
which now uses `sharp_conclusions`, checked **46,635 declarations
with no errors**. The output included both transfer theorems, the
`RootBound` premise and the definition of `sharpThreshold` with
exponent 26. The GRH dependency was taken from the same compiled
release independently replayed below.

### Original square-root range

On 20 December 2026 the Lean 4.33.1 build using
`python3 -B verify.py --archive cache.tar.zst` completed 3,964 Lake
jobs and checked the final application in `PowerRange.lean`.
The axiom audit reported only `propext`, `Classical.choice` and
`Quot.sound` for `root_range`, `real_band_sqrt` and
`real_band_above_half`.

A separate lean4export and Nanoda replay of
`TupleTransfer.MeanSquare.root_conclusions` checked **46,587 declarations
with no errors**. Its statement has the single premise `RootBound`.
Lean supplies that premise using `power_range.progression`.
This run reused the pinned GRH release and the independent checks
of the progression and GRH proofs recorded below.

### Original power range

For the local check on 19–20 December 2026, the Lean toolchain was 4.33.1
on Linux. The build used the pinned GRH **compiled release**. Its
digest matched and all 803 archive entries had corresponding Lean
source paths in the checkout. The GRH source was not rebuilt locally.
The initial compilation reused the seven shared BitstringSieve modules
after comparing their sources and toolchain pins. The packaged build
then compiled all seven with Lake, along with all 62 generated modules,
both AP modules and the transfer. This completed 3,959 Lake jobs.
The warnings were style suggestions and deprecations in shared modules
and a suggestion to use `let` in place of `letI` in the transfer proof.

The packaged command `python3 verify.py --archive /path/to/grh-port-oleans.tar.zst`
passed, including the final application in `PowerRange.lean`. Both
the direct and packaged checks reported only `propext`, `Classical.choice` and
`Quot.sound` for `LFunction_eq_zero_re`, `power_range`,
`selbergInput_eventually`, `real_band_power` and
`real_band_three_quarters_eventually`.

[lean4export at 15f6055](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
and Nanoda 0.4.31 independently checked **73,658 declarations with
no errors** for `conclusions_of_online`. This includes the progression
estimate, the endpoint and Fourier arguments and the mean-square
transfer. Its premise was printed separately for comparison with the
imported zero theorem.

On 20 December Nanoda independently checked **208,320 declarations
with no errors** for `LFunction_eq_zero_re` from the pinned release.
The two printed zero statements agree up to bound variable names.
Both replays permitted only the three axioms above. The counts
overlap in their Lean and Mathlib dependencies.

The second check used the [low-memory exporter](SOURCES.md#optional-low-memory-export)
and the same unmodified Nanoda binary. The standard export had stalled
while growing its expression table. The first 2,808,090,624 bytes of
the new stream matched its output byte for byte. A second comparison
matched all 5,174,886,400 bytes from a run that stalled before flushing
the final buffer. The completed export contained 93,369,105 expressions
in 5,174,890,138 bytes, with SHA-256
`6db698b4475cff967fb902a5d66f0f13698b2d9e5d7a6a0bc96eafe07d30e649`.
