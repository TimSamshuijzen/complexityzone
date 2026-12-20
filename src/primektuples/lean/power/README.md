# A fixed power range for the mean square over gaps

[PowerRange.lean](PowerRange.lean) assembles the proof on Lean 4.33.1.
In the namespace `TupleTransfer.MeanSquare` the theorem `power_range`
has type [Conclusions](PowerRange/Transfer.lean). It gives all of the
following without a hypothesis on short intervals.

* `selbergInput_eventually` proves the reduced-class variance estimate at
  the single length $Y=\lfloor N^{2/3}\rfloor$ for all sufficiently large $N$.
* `real_band_power` proves `RealBandBound x H` eventually for every
  $H\ge 16(2x)^{2/3}\log^{32}(2x)$. In particular,
  `real_band_three_quarters_eventually` allows every $H\ge x^{3/4}$.
* `power_range.mean_square` gives the Hardy–Littlewood mean-square
  limit for any $H(x)$ eventually between the first threshold and $x$.
  The average is over $1\le h\le H(x)$, with the original
  `BitstringSieve.tupleCount` and `BitstringSieve.singularSeries`.
* `power_range.relative` bounds the mean square of the **relative** error
  over positive even gaps by $C(\log\log x/\log x)^2$ uniformly
  in that same range.

These are results for averages. The exceptional set can contain a
prescribed gap such as two.

**Dependency.** The proof uses the Riemann hypothesis for Dirichlet
$L$-functions ([Dirichlet GRH](../DIRICHLET_BOUNDS.md#1-which-result-is-available)):
every zero of $L(s,\chi)$ with $0<\Re s<1$ has $\Re s=1/2$. This
project proves the implication `conclusions_of_online` from that
statement, which Lean calls `OnLine`. It does not prove the statement.
`power_range` takes it from the theorem `LFunction_eq_zero_re` of an
[external Lean proof](SOURCES.md#dirichlet-l-functions).

## How the proofs fit

The [endpoint proof](../chen/MeanSquare/EndpointCancellation.lean)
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
proof as `Fact RootBound`. The instance is constructed locally in
`conclusions_of_online`. The declarations in `Conclusions` are formed
outside that instance's scope. All steps from L-functions to prime pairs
are checked in the same Lean environment.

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
command for two independent kernel checks. They cover
`conclusions_of_online` and `LFunction_eq_zero_re` separately. The last
application and projections are checked by Lean. The second export is
large and can require substantially more memory than the ordinary build.

## Verification record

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
