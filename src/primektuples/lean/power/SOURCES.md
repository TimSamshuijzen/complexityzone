# Source and dependency record

## Arithmetic progressions

[AP/Progression.lean](AP/Progression.lean) is a port of
[GrhProgressionError.lean at d59ba60](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d59ba60b564296e335e7587f40797a2f742fa8ce/lean/Conjectures/Goldbach/GrhProgressionError.lean)
from CGandGameEngineLearner/goldbach-proofs, under the
[Apache 2.0 license](AP/LICENSE). The upstream file's SHA-256 is
`c068ac8761ef5ef9c7fe3111830f3956f806bf88445924acbc7dcb0fb900e7c5`.
Only the single theorem file is used. It imports Mathlib.

The local Lean 4.33.1 port adds two imports and adjusts names and proof
steps for conditionals, finite products, logarithmic derivatives,
complex powers, analytic orders and integrability. It compares finite
sums on the union of their supports and proves the needed analyticity
of a divided difference locally. The statement of
`Conjectures.Goldbach.GrhProgressionError` is unchanged.

## Dirichlet L-functions

The power range uses the Riemann hypothesis for Dirichlet
$L$-functions: every zero of $L(s,\chi)$ with $0<\Re s<1$ has
$\Re s=1/2$. This project does not prove that statement. It imports
an external Lean proof of it. See
[which result is available](../DIRICHLET_BOUNDS.md#1-which-result-is-available).

The external Lake dependency is [grh-port at 88a6922](https://github.com/luizfneves404/grh-port/tree/88a692271d095487f7baff924376d13a45ad551d).
It credits the proof to Levent Alpöge with Claude and the Lean 4.33.1
port to luizfneves404 with Claude. See its
[attribution](https://github.com/luizfneves404/grh-port/blob/88a692271d095487f7baff924376d13a45ad551d/ATTRIBUTION.md)
and [notice](https://github.com/luizfneves404/grh-port/blob/88a692271d095487f7baff924376d13a45ad551d/NOTICE).
The imported declaration is
[`LFunction_eq_zero_re`](https://github.com/luizfneves404/grh-port/blob/88a692271d095487f7baff924376d13a45ad551d/src/Main.lean),
with the type
[`DirichletLZerosOnLine`](https://github.com/luizfneves404/grh-port/blob/88a692271d095487f7baff924376d13a45ad551d/src/Statements.lean).
The proof uses the result for all Dirichlet characters, including
imprimitive characters. The Riemann zeta statement alone would leave
nonprincipal characters untreated.

The optional [compiled release](https://github.com/luizfneves404/grh-port/releases/tag/oleans-88a692271d09)
contains 803 modules. The archive SHA-256 is
`364da7f0cd00fda14af37ce4aaccce98959ccc08e26347755f1af4000d757397`.
Both dependencies use Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` in this build.

## Shared argument

[prepare.py](prepare.py) copies the dependency closure of
[EndpointCancellation](../chen/MeanSquare/EndpointCancellation.lean)
and [RootBound](../chen/MeanSquare/RootBound.lean) into a generated
directory. The original [Vaughan source record](../chen/MeanSquare/Vaughan/SOURCES.md)
applies. The only change there makes `Circle.norm_coe` explicit.
For the local distribution input, [AP/Prefix.lean](AP/Prefix.lean)
uses the same prime sum as
[Chen's PrimeWeights](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/PrimeWeights.lean).
The proof of the prefix estimate is derived from the new root bound.
The script passes that bound as a section instance to theorems depending
on the distribution module. The final statement and its proof have no
such parameter. The seven BitstringSieve modules are read directly from
the parent directory.

[BandRows](PowerRange/BandRows.lean) adapts the difference-sum proof
in [ExponentialSums](../chen/MeanSquare/Vaughan/ExponentialSums.lean)
to a nonnegative real truncation height. The logarithmic block count in
[BandVaughan](PowerRange/BandVaughan.lean) uses the same source.
These fragments are copyright (c) 2026 Abdulrahman Diaa, under
[Apache 2.0](../chen/MeanSquare/Vaughan/LICENSE).
See also the [notice](../chen/MeanSquare/Vaughan/NOTICE).

## Optional low-memory export

The [patch](expr-table.patch) applies to
[lean4export at 15f6055](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
under [Apache 2.0](AP/LICENSE). It replaces the growing expression
hash map with a fixed table of $2^{27}$ slots. Lookups check expression
equality, including when hashes collide. Expression numbers still follow
first encounter in the traversal. The patch flushes the completed
export and exits after all requested declarations have been written. This avoids traversing tens of millions
of pointers to release the table before the last buffer reaches disk.
Only the exporter uses the table. It helps serialize the larger proof
on memory-constrained machines. The ordinary exporter can also be used.

To reproduce the modified exporter on Linux from this directory, choose
a fresh checkout location outside the project.

```sh
patch_file="$PWD/expr-table.patch"
git clone https://github.com/leanprover/lean4export.git /path/to/lean4export
cd /path/to/lean4export
git checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
git apply "$patch_file"
lake +leanprover/lean4:v4.33.1 build lean4export
```

The executable is `.lake/build/bin/lean4export`. Use the same Lean
version for the exporter and the modules being exported.
