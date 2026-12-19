# Two primes in an admissible tuple

This is a separate Lean 4.33.1 package. It builds the project's own
[definitions of admissibility](../BitstringSieve/Counting.lean) and
[prime tuples and windows](../BitstringSieve/Main.lean) from the parent
directory. Its Lake manifest and compiled objects stay separate from the
4.19.0 project and the 4.32.2 Chen package.

## Statements

Let $H$ be a finite set of natural number offsets. Admissibility means
that for each prime $p$ the offsets occupy fewer than $p$ residue classes.
All the results below concern ordinary primes.

| Lean theorem in `TupleGaps` | Conclusion |
|---|---|
| `two_primes` | If $H$ is admissible and has at least 50 offsets, arbitrarily large translates contain at least two primes. |
| `some_pair` | For one fixed pair $a<b$ in that $H$, both $n+a$ and $n+b$ are prime for arbitrarily large $n$. |
| `some_gap` | There is a fixed $1\le d\le246$ with infinitely many primes $p$ for which $p+d$ is prime. |
| `some_pair_windows`, `some_gap_windows` | The same witnesses satisfy the paper's `WindowSupply`. |
| `multiple_gap` | For every $D\ge1$, at least one of $2D,4D,\ldots,246D$ is such a recurring difference. |
| `gap_count`, `positive_density`, `window_density` | The finite bound and lower natural density below hold for recurring differences and their windows. |

The choice of the two offsets is existential. The result gives no
particular value of $d$, so it leaves the twin prime conjecture open.
The primes can have other primes between them. The density concerns
differences $d$, and gives no frequency estimate for starts at a fixed
$d$. These differences are called **weak Polignac numbers**. Positive
lower density is known. See [Hanson](https://arxiv.org/abs/1501.06690)
for this version and [Pintz, Theorem 1](https://arxiv.org/pdf/1305.6289#page=3)
for the stronger version requiring consecutive primes.

Run Lean in this directory.

~~~lean
import TupleGaps

open BitstringSieve

example {H : Finset ℕ} (ha : BitstringSieve.Admissible H) (hk : 50 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ InfinitelyManyPrimeTuples {a, b} :=
  TupleGaps.some_pair ha hk

#check TupleGaps.two_primes
#check TupleGaps.some_gap_windows
#check TupleGaps.positive_density
~~~

## How the integration works

1. [Patterns.lean](TupleGaps/Patterns.lean) compares the offset image
   modulo $p$ with the finite set $\{0,\ldots,p-1\}$. It has fewer
   than $p$ elements exactly when some residue is missing. This is the
   equivalence with `Finset.Admissible` in PrimeGapsLib. Admissibility
   passes to subsets and to dilations, since multiplication maps the old
   residue image onto the new one.
2. [TwoPrimes.lean](TupleGaps/TwoPrimes.lean) uses the **general** theorem
   [Gaps246.thm_dhl](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsTheory/Gap246/Endgame/Main.lean#L39).
   It supplies both proved inputs, orders a 50-element subset of $H$,
   and transports the count of prime indices back to the original offsets.
   A bound on consecutive prime gaps alone would not give this conclusion
   about an arbitrary $H$.
3. [Recurrence.lean](TupleGaps/Recurrence.lean) applies the finite
   pigeonhole principle to arbitrarily large starts. The pair is fixed
   before quantifying over the starting bound. Translating $n$ to $n+a$
   gives the gap $b-a$.
4. [Dilation.lean](TupleGaps/Dilation.lean) applies this construction to
   positive multiples of the [reference 50-tuple](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsTheory/Gap246/Tuple/H50.lean).
   The offsets are even and their diameter is 246. This gives
   $d=D(2j)$ for some $1\le j\le123$. The choice of $j$ can depend on $D$.
   [Results.lean](TupleGaps/Results.lean) uses the existing
   `windowSupply_iff` for exactly the resulting patterns.
5. [Density.lean](TupleGaps/Density.lean) counts the distinct positive
   differences up to $X$. Write $G(X)$ for this set. Every $D$ in
   $[1,\lfloor X/246\rfloor]$ can be recovered as $d/(2j)$ from some
   $(d,j)\in G(X)\times\{1,\ldots,123\}$. Hence

$$
\left\lfloor\frac{X}{246}\right\rfloor \le 123\,|G(X)|,\qquad
\liminf_{X\to\infty}\frac{|G(X)|}{X}\ge\frac{1}{30258}.
$$

The denominator counts all positive integers. Replacing the condition
on $d$ by `WindowSupply {0,d}` gives the same finite set at every $X$.

## Analytic inputs and revisions

The [Axiom Math release](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477)
is conditional on Bombieri–Vinogradov. The dependency here is the
[integration fork](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/README.md)
at `ff4fbdcd13d9eeeba06ede80593974531dfe34b6`.

* Its [distribution theorem](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGaps/Unconditional246.lean)
  uses [Bombieri–Vinogradov at the pinned revision](https://github.com/kimihiro64/bombieri-vinogradov/blob/afbcbb5959ad22f86ede6b3a53d5d396142fd32b/BombieriVinogradov/Definitions/Statement.lean).
  The estimate uses unweighted prime counts in reduced residue classes,
  the inclusive cutoff $q\le\lfloor x^\theta\rfloor$ with $\theta<1/2$,
  and all real $x\ge3$. The [earlier literature review](../transfer/PAIR_RESULTS.md)
  lists `7a17483`. This build and audit use `afbcbb5`.
* The [certificate](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsCert/Gap246/Witness.lean) supplies
  `PrimeGaps.ExistsEpsCert 50` with $\varepsilon=1/25$. Its
  [rational inequality](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsTheory/Gap246/Sieve/Certificate/Explicit.lean#L86)
  compares the two quadratic forms. The final integer comparison uses
  `decide +kernel`.

The proof uses the distribution of actual primes in arithmetic
progressions together with the multidimensional sieve weights for 50
offsets. Matching just the bitstring's residue counts would leave the
prime distribution estimate unproved. The freedom to choose which pair
recurs is essential. The parity obstruction for a specified pair remains.

## Reproducing the checks

From this directory, with elan, Git and Python 3 installed, run

~~~sh
lake exe cache get
python3 -B verify.py
~~~

[verify.py](verify.py) builds the imported proof and the project
theorems, checks the fork's pinned package revisions and local checkouts,
then runs [Audit.lean](Audit.lean). The audit checks the main statements
with the predicates expanded. It compares declaration types with the
merged environment and rejects axioms outside `propext`, `Classical.choice`
and `Quot.sound`. The coverage here concerns modules reached by the
proof, excluding the separate challenge files.

For a separate kernel replay, build
[lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
using `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4export`
in its checkout. Supply that executable and
[Nanoda](https://github.com/ammkrn/nanoda_lib) to the verifier.

~~~sh
python3 -B verify.py --replay /path/to/lean4export /path/to/nanoda_bin
~~~

The export includes 31 named theorems with their proof dependencies.
These include the general 50-tuple theorem, both inputs, the three
unconditional 246 results in the fork, the project's window equivalence
and every theorem in `TupleGaps`. Nanoda checks the export with the
same three permitted axioms. The verifier requires a successful check
and a printed theorem for each requested name.

## Verification record, 19 December 2026

The Linux build used Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. All 16 checkouts matched
the [manifest](lake-manifest.json). PrimeGapsLib and its certificate
were built from source. The build used the Mathlib cache and the
[Linux release cache for Bombieri–Vinogradov v0.1.2](https://github.com/kimihiro64/bombieri-vinogradov/releases/tag/v0.1.2)
at the exact commit above. Lake recompiled 255 Bombieri–Vinogradov
modules, including the final prime-counting conversion. The cache
archive `bombieri-vinogradov-linux-lean-v0.1.2.tar.zst` had SHA-256
`d7caf8c95c59905f3e0c093bde71672aa381266944db89081dad90c5a8d989ec`.

The build of `TupleGaps` completed successfully (5,452 Lake jobs).
[Audit.lean](Audit.lean) accepted the expanded statements and all 31
`#print axioms` checks. It also checked the following imported modules.
Repeated names within a library have the same type at each occurrence.

| Library | Modules | Declaration entries | Distinct names |
|---|---:|---:|---:|
| PrimeNumberTheoremAnd | 84 | 2,628 | 2,628 |
| Robin1984 | 3 | 22 | 22 |
| BombieriVinogradov | 819 | 2,784 | 2,689 |
| PrimeGapsTheory | 201 | 5,035 | 5,028 |
| PrimeGapsCert | 171 | 9,582 | 9,578 |
| PrimeGaps | 2 | 7 | 7 |
| BitstringSieve | 12 | 569 | 569 |
| TupleGaps | 7 | 35 | 35 |

Nanoda 0.4.31 independently checked **93,911 declarations with no
errors** in the full export. All 31 requested theorems appeared in its
output. Only `propext`, `Classical.choice` and `Quot.sound` appeared as
axioms. This count includes the Lean and Mathlib dependencies of the
selected proofs, including dependencies loaded from caches. The table
above covers the wider axiom audit within each listed library. An
earlier standalone replay of `PrimeGaps.existsEpsCert50` checked 18,475
declarations with no errors. Its dependencies overlap the full export.

The shared proofs in [Bitmatrix](../BitstringSieve/Bitmatrix.lean),
[RowBalance](../BitstringSieve/RowBalance.lean) and
[Legendre](../BitstringSieve/Legendre.lean) now use identities supported
by both versions of Mathlib. Their definitions and theorem statements
are unchanged. A fresh Lean 4.19.0 build of `BitstringSieve.Main`
also passed, covering all twelve modules imported here.
