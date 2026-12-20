# Shifted Chen for admissible pairs

[Results.lean](ChenPairs/Results.lean) gives an unconditional fixed-pair
result. Let $H=\{a,b\}$ with $0\le a<b$ be admissible. There are arbitrarily
large starts $n$ such that $n+a$ is prime and $n+b$ is prime or a product
of **two distinct primes**. Both members are squarefree.

Write $A_{a,b}(x)$ for the number of these starts with $0\le n\le x$.
For every fixed real $c<0.335$, **for all sufficiently large integers** $x$,

$$
A_{a,b}(x) \ \ge\ c\,\mathfrak S(H)\,\frac{x}{(\log x)^2}.
$$

Here $\mathfrak S$ is the [bitstring sieve's singular series](../BitstringSieve/SingularSeries.lean).
The threshold can depend on the pair and the coefficient. The proof gives
no explicit starting value for $x$.

**Stronger result for $H=\{0,h\}$.** [The intermediate sieve sums](MARKS.md)
give the coefficient $0.3353$ with additional nonnegative terms. At gap two
this gives $0.6706$ against the twin prime constant $C_2$. In the weighted
estimate a regular semiprime with a factor below or at $x^{1/3}$ receives
half weight. If both factors exceed $x^{1/3}$ it receives the same full
weight as a regular prime. The two classes can be separated by a further
divisor test whose aggregate contribution is still unresolved.

**Factor restrictions at gap two.** [The quotient sieve](COVERAGE.md)
shows that the progressions with smaller prime factor above $x^{a(x)}$
contribute $o(x/\log^2 x)$ whenever $a(x)\to1/2$. For all sufficiently
large $x$, at least $0.003\,C_2x/\log^2x$ primes $p$ with $n=p+2\le x$
have $n$ prime or $n=qr$ with distinct primes $q<r$ and
$n^{1/10}<q\le n^{49/100}$. This still allows every such $n$ to be
composite. The proof of the [coverage equivalence](ChenPairs/Coverage.lean)
identifies the exact remaining twin prime question.

## Longer patterns

[Anchored.lean](ChenPairs/Anchored.lean) keeps the Chen conclusion at
**any prescribed admissible pair** $a<b$. For every fixed finite set
of additional offsets $H$, the same arbitrarily large starts $n$ obey

$$
1<n+h,\qquad \Omega(n+h)\le16\log\log n\quad(h\in H),
$$

where $\Omega$ includes multiplicities. Only the pair needs to be
admissible. In particular any two members of an admissible tuple can
play this role. To prescribe just a prime at $a$, use the pair
$\{a,a+2\}$ even if the second offset lies outside $H$.

The proof uses [FactorMoment.lean](ChenPairs/FactorMoment.lean).
For $1\le m\le N$ write

$$
W_N(m)=\sum_{b,d\le N,\ b^2d\mid m} b
$$

with positive indices. If $m=b^2u$ with $u$ squarefree, the divisors
of $u$ contribute $b\,2^{\Omega(u)}$. Since $2^{\Omega(b)}\le b$,
this gives $2^{\Omega(m)}\le W_N(m)^2$. Counting multiples of $b^2d$
first gives $\sum_{m\le N} W_N(m)\le N(1+\log N)^2$.

Keep Chen starts $B+\lfloor\sqrt{x}\rfloor<n\le x$. The lower bound
still supplies at least $0.1\,\mathfrak S(\{a,b\})x/\log^2 x$ of them
for large $x$. For each offset the translation $n\mapsto n+h$ is
injective into $[1,2x]$. Hence the mean total weight over the fixed
set of offsets is $O_H((\log x)^4)$, with the pair fixed. Some start
has total weight at most $(\log x)^5$. Taking logarithms and using
$x<n^2$ yields the displayed factor bound.

This bound grows with $n$. The [all-dimensional weighted theorem](../transfer/ALMOST_TUPLES.md)
gives a bound depending only on the tuple size, with no designated
prime. Combining both requirements at the same starts remains open
in this project.

## Using the theorems

Run Lean in this directory with [the pinned toolchain](lean-toolchain).

~~~lean
import ChenPairs

#check ChenPairs.shifted
#check ChenPairs.count_split
#check ChenPairs.count_lower
#check ChenPairs.infinitelyMany
#check ChenPairs.gap_two
#check ChenPairs.Anchored.with_pair
#check ChenPairs.Anchored.with_prime
#check ChenPairs.Sieve.tupleCount_weighted
#check ChenPairs.Sieve.starts_lower
#check ChenPairs.Sieve.balanced_eq_sum
#check ChenPairs.Sieve.covered_upper
#check ChenPairs.Sieve.outer_negligible
#check ChenPairs.Sieve.separated_count
#check ChenPairs.Sieve.separated_infinite
#check ChenPairs.Sieve.eventual_cover_iff
~~~

* `ChenPairs.shifted` translates the source infinitude theorem to
  ordered offsets. It allows a repeated factor at the upper offset.
* `ChenPairs.count_split` splits this package's squarefree count exactly into
  `BitstringSieve.tupleCount {a,b} x` and the starts with a product of two
  distinct primes at the upper offset.
* `ChenPairs.count_lower` proves the displayed bound for the cardinality
  of `ChenPairs.starts a b x` after removing prime squares.
* `ChenPairs.infinitelyMany` takes `BitstringSieve.Admissible H` and
  `H.card = 2`. For every lower bound on the start it gives a witness,
  identifies the least offset and proves primality there. It also gives
  squarefreeness and a bound of two on `primeFactorsList.length` at
  **each** offset. Compare the [three-factor result](../transfer/TupleTransfer/RichertPairs.lean)
  in the original build.
* `ChenPairs.gap_two` specializes the squarefree count to $\{0,2\}$.

## What was checked

The source is [lixiang90/chen_theorem at 11dcca8](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal).
The [two shifted theorems](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main.lean#L175)
quantify over **every fixed positive even** $d$. For infinitely many
primes $p$, the integer $p+d$ is prime or the product of two primes.
The count $Q_d(x)$ uses **$p\le x$**, with no bound of $x$ on $p+d$.
It is eventually at least $0.67\,C_d x/\log^2 x$.
[ChenPairs.lean](ChenPairs.lean) checks both statements with the predicates
expanded, including the endpoints and allowance of equal factors.

1. [Patterns.lean](ChenPairs/Patterns.lean) proves that a pair is admissible
   exactly when $d=b-a$ is even. For each prime the two residues coincide
   precisely when it divides $d$. The [source predicate](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Defs.lean#L35)
   is equivalent to $m>1$ and $\Omega(m)\le 2$, counting multiplicities.
   This excludes the empty factor lists for zero and one.
2. Translating $p$ to $n=p-a$ discards at most $a$ values with $p<a$.
   Every nonsquarefree upper member is $q^2$ for some prime $q$, and each
   $q$ determines at most one $p$. The finite estimate is
   $Q_d(x)\le A_{a,b}(x)+a+\lfloor\sqrt{x+b}\rfloor+1$.
   [Loss.lean](ChenPairs/Loss.lean) proves that the loss is $o(x/\log^2 x)$.
3. [Normalization.lean](ChenPairs/Normalization.lean) compares the actual
   products. Once the cutoff covers $d$, each odd prime dividing $d$
   changes the two-residue factor to a one-residue factor. The finite
   product ratio to gap two is $\prod_{p\mid d,\ p>2}(p-1)/(p-2)$.
   The two definitions of the twin constant have identical finite
   products, hence identical limits. This proves $\mathfrak S(H)=2 C_d$.
4. The quantitative theorem absorbs the loss using the strict slack in
   $c<0.335$. A positive lower bound growing to infinity supplies starts
   beyond every fixed bound.

**Parity check.** [Partition.lean](ChenPairs/Partition.lean) proves that
$A_{a,b}$ adds prime pairs and prime–semiprime pairs. Each start counts
once regardless of the ordering of the two prime factors.
The inequality permits all of its guaranteed mass in the second summand.
It does not prove infinitely many twins or settle the
[fixed-gap hypothesis](../transfer/PAIR_RESULTS.md).

At $x=100000$, a finite check gives $Q_2=4234$. Removing 27 prime squares
leaves 4207 starts, of which 1224 have two prime members. For $\{21,31\}$,
$Q_{10}=5143$. Six starts are lost below $p=21$, two are gained with
$x<p\le x+21$, and there are no squares, giving 5139 starts. These examples
check the conventions only.

## Explicit cutoff for the shift average

The separate [`ExplicitCutoff` target](ExplicitCutoff.lean) uses the
verified Bombieri–Vinogradov theorem for prime logarithmic weights.
It proves [`TupleTransfer.Explicit.slow`](ExplicitCutoff/Calibration.lean)
for $d(x)=\lfloor(\log\log x)^{1/3}\rfloor$ and applies it to the
arithmetic mean of the shifted tuple counts for every fixed pattern
with a chosen anchor. See the [proof and verification record](../transfer/SLOW_CUTOFF.md).
This result is independent of the shifted-pair lower bound.

## Hardy–Littlewood for almost all gaps

[MeanSquare](MEAN_SQUARE.md) uses the same pinned distribution
theorem and a [source port of Vaughan's estimate](MeanSquare/Vaughan/SOURCES.md).
For the unweighted count of prime pairs with smaller prime at most $x$,
the relative mean square over even gaps through $H$ is
$O((\log\log x/\log x)^2)$ uniformly for $x/(\log x)^A\le H\le x$
for every fixed nonnegative integer $A$. The [nearby-frequency
argument](SHORT_WINDOWS.md) also gives the rate on any selection
of at least $x/(\log x)^A$ even gaps through $x$. The result is
unconditional. A prescribed gap can stay exceptional.

The [direct prime-error estimates](PRIME_BANDS.md) hold for every
band width. The power bound is linear in the width, with a further
logarithmic saving for the imaginary part. The [real cross term with
the singular series](ADAPTIVE_WINDOWS.md) gives the same relative
mean-square rate down to a single data-dependent endpoint $H_0$.
It satisfies $H_0(x)(\log x)^A/x\to0$ for every fixed natural $A$.
The proof also gives a sufficient cutoff using only single-prime
counts in progressions.

[Separating rational frequencies](POWER_WINDOWS.md) raises the
unconditional width certified by the progression data from $k^7$ to
$k^{43}$. A second cutoff uses root-mean-square prefix errors only
for $q\le\log^{32}(2x)$. [EndpointCancellation](MeanSquare/EndpointCancellation.lean)
proves that a square-root progression estimate implies the required
short-interval variance bound. The [Lean 4.33.1 package](../power/README.md)
derives that estimate from the Riemann hypothesis for Dirichlet
$L$-functions, which it imports from an external Lean proof. The
[local large sieve](../power/ROOT_BANDS.md) extends the real-band
estimate to $H\ge\sqrt{2x}\log^{19}(2x)\log\log(2x)$ with this same input.
For the mean-square limit and relative rate one also requires $H\le x$.

## Verification

This is a separate Lake package. It builds seven of the parent's
`BitstringSieve` modules from the same source with Lean 4.32.2.
The parent and [transfer](../transfer/README.md) keep Lean 4.19.0 and
their dependency manifests. The unchanged `tupleCount` definition moved
from `Main.lean` to [Counting.lean](../BitstringSieve/Counting.lean)
so both builds can use it. Compiled modules stay in separate `.lake`
directories. No imported binary crosses the toolchain boundary.
Keep the sibling `../transfer/TupleTransfer` directory in the checkout.
The cutoff target compiles `ShiftCore.lean`, `Patterns.lean` and
`ShiftLimits.lean` there from the same sources as the 4.19.0 build.
To build and audit just that result run `lake build ExplicitCutoff`.
For the almost-all theorem run `lake build MeanSquare`.

From this directory, with Git, elan and Python 3 installed, run

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The [manifest](lake-manifest.json) pins Chen to
`11dcca8fc3ab340358503278c46d72aef072a6e7` and Mathlib to
`905b95818eb32af7874a58b427f50c1711a5e96c`.
The cache command fetches Mathlib artifacts. [verify.py](verify.py)
builds Chen and the integration, compares the checkout revisions and
tracked files, checks upstream module coverage and runs the four upstream
audits. The bridge, cutoff and mean-square audits run in the Lake build. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted.

For a separate kernel check, build [lean4export v4.32.2](https://github.com/leanprover/lean4export/tree/v4.32.2)
and supply it and [Nanoda](https://github.com/ammkrn/nanoda_lib) as executables.

~~~sh
python3 -B verify.py --replay /path/to/lean4export /path/to/nanoda_bin
~~~

The optional step exports the two shifted theorems and thirty-six bridge
theorems with their transitive proof dependencies. It separately exports
53 public theorems from the cutoff proof and 123 from the mean-square
proof, including the ported exponential-sum bound. Nanoda checks all three exports
with the same axiom allowlist. The script also checks that the
external checker printed each requested theorem.

### Verification record, 19 December 2026

The pinned Chen project was compiled from source on Linux with Lean
4.32.2. The dependency check reached all 415 modules from the public
entry point. All four upstream audits passed. The separate bridge audit
checked each imported type against the merged environment, then collected
axioms once per name within each library.

| Library | Module entries | Distinct names |
|---|---:|---:|
| ChenTheorem | 9,576 | 9,571 |
| BitstringSieve | 375 | 375 |
| ChenPairs | 303 | 303 |

Five names occur twice in the Chen modules. Three are equation lemmas
and two are monotonicity lemmas for the continuous sieve errors. All five
pairs have identical types. The distinct Chen count agrees with
[AuditAll.lean](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/AuditAll.lean).

[lean4export at 86e4a33](https://github.com/leanprover/lean4export/tree/86e4a339507466921dc8c5417c8cb1de1ce7df60)
exported the 38 selected theorems. Nanoda 0.4.31 checked **83,982
declarations with no errors**. That count includes dependencies from
Lean and Mathlib. The replay covers the selected proofs, while the
library-wide checks above concern axiom use. The original 4.19.0
package also passed a fresh `lake build BitstringSieve.Main` covering
all twelve source modules through that target.

The [mean-square audit](MeanSquare.lean) separately checked 1,322 local
declarations, including 1,156 theorem declarations. These counts include
the ported proofs and generated lemmas. The independent replay of all
129 selected mean-square theorems with their dependencies checked
**80,090 declarations with no errors**. The three standard axioms above
were the only ones present. The latest check ran `lake build MeanSquare`.
The [power-range check](../power/README.md#verification-record) uses a
separate toolchain.
