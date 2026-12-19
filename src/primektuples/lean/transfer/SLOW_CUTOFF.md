# An explicit cutoff for the primorial shift average

**Proved in Lean.** The function
$$
 d(x)=\left\lfloor(\log\log x)^{1/3}\right\rfloor
$$
satisfies the original [`TupleTransfer.Slow`](TupleTransfer/ShiftLimits.lean)
predicate. There is no distribution hypothesis in the theorem.
The same function works for every fixed finite pattern and every
choice of anchor.

## Using the theorem

In [the Chen package](../chen/README.md#verification) with Lean 4.32.2,

```lean
import ExplicitCutoff.Calibration

open Filter Topology Finset BitstringSieve Real TupleTransfer

example : Slow (fun x : ℕ => ⌊(log (log x)) ^ (1/3:ℝ)⌋₊) :=
  Explicit.slow

example (H : Finset ℕ) {a : ℕ} (ha : a ∈ H) :
    Tendsto (fun x : ℕ =>
      let z := ⌊(log (log x)) ^ (1/3:ℝ)⌋₊
      average H a (primorial z) (z+1) x)
      atTop (𝓝 (singularSeries H)) :=
  Explicit.averaged ha
```

Both examples are part of the [audit target](../chen/ExplicitCutoff.lean).
[Calibration](../chen/ExplicitCutoff/Calibration.lean) also proves
`Explicit.independent_limit` for the baseline, including the empty pattern.

For a finite set $H$ and $a\in H$, put $z=d(x)$, $q=\prod_{p\le z}p$,
$b=z+1$ and $m=\lfloor x/(bq)\rfloor+1$. Leave $a$ fixed and independently
replace each other offset $h$ by $h+qj_h$ for $0\le j_h<m$. The mean over
these $m^{|H|-1}$ choices of the [normalized prime tuple count](README.md#what-the-average-counts)
converges to $\mathfrak S(H)$. Eventually the offsets stay distinct and
every displacement is at most $x/b=o(x)$.

The result gives an explicit function of $x$. It does not specify a
numerical starting point for the estimates or control the single choice
with all $j_h=0$. In particular it leaves the fixed gap two open.
The [short-gap theorems](GAPS.md) concern a different average.

## One statement in two toolchains

The existing Lean 4.19.0 proof in [Diagonal](TupleTransfer/Diagonal.lean)
uses a prime number theorem for each fixed modulus to show that the
ceiling tends to infinity. The new proof uses the pinned Chen dependency
in Lean 4.32.2. Both packages compile these same sources locally.

* [ShiftCore](TupleTransfer/ShiftCore.lean) defines the residue rates,
  cells, moving windows, weighted box and baseline.
* [Patterns](TupleTransfer/Patterns.lean) identifies the box with an
  arithmetic mean of genuine `BitstringSieve.tupleCount` values.
* [ShiftLimits](TupleTransfer/ShiftLimits.lean) defines `calibrated`,
  `ceiling` and `Slow`, and proves the limits from `Slow`.

This sharing keeps the original predicate, its full quantifier order
and the arithmetic average identical. Each package retains its pinned
dependencies and builds its own compiled files.

## Proof of calibration

Write $L=\log x$ and $t=\exp((\log L)/20)$, so that $t^{20}=L$ for
large $x$. Every estimate below is simultaneous for $1\le z\le d(x)$.
Here $q,b,m$ are formed at that $z$.

### 1. Room for all the local factors

[Scale](../chen/ExplicitCutoff/Scale.lean) proves that eventually
$$
 100\le t,\qquad \log L\le t,\qquad
 b,q,(2q)^z\le t,\qquad L^{z+4}<x.
$$
Indeed $q\le 4^z$ gives $(2q)^z\le \exp(7z^2)$. Once $d(x)\ge140$,
$7z^2\le d(x)^3/20\le(\log L)/20$. This uses the upper endpoint
$d(x)$ even when the tested $z$ is small. The bound on $L^{z+4}$
gives $L^z b<m$, hence $z\le m$ and $L^k/m<1/b$ for all $k\le z$.
These are the first two clauses of `calibrated`.

### 2. From Chen’s distribution estimate to unweighted counts

[BV](../chen/ExplicitCutoff/BV.lean) combines the pinned
[`bombieriVinogradov`](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/FinalEstimate.lean)
and [`thetaStatement_of_statement`](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/PrimeWeights.lean)
at logarithmic saving $A=2$. For large $N$, the level
$\sqrt N/\log^B N$ exceeds $2\log N$. Choose the requested reduced
residue at $q$ and residue one elsewhere. A single term of the
nonnegative sum is at most the entire sum, giving
$$
 \left|\theta(N;q,r)-N/\varphi(q)\right|\le N/\log N
 \quad(1\le q\le 2\log N,\ (r,q)=1).
$$
The eventual threshold precedes both $q$ and $r$.

[Weights](../chen/ExplicitCutoff/Weights.lean) removes logarithmic
weights while retaining the outer normalization $L$. Integers up to
$x/L^2$ cost at most $x/L$ with weight $L$. Above that point and up to
$4x$, $L\le2\log n$ and $|L-\log n|\le2t$. This permits the uniform
theta bound and controls the error by a multiple of the theta sum.
In a nonunit class any prime counted divides $q$ and is at most $q$.

Put $R_q(r)=\mathbf1_{(r,q)=1}/\varphi(q)$.
[Prefixes](../chen/ExplicitCutoff/Prefixes.lean) proves for all
$N\le4x$ and $1\le q\le t$
$$
 \left|L\#\{p<N:p\equiv r\bmod q\}-N R_q(r)\right|\le x/t^{18}.
$$

### 3. Exact intervals and products

[Slices](../chen/ExplicitCutoff/Slices.lean) subtracts prefixes and
handles translation by an offset. [Intervals](../chen/ExplicitCutoff/Intervals.lean)
treats the first cell containing zero, all other cells, and the sliding
windows $\{n+qj:0\le j<m\}$. In either kind of set $S$ in class $r$,
$$
 \left||S|-x/(bq)\right|\le4,\qquad
 \left|L\sum_{y\in S}\mathbf1_{y+h\ \mathrm{prime}}
       -(x/b)R_q(r+h)\right|\le 6x/t^{18}.
$$
[Factors](../chen/ExplicitCutoff/Factors.lean) gives $|S|\ge x/(2t^2)$
and bounds the error in each normalized frequency by $t^{-14}$ in absolute
difference from the local value $v_h=qR_q(r+h)$.
Replacing the factors one at a time gives absolute error at most
$z(2q)^z t^{-14}\le t^{-12}$ in the product. No division by a local
rate is needed when a residue class is excluded.

### 4. The two averages and the full ceiling

[Averages](../chen/ExplicitCutoff/Averages.lean) bounds the error by
$t^{-10}$ per baseline cell and per anchor residue class in the box.
For the box the weight is the normalized number of anchor primes in the
class. The product estimate holds for every start in it. The two ideal
sums agree by the same finite residue count
$$
 \frac1q\sum_{r\bmod q}\prod_{h\in H}v_h
   =\mathrm{singularPartial}(H,z).
$$
There are at most $bq$ terms to estimate, and $bq/t^{10}<1/b$.
This proves the two remaining clauses for every $H\subseteq[0,z)$
and every anchor.

Finally `Explicit.calibrated_through` uses eventual monotonicity of $d$
to give, for every sufficiently large $x$,
$$
 \forall z\in[1,d(x)],\ \forall y\ge x,\quad \mathrm{calibrated}(z,y).
$$
Thus $d(x)\le\mathrm{ceiling}(x)$ eventually. Together with $d(x)\to\infty$
this proves `Explicit.slow`.

## Verification, 19 December 2026

Run `lake build ExplicitCutoff` from `primektuples/lean/chen`.
The audit checked 85 declarations in the three shared transfer modules
and 168 in the nine quantitative modules. These totals include generated
declarations. The only permitted axioms were `propext`, `Classical.choice`
and `Quot.sound`. The dependency check reached all 415 pinned Chen modules.

[lean4export v4.32.2](https://github.com/leanprover/lean4export/tree/86e4a339507466921dc8c5417c8cb1de1ce7df60)
exported all 53 public theorems in the nine new proof modules with
their dependencies. Nanoda 0.4.31 checked **78,801 declarations with
no errors**. All 53 names appeared in its output. The
[verification script](../chen/verify.py) includes this replay separately
from the shifted-pair proofs.

The full [Chen verification script](../chen/verify.py) passed both
independent replays and all four upstream audits. The original
[transfer build](README.md#build-and-verification) also passed its
Lean 4.19.0 audit of 1,477 theorem declarations. The two audit counts
overlap because the packages share sources.
