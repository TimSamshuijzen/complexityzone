# A candidate explicit cutoff for the shift average

**Paper calculation.** This note addresses the separate `Slow` question
in [item 3 of the brief](../../review/BRIEF.md#3-averages-over-gaps).
The [prime-pair gap bounds](GAPS.md) are proved in Lean independently.
The following transfer between toolchains has yet to be formalized.

For large $x$ consider
$$
 d(x)=\left\lfloor(\log\log x)^{1/3}\right\rfloor.
$$
[Diagonal](TupleTransfer/Diagonal.lean) requires $d(x)\to\infty$ and
eventually $d(x)\le\mathrm{ceiling}(x)$. To prove the second assertion
one must verify `calibrated z y` for **all** $1\le z\le d(x)$ and
**all** $y\ge x$. It suffices to do the calculation below at $x$,
uniformly for $1\le z\le d(x)$, since $d$ is eventually nondecreasing
and $d(x)\le x$.

## What the pinned dependencies supply

* The Lean 4.19.0 transfer uses
  [`Multisets.progression_count`](../../../multisets/lean/Multisets/PrimeProgressions.lean)
  and [the pinned Wiener–Ikehara theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/426b540a86d5b4a103cec5528e68168ea172da66/PrimeNumberTheoremAnd/Wiener.lean).
  Its limit is for a fixed modulus. It gives no rate as the modulus grows.
* In the separate Lean 4.32.2 [Chen build](../chen/README.md), combine
  [`bombieriVinogradov`](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/FinalEstimate.lean)
  with [`thetaStatement_of_statement`](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/PrimeWeights.lean)
  in `Chen.BombieriVinogradov`. For $A=3$ this gives constants $B,C>0$
  and, eventually for every $T$ and every $Q\le\sqrt T/\log^B T$,
  $$
  \sum_{q\le Q}\left|\theta(T;q,a_q)-T/\varphi(q)\right|
     \le CT/\log^3 T
  $$
  for any choice of one reduced residue $a_q$ per modulus. Each summand
  is nonnegative. Taking $Q=q$ and choosing the desired residue there
  gives a uniform bound for that single term.

## From logarithmic weights to counts

Put $L=\log x$. Uniformly for $q\le L$, every residue $r$ modulo $q$
and every interval $I\subseteq[0,3x]$, the preceding input gives
$$
 L\#\{p\in I:p\equiv r\bmod q\}
   =|I|\,R_q(r)+O(x\log L/L),
 \qquad
 R_q(r)=\frac{\mathbf 1_{(r,q)=1}}{\varphi(q)}.
$$
Here $|I|$ denotes length. For a unit class use the theta bound at
integer endpoints $x/L^3\le T\le 3x$. Throughout this range
$\log T$ is comparable to $L$ and the permitted level exceeds $L$
for large $x$. Numbers below $x/L^3$ cost $O(x/L^2)$ even if every
one is counted with weight $L$. Above that point $|\log p-L|=O(\log L)$,
and there are $O(x/L)$ primes by the same theta bound at $3x$ with
$q=1$. Subtracting two prefix estimates proves the claim, including
rounding at the endpoints. In a nonunit class any prime counted divides
$q$, so the trivial error $qL$ suffices.

## Uniformity over patterns and anchors

Write $b=z+1$, $q=z\#$, $m=\lfloor x/(bq)\rfloor+1$ and $k=|H|\le z$.
The crude inequality $q\le z!$ is enough, since uniformly in $z$,
$$
 (2q)^{z+2} b^3=L^{o(1)}
$$
by $z^2\log(z+2)=o(\log L)$. In particular $q\le L$, $m\ge z$ and
$L^k/m<1/b$ for large $x$.

For a start in class $r$ define $v_h=qR_q(r+h)$. In any
[baseline cell](TupleTransfer/Baseline.lean) of length $x/b$ in this
class the number of starts is $x/(bq)+O(1)$. Applying the interval
estimate after translation by $h$ gives
$$
 L\,\mathrm{freq}(\mathrm{cell},h)
   = v_h+O(bq\log L/L).
$$
The same estimate holds for every [moving factor](TupleTransfer/Box.lean)
at a start $n\equiv r$. The translated progression consists of the
class $r+h$ in $[n+h,n+h+x/b]$, with exactly $m$ possible starts.
All these intervals are inside $[0,3x]$.

Each ideal factor is at most $q$. Replacing at most $z$ factors one at a
time costs at most $O(z(2q)^z bq\log L/L)=L^{-1+o(1)}$. This is an
absolute error even if an ideal factor vanishes. The baseline weights
sum to $(x+1)/x$, and the anchor weights $L\,\mathbf 1_{n+a\ \mathrm{prime}}/x$
in the box sum to $O(1)$ by the interval estimate at modulus one.

For the baseline the total cell weight in class $r$ is $1/q+O(b/x)$.
For the box the total anchor weight in class $r$ is
$R_q(r+a)+O(\log L/L)$ by the interval estimate. Thus both expressions
equal
$$
 \frac1q\sum_{r\bmod q}\prod_{h\in H} v_h
   +O(L^{-1+o(1)})
 =\mathrm{singularPartial}(H,z)+O(L^{-1+o(1)}).
$$
The errors here include summing the weight errors over $q$ classes
and multiplying by at most $q^z$. The exact identity is the residue
count used in `sum_rates` and `baseline_fixed`. The bounds hold for each
pattern and each anchor with the same constants, so no sum over patterns
is needed. Both errors are eventually less than $1/b$, as required by
`calibrated`. This also covers the empty pattern, with no anchor test.

The remaining Lean work is to bring the uniform interval estimate and
the finite transfer estimates into one toolchain and prove the four
clauses of `calibrated` there. No explicit cutoff is assumed in the
audited theorems.
