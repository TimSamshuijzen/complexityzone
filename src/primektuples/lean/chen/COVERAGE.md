# Coverage by the larger prime divisors at gap two

Put $n=p+2$ and $A(x)=C_2x/\log^2 x$, where $C_2$ is the twin prime
constant. Use the [regular primes and marks](MARKS.md) at scale $x$.
Write $U$ for the unmarked regular primes and $T$ for the number of
prime pairs among them. For a prime $x^{1/3}<q\le\sqrt x$, put

$$
P_q=\{p\in U:q\mid p+2,\ q^2\le p+2\},\qquad
B(Q)=\sum_{q\in Q}|P_q|.
$$

The sets $P_q$ are disjoint. Together they contain exactly the $B$
regular unmarked primes with a composite neighbour. In particular,
$\lvert U\rvert=T+B$. See [Progressions.lean](ChenPairs/Progressions.lean).

**What the new bound rules out.** If the lower endpoint of a band is
$x^{a(x)}$ with $a(x)\to1/2$, its contribution to $B$ is $o(A(x))$.
Even discarding every $q>x^{0.48995}$ leaves a positive lower bound in
Chen's weighted count. That count includes the singly marked semiprimes.
The two conclusions concern different populations.

**What remains open.** [Coverage.lean](ChenPairs/Coverage.lean) proves
that eventual equality $\lvert U\rvert=B$ is equivalent to finiteness of the set
of twin primes. Indeed, each sufficiently large twin pair occurs in $U$
at the cutoff $x=p+2$. Conversely, the condition $p>x^{0.9}$ eventually
removes any fixed finite list. Proving strict inequality for arbitrarily
large cutoffs would prove the twin prime conjecture.

## 1. Sieve the quotient

For $p\in P_q$, the original exclusions and the absence of marks force
every prime factor of $n$ to exceed $x^{1/3}$. Thus $n$ has at most
two prime factors. Squarefreeness and $q^2\le n$ force

$$
p+2=qr,\qquad q<r\le y=\lfloor x/q\rfloor,\qquad r\ \text{prime}.
$$

For each fixed $q$ the map $p\mapsto r$ is injective. To retain some of
the primality information on $p$, put $z=\lfloor y^{1/5}\rfloor$ and let
$M$ be the product of the odd primes up to $z$. All are smaller than $q$.
Choose $H$ with $qH\equiv-2\pmod M$. Then $(H,M)=1$ and

$$
q(r+H)\equiv p\pmod M.
$$

Since $p$ is prime and exceeds $z$, we have $(r+H,M)=1$.
[Quotient.lean](ChenPairs/Quotient.lean) proves the resulting upper bound

$$
|P_q|\le \#\{r\le y:r\ \text{prime},\ (r+H,M)=1\}.
$$

This is the relaxation in the proof. The right side allows small $r$
and composites $qr-2$ with no small odd prime factor. The benefit is
that the prime being counted is now $r$. A sieve divisor $d\mid M$
costs just one reduced residue class modulo $d$. Sieving the original
$p$ in its progression would use modulus $qd$.

## 2. A uniform estimate for the translated prime sequence

[Uniform.lean](ChenPairs/Uniform.lean) proves that for all sufficiently
large $y$, **simultaneously for every** $H$ coprime to $M$, the last
count is at most $8.05\,A(y)$. The threshold is independent of the size
of the representative $H$. Here are the inputs at the pinned revision.

* The [finite translated Rosser bound](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/ShiftedPrimeSequence.lean#L96)
  bounds the sum of $\log r$ by $y$ times an upper sieve polynomial plus
  a sum of progression errors. The [reduced residue estimate](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/PrimeWeights.lean#L171)
  allows any residue function. The [proved Bombieri–Vinogradov theorem](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/FinalEstimate.lean#L251)
  thus makes the error at most $Cy/\log^2 y$ for the chosen level
  $D=\lfloor y^{0.499}\rfloor$.
* The sieve parameter $s=\log D/\log(z+1)$ tends to $2.495$.
  The [calibrated upper polynomial](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/CalibratedRosserBounds.lean#L10)
  is bounded by the density product times $2e^\gamma/s+0.001e^\gamma$.
  The [product over odd primes](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/DensityInterval.lean#L38)
  multiplied by $\log y$ tends to $10e^{-\gamma}C_2$.
* To remove the logarithmic weights, bound the count below
  $Y=y/\log^4 y$ by $\lceil Y\rceil$ and divide the weighted bound by
  $\log Y$. The normalized upper expression tends to
  $4/0.499+0.01<8.05$ in units of $A(y)$.

The floor in $y$ matters when $q^2$ is near $x$.
Uniformly $\lfloor\sqrt{x}\rfloor\le y\le x/q$, so eventually
$\log y\ge0.499\log x$. Since $8.05/0.499^2<32.5$,
[Edge.lean](ChenPairs/Edge.lean) gives, for any subset $Q$ of the eligible
moduli, even one chosen using the counts,

$$
B(Q)\le 32.5\,A(x)\sum_{q\in Q}\frac1q.
$$

For fixed $0<a\le1/2$, write $B_{>a}$ for the count restricted to
$q>x^a$. The [prime reciprocal interval limit](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma8/PrimeReciprocal.lean#L1243)
now gives $B_{>a}\le k A(x)$ eventually for every
$k>32.5\log((1/2)/a)$. For $a(x)\to1/2$, compare with a fixed $a<1/2$
as close to $1/2$ as desired. This proves the vanishing contribution
even when the lower endpoint moves, for example $\sqrt{x}/\log^b x$
for fixed $b>0$. This estimate is relative to $A(x)$. It does not
require or give a positive lower bound for $\lvert U\rvert/A(x)$.

## 3. A consequence for prime neighbours with two factors

Take $a=0.48995$. The elementary inequality $\log u\le u-1$ gives

$$
32.5\log((1/2)/a)\le32.5((1/2)/a-1)<0.667.
$$

Subtract this band from the [weighted lower bound](ChenPairs/Weighted.lean).
With $L$ the singly marked semiprime count, $D_{\rm corr}$ the nonnegative
[correction surplus](MARKS.md), and $B_{\le a}=B-B_{>a}$, the result is

$$
 T+B_{\le a}+L/2\ \ge\ 0.0036\, A(x)+D_{\rm corr}/2.
$$

[Separated.lean](ChenPairs/Separated.lean) removes dependence on the
sieve scale from the factor restrictions. Let $N(x)$ count primes $p$
with $n=p+2\le x$ and either

* $n$ prime, or
* $n=qr$ with primes $q<r$ and $n^{1/10}<q\le n^{49/100}$.

Then for all sufficiently large $x$,

$$
 N(x)\ \ge\ 0.003\,A(x)+(D_{\rm corr}+L)/2.
$$

Indeed $p\ge x/\log^4x$ implies $\log n\ge0.9999\log x$ eventually,
and $0.48995<0.49\cdot0.9999$. The initial exclusions give $q>x^{1/10}$
and $n\le x$. The omitted small primes cost at most $0.0006 A(x)$
eventually. The Lean predicate uses $n<q^{10}$ and $q^{100}\le n^{49}$
and the infinitude result supplies a witness beyond every fixed bound.
None of the asymptotic bounds specifies an effective starting cutoff.

## 4. Why full coverage is still possible in the inequalities

The bound has the right order for a thin band. On the full interval it
allows about $32.5\log(3/2)=13.18$ units of $A(x)$. More importantly,
it bounds the progressions separately while the lower estimate includes
$L/2$. It cannot compare $B$ to the actual total $\lvert U\rvert$ sharply enough.

Here is a test of the inequalities on abstract nonnegative counts.
Give each prime $x^{0.35}<q\le x^{0.45}$ mass $12A(x)/q$, give every
other modulus zero, and set $\lvert U\rvert=B$, $T=L=0$. This fits even the
$8.05\,A(\lfloor x/q\rfloor)$ individual bounds for large $x$, since
$8.05/(1-0.35)^2>12$ with room for rounding. The resulting total tends
to $12\log(9/7)>3$ in units of $A(x)$. Taking $S=B$ and the other
sieve counts $M,E,F,J,\Omega$ of [the accounting identities](MARKS.md)
zero satisfies both identities and their displayed lower bounds.
Here $M$ denotes the mark count in those identities.

This example tests only those count inequalities. It makes no claim
that primes realize the assigned masses. It shows why simply adding the
new upper bounds to the weighted count cannot force a twin. The new
estimate eliminates concentration at the endpoint. The unresolved
comparison involves the interior moduli and the composite values of
$qr-2$ admitted by the relaxed sieve. A stronger estimate would need
to control their contribution while keeping the same set $U$ in view.

## 5. Finite checks

Run `python -B checks/chen_coverage.py` from the parent Lean directory.
The [script](../checks/chen_coverage.py) enumerates the original
progressions and independently generates their members as $qr-2$.
It checks disjointness and the shifted sieve for every candidate.
The outer column uses $q^{20000}>x^{9799}$. The sifted column sums the
relaxed counts from Section 1 over the moduli, with multiplicity.
$N(x)$ includes primes below the regular window.

| $x$ | $\lvert U\rvert$ | $T$ | $B$ | Outer | Sifted | $N(x)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 10,201 | 154 | 104 | 50 | 0 | 635 | 632 |
| 100,000 | 1,174 | 737 | 437 | 2 | 3,336 | 3,877 |
| 1,000,000 | 8,969 | 5,573 | 3,396 | 36 | 24,409 | 24,275 |

These are checks of the finite sets and endpoints. The asymptotic
estimates come from the Lean proofs.
