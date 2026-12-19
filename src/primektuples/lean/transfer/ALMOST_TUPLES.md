# Almost primes in every fixed admissible pattern

Let $H$ be a finite set of natural number offsets, $k=|H|$, and let
$\Omega(m)$ count prime factors with multiplicity. For every prime $p$,
assume that $H$ misses at least one residue class modulo $p$.

**For arbitrarily large starts $n$, the product $\prod_{h\in H}(n+h)$
is squarefree and each member is greater than one with**

$$
\Omega(n+h) \le \left\lfloor\frac{9k+7}{4}\right\rfloor.
$$

All the members can also avoid every prime up to any prescribed bound
$z$. The same $n$ works for every offset. Both $H$ and $z$ are fixed
before choosing $n$. The empty pattern is included, with product one.

| Number of offsets | Direct sieve bound per member | Weighted bound per member |
|---:|---:|---:|
| 2 | 13 | 6 |
| 3 | 19 | 8 |
| 4 | 25 | 10 |
| 5 | 31 | 13 |
| 10 | 61 | 24 |

For pairs the [separate two-dimensional estimate](PAIR_RESULTS.md)
still gives **three** per member, and [Chen's theorem](../chen/README.md)
gives a prime and a squarefree product of at most two primes. For a
singleton the project already proves infinitude of primes. The table
records what the uniform argument itself gives.

This is a formal bound in the project's sieve. Published results are
stronger. For example, [Maynard's triple theorem](https://arxiv.org/abs/1205.5021)
gives seven factors in the **entire product** for three linear forms.
It is not an input here.

## Lean statements

From the [transfer package](README.md#build-and-verification), import
the following modules with Lean 4.19.0.

~~~lean
import TupleTransfer.RichertTuples

open BitstringSieve TupleTransfer.Lower

#check infinitelyMany_bounded_factors
#check Richert.Tuples.count
#check Richert.Tuples.infinitelyMany_squarefree_product

example {H : Finset ℕ} (ha : Admissible H) :
    ∀ B : ℕ, ∃ n ≥ B, ∀ h ∈ H, 1 < n+h ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ (9*H.card+7)/4 :=
  Richert.Tuples.infinitelyMany ha
~~~

For example, the same start works for $n$, $n+2$ and $n+6$. For primes
above three there are too few offsets to cover all residues. Lean
checks the remaining two primes directly.

~~~lean
example (B : ℕ) :
    ∃ n ≥ B, ∀ h ∈ ({0,2,6} : Finset ℕ), 1 < n+h ∧ Squarefree (n+h) ∧
      (n+h).primeFactorsList.length ≤ 8 := by
  have ha : Admissible {0,2,6} := by
    intro p hp
    have hu := (nu_le_card {0,2,6} p).trans (show ({0,2,6} : Finset ℕ).card ≤ 3 by decide)
    have hl := hp.two_le
    by_cases h : 3 < p
    · exact hu.trans_lt h
    interval_cases p <;> decide
  exact Richert.Tuples.infinitelyMany ha B
~~~

## Direct bound

[AlmostTuples](TupleTransfer/AlmostTuples.lean) uses
[the uniform lower bound](TupleTransfer/UniformLower.lean).
Write $e=6k+1$ and choose $a=1/(e+1/2)$. The cutoff
$u=\lfloor x^a\rfloor$ has $ea<1$. For $k>0$ the lower sieve then
supplies a positive fraction of $E=(x+1)\rho_H(u)$, which tends to
infinity. Also $(e+1)a>1$, so eventually $u^{e+1}>x+\max H$.
A surviving member with $e+1$ prime factors would exceed this upper
limit on its size. This gives $6k+1$ factors, including repetitions.

## Weighted bound

[RichertTuples](TupleTransfer/RichertTuples.lean) starts at a smaller
cutoff and uses the primes above it. For this part write

$$
a=\frac1{6k+15},\qquad u=\lfloor x^a\rfloor,\qquad
v=\lfloor x^{8a}\rfloor,\qquad E=(x+1)\rho_H(u).
$$

For each survivor $n$ and each $h\in H$, charge

$$
W(n+h)=\sum_{\substack{u<p\le v\\p\mid n+h}}
\left(8a-\frac{\log p}{\log x}\right).
$$

All charges are nonnegative. They refer to the **same** initial set
of survivors. A prime hit at one offset leaves the other charges in
the sum.

1. **Supply.** Bernoulli's inequality and $k/e\ge1/7$ give
   $(e/(e+m))^k\le7/(7+m)$ for $m\ge0$. At $m=14$ the fourth power is
   at most $1/81$. The initial sieve supplies at least $0.98E$ starts
   for all sufficiently large $x$.
2. **Progressions.** For $p\le v$ the progression length is at least
   $x^{1-8a}$. Its relative depth is at least $6k+7$. At the slightly
   smaller depth $e+5=6k+6$ the fourth-power error is at most
   $(7/12)^4<0.12$. Therefore for each $p$ in the band and each offset
   at most $1.12E/p$ survivors have $p\mid n+h$.
3. **Total cost.** [The progression and Mertens estimates](TupleTransfer/RichertRows.lean)
   and [weighted summation](TupleTransfer/RichertCost.lean) give the
   limiting price $a(8\log8-7)<9.7a$. The charge summed over all
   starts at one offset is eventually at most $11aE$.
4. **Exceptional starts.** [The square estimate](TupleTransfer/RichertSquares.lean)
   bounds repeats at one offset by $2x/u$. The loss over all $k$
   offsets is eventually at most $0.01E$. Exclude starts 0 and 1 too.
5. **Threshold.** For a squarefree survivor $m=n+h$, keeping even
   the negative terms above $v$ gives the lower bound
   $W(m)\ge 8a\Omega(m)-\log m/\log x$. Eventually the log ratio is
   at most $1+a/2$. If $\Omega(m)>\lfloor(9k+7)/4\rfloor$, then
   $8\Omega(m)\ge18k+16$ and $W(m)\ge12ka$.

[The simultaneous count](TupleTransfer/RichertCount.lean) now excludes
at most $11kaE/(12ka)$ starts on account of any excessive factor
count. Thus the number $G(x)$ of squarefree-member starts satisfying
the factor bound in the initial sieve obeys

$$
G(x)+2\ \ge\ (0.98-0.01-11/12)E\ \ge\ E/20.
$$

When $u\ge\max H$, a common prime divisor of distinct members would
divide a positive difference at most $u$. Every such prime was already
removed. The members are then pairwise coprime, giving squarefreeness
of the product. Taking $u\ge z$ as well proves the stated avoidance.

## Keeping a prime at a prescribed offset

The separate [Chen extension](../chen/ChenPairs/Anchored.lean) uses
Lean 4.32.2. For any admissible pair $a<b$ inside $H$, there are
arbitrarily large starts at which $n+a$ is prime, $n+b$ is a squarefree
product of at most two primes and

$$
\Omega(n+h)\le16\log\log n\quad(h\in H).
$$

In fact only the chosen pair needs to be admissible for this conclusion.
The [divisor sum](../chen/ChenPairs/FactorMoment.lean) used to control
the other members is explained in the [Chen notes](../chen/README.md#longer-patterns).

The two theorems can choose different starts. A bound depending only
on $k$ at all remaining offsets while keeping a prescribed prime is
still open in this formalization. The weighted argument alone permits
all members to be composite and gives no conclusion about twin primes.

## Verification, 19 December 2026

The [transfer audit](TupleTransfer.lean) checks the general results
alongside the original pair theorems. Separate Lean tests instantiated
the empty pattern, the pair $\{0,2\}$ and the triple $\{0,2,6\}$.

For an independent check, [lean4export v4.19.0](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d)
exported 36 theorems from the imports `TupleTransfer.RichertTuples`
and `TupleTransfer.RichertPairs`. These were the public theorems in
`AlmostPairs`, `AlmostTuples`, `RichertPairs`, `RichertTuples` and the
shared namespace `TupleTransfer.Lower.Richert.Weights`.
Nanoda 0.4.31 checked **67,061 declarations with no errors**, including
the transitive dependencies. All 36 targets appeared in its output.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The [Chen build and replay](../chen/README.md#verification-record-19-december-2026)
use a separate toolchain.
