# Weighted exceptional primes and the limits of counting survivors

## The concrete test for pairs

Fix an admissible pair $H$ and put

$$
 u=\lfloor x^{1/5}\rfloor,\quad
 y=\lfloor\sqrt{x}\exp(-\sqrt{\log x})\rfloor,\quad
 M=(x+1)\rho_H(u).
$$

As in [the earlier estimates](THRESHOLDS.md), $R(v)$ counts starts
$0\le n\le x$ that survive through $v$. A prime $p$ deletes
$D_p=R(p-1)-R(p)$ starts. The following implication is proved in
[SquareTest.lean](TupleTransfer/SquareTest.lean) for all sufficiently
large $x$.

$$
 \boxed{\quad \frac{2}{M}
    \sum_{\substack{u<p\le y\\pD_p>4R(p)}}\frac{R(p)}p
       \le \frac{1}{2\,000\,000}
 \quad\Longrightarrow\quad
 \begin{aligned}
 R(y)&> M/700,\\
 E_x(2)&\le 7/40\,000,\\
 \pi_H(x)(\log x)^2/x&\ge P_H/120 .
 \end{aligned}\quad}
$$

Here $E_x(2)$ sums $1/p$ over exactly the primes shown,
$\pi_H(x)$ counts actual prime pairs, and
$P_H=S_H(2e^{-\gamma})^2$ is the limiting constant of the sieve
prediction at the square root. In particular it would suffice to
establish the hypothesis at arbitrarily large $x$ to prove infinitude.
For twins this is `twins_of_square`.

**The weighted inequality on the left remains open.** The
[previous finite scan](THRESHOLDS.md#finite-check-for-twins)
found no prime satisfying the strict deletion test even with the
larger endpoint $\sqrt{x}$ for $10^4\le x<10^{10}$. The theorem
allows some such primes. Its conclusion only applies beyond an
unspecified asymptotic threshold.

## Why the square helps

Write $k=|H|\ge1$, $r_v=\rho_H(v)$, $M_v=(x+1)r_v$,
$M=M_u$, $f_p=k/p$, $m=k/(u+1)$ and $L=\log(r_u/r_y)$.
Use the [proven starting fractions and class bounds](LOWER.md).
For pairs $d=3/25$ and $K=45$ at the fifth root. For general tuples
use $u=\lfloor x^{1/(2(6k+1))}\rfloor$, $d=1/2$ and
$K=1+4(2(6k+1))^k$. For all sufficiently large $x$,

$$
 R(u)\ge dM,\quad D_p\le K M_{p-1}f_p,\quad
 M_p=(1-f_p)M_{p-1},\qquad \sum_{u<p\le y} f_p\le L.
$$

At threshold $A$ call a prime exceptional when $D_p>A f_p R(p)$.
Define the normalized weighted sum

$$
 W_x(A)=\sum_{\rm exc} f_p\,\frac{R(p)}M.
$$

This is `tailRatio` in Lean. In particular a prime deleting the
last survivor contributes zero. The proofs account for the size
of an individual jump separately.

At an ordinary prime with $A=2$, the quantity $Z(v)=R(v)^2/M_v$
satisfies $Z(p)\ge (1-f_p)^3Z(p-1)$ because
$(1-f_p)^2(1+2f_p)\le1$. At an exceptional prime, expand the square
of $R(p)+D_p$. Its cross term divided by $M_{p-1}$ costs at most
$2K f_p R(p)$. Its quadratic error costs at most
$K f_p D_p\le K^2 M m f_p$. The factor $M_{p-1}$ matters here
because the class bound improves as the sieve advances.

[SquareStep.lean](TupleTransfer/SquareStep.lean) proves these
inequalities. [SquareSurvival.lean](TupleTransfer/SquareSurvival.lean)
multiplies them by $(r_y/r_p)^3\le1$ and telescopes, giving the
**unconditional** bound

$$
 \boxed{\left(\frac{R(y)}M\right)^2 \ge
 \frac{r_y}{r_u}
 \left[d^2\left(\frac{r_y}{r_u}\right)^3-2K W_x(2)-K^2mL\right].}
$$

For pairs $r_y/r_u\to4/25$ and $mL\to0$. Substituting the proposed
tolerance gives a limiting lower bound of $0.000002237184$ for the
square, strictly above $1/700^2$. Once $R(y)>M/700$, monotonicity
gives $2E_x(2)\le700W_x(2)$. The [near-root comparison](WINDOWS.md)
transfers the count to prime pairs. The limiting scale of $M/700$
is $P_H/112$, leaving room to use $P_H/120$.

## Many thresholds can share the same estimate

Put $G_x(A)=\sum_{\rm ordinary}D_p/R(p)$, with a zero term when
both counts vanish. For increasing positive thresholds $A_j$ use
$w_j=1/A_j-1/A_{j+1}$. On any finite interval of indices,

$$
 \sum_{N\le j<T} w_j G_x(A_j)\le L .
$$

Indeed for a prime with $R(p)>0$ set $t=D_p/R(p)$. Its contribution at
level $j$ is at most
$\min(f_p,t/A_j)-\min(f_p,t/A_{j+1})$. When the step is ordinary
the two expressions inside the difference select the two quotients.
Otherwise the charge is zero and the difference is nonnegative. This
also proves the inequality when $R(p)=0$ using a zero ordinary charge.
See [WeightedGrid.lean](TupleTransfer/WeightedGrid.lean) and
[WeightedBudget.lean](TupleTransfer/WeightedBudget.lean).

Take a floor $B=bM$ with $b\ge 2Km$ and $b>0$. If
$\log\max(R,B)$ drops at a step, then $R(p-1)>B$ and
$R(p)\ge B/2$. Therefore the log drop is at most $D_p/R(p)$ on
an ordinary step and at most $2K f_p R(p)/(b^2 M)$ on an exceptional
one. [WeightedStep.lean](TupleTransfer/WeightedStep.lean) proves

$$
 \log\frac{\max(R(u),B)}{\max(R(y),B)}
 \le G_x(A)+\frac{2K W_x(A)}{b^2}.
$$

In particular put $b_j=\max(R(y)/M,2Km,\sqrt{2K W_x(A_j)})$.
The [unconditional bound](TupleTransfer/WeightedEnvelope.lean) is

$$
 \sum_{N\le j<T} w_j
       \max(0,\log(d/b_j)-1)\le L.
$$

Equivalently one can test prescribed floors. Take any real $t_j$,
set $b_j=d\exp(-1-t_j)$ and suppose

$$
 2K W_x(A_j)\le b_j^2,\quad b_j\ge c\ge 2Km,\quad
 \sum_{N\le j<T} w_j t_j > L .
$$

Then $R(y)>cM$, $ck E_x(A)\le W_x(A)$ at every threshold, and
$E_x(A)=0$ for $A\ge K/c$. If $R(y)\le cM$, each ordinary cost
would be at least $t_j$, contradicting the common bound.
See [WeightedTransfer.lean](TupleTransfer/WeightedTransfer.lean).
The proof obtains the floor before it divides out the weights.

## A series test with no uniformity in the thresholds

Let $q_j\ge0$ be any sequence for which
$\sum_{j\ge0} q_j/2^j=\infty$. The [series theorem](TupleTransfer/WeightedSeries.lean)
proves, for either starting choice above,

$$
 \boxed{\liminf_{x\to\infty}\pi_H(x)(\log x)^k/x>0
 \quad\Longleftrightarrow\quad
 \forall j\text{ sufficiently large},\
 \forall x\text{ sufficiently large depending on }j,\quad
 W_x(2^j)\le e^{-q_j}.}
$$

For $A_j=2^j$, $w_j=2^{-j-1}$. Choose
$t_j=q_j/2-1-\log(2K)/2+\log d$, so $b_j^2=2K e^{-q_j}$.
The weighted sum of the $t_j$ diverges because the constant term
costs only a geometric series. The limit of $L$ is finite. Select a
**finite** interval with sum above this limit, then take $x$ large
enough for those tests and $2Km\le\min_j b_j$.
[WeightedTest.lean](TupleTransfer/WeightedTest.lean) transfers the
resulting positive fraction to the prime count. Conversely a positive
normalized lower limit forces all sufficiently high thresholds to
be empty for all sufficiently large $x$.

Two useful consequences are proved separately.

- [DyadicTails.lean](TupleTransfer/DyadicTails.lean) allows
  $q_j=c\,2^j/(j+1)^s$ for **any** $c>0$ and $s\le1$.
  At $s=1$ the series is harmonic.
- [SparseTails.lean](TupleTransfer/SparseTails.lean) allows
  $W_x(A)\le\exp(-cA)$ for arbitrarily large fixed real $A$, each
  eventually in $x$. Select thresholds with $A_{j+1}\ge2A_j$.
  Each then contributes at least a constant to the sum of savings.

The known [weighted upper bound](THRESHOLDS.md#what-can-actually-be-lost-at-exceptional-primes)
is $W_x(A)\le K(1+Am)/A^2$. At $A=2^j$ with $j$ fixed and $x$
large it yields log savings growing only linearly in $j$. Their
series converges. The next calculation explains the significance
of this gap.

## What the real-valued model permits

Keep exactly the primes $u<p\le y$ and frequencies $f_p=k/p$ of
the original fixed pattern. Replace $R/M$ by a nonnegative,
nonincreasing real count $r$ starting at $d$. Impose the drop bound
$r_{\rm before}-r_{\rm after}\le f_p$, with coefficient one.
Use the same exceptional test and let $\widetilde W$ sum $f_p r_{\rm after}$
over exceptional primes. Define extinction as follows.

There is an $N$ such that for every finite set $J$ of indices at least
$N$, for all sufficiently large $x$ there exists a path ending at zero
with

$$
 2^j\widetilde W(2^j)\le e^{-q_j}\qquad(j\in J).
$$

The path can depend on $J$ and $x$. The extra factor $2^j$ strengthens
the bound and adds only a summable term $j\log(2)/2^j$ to the series.
For $d\le1$ and $2d<\lim L$, including both starting choices above,
[ModelLimit.lean](TupleTransfer/ModelLimit.lean) proves

$$
 \boxed{\text{Extinction in this model}
       \quad\Longleftrightarrow\quad \sum_j q_j/2^j<\infty.}
$$

In particular the model admits extinction for $q_j=c\,2^j/(j+1)^s$
exactly when $s>1$. The argument uses real counts. It does not construct
a counterexample for primes.

### Construction and proof

1. [ModelStep.lean](TupleTransfer/ModelStep.lean) takes the next
   count to be the maximum of $0$, $r-f_p$ and
   $r/(1+2^j f_p)$ for all $j\in J$ with $r>e^{-q_j}$. Thus a
   threshold can be exceptional only after the count has fallen to
   at most $e^{-q_j}$. Summing the deletions from that point bounds
   $2^j\widetilde W(2^j)$ as claimed.
2. [ModelPotential.lean](TupleTransfer/ModelPotential.lean) sets
   $B_j=e^{-q_j}/2$ and uses the nonnegative function
   $F(r)=r+\sum_{j\in J}2^{1-j}\log(\max(r,B_j)/B_j)$.
   For large $x$, $2^j f_p\le1$ on this finite set. Every step
   ending above zero decreases $F$ by at least $f_p$. Either
   $r-f_p$ attains the maximum or an active constraint does.
   In the latter case the new count is at least $B_j$ and
   $\log(1+2^j f_p)\ge 2^j f_p/2$.
3. [ModelPath.lean](TupleTransfer/ModelPath.lean) and
   [ModelTest.lean](TupleTransfer/ModelTest.lean) show that
   $F(d)\le d+\sum_{j\in J}2^{1-j}(q_j+1)$.
   When the series converges, choosing $N$ large makes this less
   than $\sum f_p$, since $L\le2\sum f_p$ eventually. Thus the
   path must reach zero. In the divergent case the same finite
   logarithmic inequalities used for the sieve preclude extinction.

## What remains

The square inequality gives a specific arithmetic target even if
the series estimates are out of reach. In the normalization for pairs,
`pair_square_test` asks for a bound on the total weight of prime
steps with $pD_p>4R(p)$. Both counts are determined by the least
prime divisors of the translated members of **one fixed pattern**.
The model shows why keeping only one upper bound per deletion can
lose essential information. It discards the requirement that all
deletions arise from those same translated integers. A useful next
estimate would constrain the joint counts of starts deleted at $p$
and starts still alive after $p$.

The [partner counts](COLLISIONS.md) implement this comparison using
coprimality of the translated tuples. They give a two-sided estimate
for the logarithmic loss of survivors and a separate test that needs
only one favorable comparison in each class outside an exceptional set.
