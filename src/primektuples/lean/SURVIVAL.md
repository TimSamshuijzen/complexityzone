# When do candidate tuples disappear?

Fix a window between consecutive prime squares and replay the sieve on that same
window. How much of a possible shortage of prime tuples can arise in the last
iterations?

**Stopping at half the prime cutoff gives the same cumulative limit as finishing
the sieve, whenever either limit exists.** In fact, the difference between the
two counts, divided by the full cumulative expectation, tends to zero
unconditionally. This holds for every fixed admissible pattern, and for every
fixed integer divisor $d\ge 2$ in place of two.

The result concerns the total loss compared with the expected number. It is
consistent with losing every remaining candidate if few candidates reach the
cutoff. Proving that sufficiently many reach it remains the central problem.

## The counts

Let $H$ have $k$ distinct nonnegative offsets, with no prime for which the
offsets cover every residue. Write $w=\max H$ and $L_n=p_{n+1}^2-p_n^2$.
For a real cutoff $z$ we sieve by all primes at most $z$.

* $B_n(z)$ counts starts $a\ge 2$ with $p_n^2\le a+w<p_{n+1}^2$
  such that all $a+h$, $h\in H$, survive through $z$.
* $\rho(z)=\prod_{q\le z}(1-\nu_q(H)/q)$, over primes $q$, is the density
  in one full period. The quantity $\nu_q(H)$ counts distinct residues of $H$.
* $E_N=\sum_{n<N}L_n\rho(p_n)$ is the full-depth expectation.
  $F_N=\sum_{n<N}B_n(p_n)$ counts the final survivors.

This uses Lean's last-member convention and $p_0=1$. The upper endpoint
$P^2=p_N^2$ is excluded. Each start is counted at most once. Every final
survivor is a prime tuple by §6. The converse holds once $p_n\ge w+2$.
The numerical experiments omit the finitely many windows before $5^2$.

## Results checked in Lean

### 1. The last primes account for a vanishing share of the expectation

For any integer $d\ge2$ and $N\ge1$,

$$
0\le \frac{\sum_{n<N} B_n(p_n/d)-F_N}{E_N}
\le \frac{10k(1+U)(2d)^3 U}{\log P},
\qquad A=27k(k+1)+1,\quad U=(18A)^A.
$$

[LateLoss.lean](BitstringSieve/LateLoss.lean) proves this in
`lateRatio_log_bound` and proves convergence for fixed $d$ in
`lateRatio_tendsto_zero`. The bound also allows a single divisor $d=d(N)$
applied to the entire prefix if $d^3=o(\log P)$. The constants are too large
to estimate the loss at the numerical scales below.

The equivalence in `stageRatio_iff_averageWindowRatio` uses $E_N$ for
**both** counts. And `infinitelyMany_of_stageRatio` proves that

$$
\limsup_{N\to\infty}
\frac{\log P}{E_N}\sum_{n<N}B_n(p_n/d)=\infty
\quad\Longrightarrow\quad
\text{infinitely many prime tuples of pattern }H.
$$

Indeed, the scaled late loss is bounded. If there were only finitely many
prime tuples, the final count would be bounded and so would the expression
above. The hypothesis on the left remains unproved for twins.

### 2. A comparison for varying sieve depths

Suppose the sieve stops at $p_{m(n)}$ in window $n$, with $m(n)\le n$
and $m$ nondecreasing. Write $B_N^m=\sum_{n<N}B_n(p_{m(n)})$ and
$E_N^m=\sum_{n<N} L_n\rho(p_{m(n)})$. Set $C=1+U$. Then

$$
0\le B_N^m-F_N\le C(E_N^m-E_N+D_N),
\qquad
D_N=\sum_{i<N} p_{i+1}^2\big(\rho(p_i)-\rho(p_{i+1})\big),
\qquad
\frac{D_N}{E_N}\le\frac{20kC}{\log P}.
$$

In particular, $E_N^m/E_N\to1$ implies $(B_N^m-F_N)/E_N\to0$.
See [DepthTransfer.lean](BitstringSieve/DepthTransfer.lean),
`depth_transfer`, `Depth.boundary_log_bound` and `stageRatio_sub_tendsto_zero`.

**Why the order of summation matters.** Think of a table with one window
per row and one sieving prime per column. Record a start in just the column
of the first prime that removes a member. Counting by row gives $B_N^m-F_N$.
For a fixed column $q=p_{i+1}$, the eligible windows satisfy $m(n)\le i<n$.
They are consecutive because $m$ is nondecreasing. If their total length is
$T_i$ and they are nonempty, their right endpoint is $q^2+T_i$.

Immediately before elimination, the start still survives through $p_i$.
It is in one of $\nu_q(H)$ classes modulo $q$, one for each distinct
forbidden residue. Count those classes from zero up to the right endpoint.
The class estimate below applies because $(q^2+T_i)/q\ge q$. The resulting
bound on that column is

$$
C(q^2+T_i)\rho(p_i)\,\nu_q(H)/q
=C(q^2+T_i)\big(\rho(p_i)-\rho(q)\big).
$$

Summing the $T_i$ terms telescopes to $C(E_N^m-E_N)$. Extending each column
to zero costs at most $C D_N$. To bound this cost, use $q\le2p_i$ and
$p_i\rho(p_i)\le U P\rho(P)$ from `Depth.density_compare`. Each summand
of $D_N$ is at most $2kUP\rho(P)$. Now use $N\log P\le5P$ and
$E_N\ge(P^2-1)\rho(P)$.

The fixed-divisor proof in [Elimination.lean](BitstringSieve/Elimination.lean)
also works directly. A loss caused by $q>p_n/d$ must have start
$a<(2dq)^2$, by Bertrand's postulate. It survives through $\lfloor q/d\rfloor$
and lies in a forbidden class modulo $q$. Counting these classes for all $q$
overcounts a tuple if several primes can witness its loss, which is safe for
the upper bound.

### 3. What the recurrence proves in a single short window

For **every** $n$ we obtain $B_n(p_n)\le C L_n\rho(p_n)$.
This also gives control of early stages, uniformly in the position of a
window of length $L$. If $\log p_m=o(\log L)$ and $L\to\infty$, then
the count divided by $L\rho(p_m)$ tends to one.
[ShortWindows.lean](BitstringSieve/ShortWindows.lean) proves
`window_upper` and `early_interval_ratio`. No lower bound at full depth follows.

Here is the estimate behind both results. Let $t=x/Q\ge1$ and count
candidate starts below $x$ in a single class modulo $Q$, with $Q$ coprime
to $p_m\#$. Write this count as $S_m$. Define

$$
g_m=1+\log p_m+\sum_{j=1}^m\frac{\log p_j}{p_j}.
$$

[SieveScale.lean](BitstringSieve/SieveScale.lean) and
[ClassSieve.lean](BitstringSieve/ClassSieve.lean) prove

$$
|S_m-t\rho(p_m)|
\le t\rho(p_m)\left(\frac{6A g_m}{A+\log t}\right)^A,
\qquad
1+\log p_m\le g_m\le3(1+\log p_m).
$$

The extra sum in $g_m$ gives a definite increment at every prime, including
after a very short prime gap. The weight $\rho(p_m)g_m^A$ grows by a
factor of at least $1+2\nu_q(H)/q$ at the next prime $q$. When
$2A\log q\le\log t$, the recurrence subtracts $\nu_q(H)$ classes of
length parameter $t/q$. Replacing $t$ by $t/q$ increases the factor
$(6A/(A+\log t))^A$ by at most two. The weight increase therefore covers
the sum of the errors. When $2A\log q>\log t$, positivity and monotonicity
of the actual count suffice. Translation of the offsets gives the same
estimate on an arbitrary interval with $t=L$.

This is an elementary upper-bound sieve and a coarse estimate in the
range of the fundamental lemma. For background and comparable classical
bounds see [Kevin Ford, *Sieve Methods*, §§2–3 and Exercise 2.2](https://ford126.web.illinois.edu/sieve2023.pdf#page=29).
The Lean proof uses the project's recurrence and Mathlib, with no
assumption of a prime number theorem or a conjecture on tuples.

## Experiment and a sharper question

At each cutoff $z_n$ define the **stage bias** $b_H$ as the ratio of
$\sum B_n(z_n)$ to $\sum L_n\rho_H(z_n)$. Here the denominator follows
the stage. For singletons and twins, respectively, write $b_1,b_2$.
The quantity $R=b_2/b_1^2$ measures the residual after accounting for the
observed bias of single candidates. The local residue factors are already
in the two densities.

### Fixed fractions

For each window let $z_n=p_n/2$. Counts below start at $5^2$. The loss
column uses the **full-depth** expectation as in the theorem.

| $P$ | Twins at half depth | Final twins | Loss divided by $E_N$ | Loss divided by $E_N$, times $\log P$ |
| ---: | ---: | ---: | ---: | ---: |
| 1,009 | 12,345 | 8,309 | 0.387915 | 2.6831 |
| 3,163 | 82,472 | 59,001 | 0.318875 | 2.5699 |
| 9,973 | 588,800 | 438,188 | 0.273404 | 2.5174 |
| 31,607 | 4,456,489 | 3,421,449 | 0.240225 | 2.4890 |

The theorem bounds the last column. It does not assert convergence of that column.

### Power cutoffs

Use $z_n=p_n^\alpha$. For $P=31607$, there are 999,002,424 possible
last members in $[25,999002449)$. The counts are exact integers. The
density products and ratios below are rounded.

| $\alpha$ | Twin candidates | $b_1$ | $b_2$ | $R$ |
| ---: | ---: | ---: | ---: | ---: |
| 0.50 | 16,723,631 | 0.999965 | 0.999943 | 1.000013 |
| 0.60 | 11,772,669 | 0.999420 | 0.998824 | 0.999984 |
| 0.72 | 8,415,511 | 1.009659 | 1.019395 | 0.999984 |
| 0.75 | 7,750,302 | 1.008559 | 1.017004 | 0.999816 |
| 0.80 | 6,719,174 | 1.000764 | 1.001402 | 0.999874 |
| 0.90 | 4,919,195 | 0.962149 | 0.925878 | 1.000159 |
| 0.95 | 4,135,168 | 0.930876 | 0.866561 | 1.000036 |
| 1.00 | 3,421,449 | 0.891177 | 0.794093 | 0.999869 |

Across $\alpha=0,0.01,\ldots,1$, the largest $|R-1|$ at this endpoint
was about 0.000184, at $\alpha=0.75$. The maximum was about 0.000846 at
$P=9973$. These are cumulative observations from nested samples. They
are neither independent trials nor bounds on the limiting error.

### Why the peak near 0.72 is interesting

The following analysis uses classical number theory outside the Lean build.
For single candidates, [Buchstab's rough-number asymptotic and Mertens'
product, as described by Ford in §1.7.1](https://ford126.web.illinois.edu/sieve2023.pdf#page=6),
give $b_1\to e^\gamma\omega(2/\alpha)$ for fixed $0<\alpha\le1$.
To see why the moving cutoff has the same limit, omit the last members
below $P^{2(1-\epsilon)}$ for fixed small $\epsilon>0$. This costs
$o(P^2/\log P)$. On the rest, Bertrand's postulate bounds the cutoff between
$P^{\alpha(1-2\epsilon)}$ and $P^\alpha$ for large $P$. Sandwich both
counts and means by their fixed-cutoff versions, then let $\epsilon$ decrease
to zero. Continuity of $\omega$ applies since $2/\alpha\ge2$.

For $2\le u\le3$, $\omega(u)=(1+\log(u-1))/u$. Differentiation gives
a maximum where $(u-1)\log(u-1)=1$, or $\alpha=2/u\approx0.72379$.
The singleton peak is therefore expected. The observation worth investigating
is how closely the twins follow the **square** of the whole curve.

The [evolution equation](CORRELATION_FLOW.md) follows the quotient
of these two curves. Each prime selects a different transformed
pattern in the old bitstring. Section 3 shows why the single-prefix
analysis applies to the cumulative moving cutoffs used here.

### A precise next target

For fixed $\alpha>0$ up to one, Mertens' product and the positive singular
series imply $\rho_H(p_n^\alpha)/\rho_H(p_n)\to\alpha^{-k}$. Summing
with the positive weights $L_n\rho_H(p_n)$ gives $E_N^m/E_N\to\alpha^{-k}$
for the index $m(n)$ of the last prime up to $p_n^\alpha$ (index zero if
empty). The comparison in §2 above now yields

$$
0\le \limsup_N \frac{B_N^m-F_N}{E_N}\le C(\alpha^{-k}-1).
$$

Thus a fixed power cutoff and a fixed fraction cutoff have different roles.
The right side tends to zero as $\alpha\uparrow1$. For twins it would suffice
to prove, for some $\alpha_j\uparrow1$ with $\alpha_j<1$,

$$
\limsup_{j\to\infty}
\frac{\limsup_{N\to\infty} B_N^{m_j}/E_N}{1-\alpha_j}=\infty.
$$

If there were finitely many twins, $F_N/E_N\to0$, and the displayed
comparison would bound this quotient by a constant for all large $j$.
This is a sufficient condition, not a proof of the required lower bound.
Even proving $R\to1$ along such powers would be strong enough to recover
the full twin asymptotic by letting $j\to\infty$ after the limit in $N$.

### Which pairs are still vulnerable?

At $P=31607$, separate surviving pairs by the number of members that survive
to full depth. For $\alpha>2/3$ and all sufficiently large windows, any
surviving composite has exactly two prime factors counted with multiplicity,
since $p_n^{3\alpha}>p_{n+1}^2$. The table uses the exact classification
even in the small windows where this argument might not yet apply.

| $\alpha$ | Both prime | One prime | Both composite |
| ---: | ---: | ---: | ---: |
| 0.72 | 3,421,449 | 3,891,395 | 1,102,667 |
| 0.80 | 3,421,449 | 2,748,164 | 549,561 |
| 0.90 | 3,421,449 | 1,362,720 | 135,026 |
| 0.95 | 3,421,449 | 680,204 | 33,515 |
| 0.99 | 3,421,449 | 137,096 | 1,313 |

Between 0.90 and 0.95 the mixed count roughly halves and the double-composite
count roughly quarters. A more focused question is whether the latter is
$O((1-\alpha)^2 E_N)$ in the limit $N\to\infty$ followed by
$\alpha\uparrow1$. The proved transfer bound controls the sum of those two
columns at order $1-\alpha$. It does not supply the extra factor.

The [follow-up study](QUADRATIC.md) proves the quadratic upper bound and
allows different exponents for the two members. Lean verifies the reduction
to a count of points on a modular hyperbola. The note proves the remaining
estimate and reports a larger experiment with 100 pairs of cutoffs.

## Reproduce the experiments

From this directory with Python 3 and NumPy installed,

```sh
python checks/test_survival.py
python checks/survival.py 101 --trace 97
python checks/survival.py 9973
python checks/survival.py 31607 --csv
```

[The experiment](checks/survival.py) stores a block of least prime factor
indices, including the two positions before its first window. A pair's first
eliminating prime is the earlier of the two indices. Histograms recover the
whole history of each window, without constructing a primorial. For exponent
$i/100$, the cutoff comparison is the integer inequality $q^{100}\le p_n^i$.
The tests compare every stage in small windows with direct gcd checks.

The paper, its equation numbers and the seven open propositions are unchanged.
