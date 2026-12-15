# Residue counts and the first three intersections

For a fixed pattern $H$, let $S(v)$ be the starts $0\le n\le x$ that
survive all primes through $v$. Write $R(v)=|S(v)|$, $X=x+1$ and
$M(v)=X\rho(v)$, with $\rho(v)=\prod_{p\le v}(1-\nu_H(p)/p)$.
Here $\nu_H(p)$ counts the distinct residues of $H$ modulo $p$.
Write $y=\lfloor\sqrt{x}\rfloor$.

There are two sufficient estimates below. Both use the original
offsets. The more promising one measures just three intersection
counts on **one fixed set** $S(\lfloor x^{1/5}\rfloor)$. The other
tracks how crowded the forbidden residues are just before each prime.

**Open problem.** Prove either estimate at arbitrarily large $x$ for
a fixed admissible pair. The Lean results give unconditional lower
bounds with explicit error terms. The finite computations concern
$H=\{0,2\}$ only.

## One fixed sieve and a cubic lower bound

Take $u=\lfloor x^{1/5}\rfloor$, $R=R(u)$. For $n\in S(u)$ define

$$
 T(n)=\#\{u<p\le y:\ p\text{ prime and }p\mid n+h
                              \text{ for some }h\in H\}.
$$

Count each obstructing prime once. Keep testing even after the first
hit. Define the three ordered intersection counts

$$
 F_1=\sum_n T(n),\qquad F_2=\sum_n T(n)(T(n)-1),\qquad
 F_3=\sum_n T(n)(T(n)-1)(T(n)-2).
$$

For instance, $F_2$ sums $|A_p\cap A_q|$ over ordered $p\ne q$, where
$A_p$ consists of the starts in $S(u)$ hit at $p$.
[`moment_intersections`](TupleTransfer/SieveMoments.lean) gives this
interpretation at every order.

A start reaches $y$ precisely when $T(n)=0$. The polynomial

$$
 B(t)=\frac{(1-t)(3-t)(4-t)}{12}
 =1-t+\frac5{12}t(t-1)-\frac1{12}t(t-1)(t-2)
$$

equals one at zero and is nonpositive at every positive integer.
The interval $(3,4)$ contains no integer. Hence for **any** pattern
and ordered cutoffs $u\le y$, [`cubic_sieve`](TupleTransfer/CubicSieve.lean)
gives

$$
 \boxed{ R(y)\ge C=R-F_1+\frac5{12}F_2-\frac1{12}F_3. }
$$

Ordinary inclusion-exclusion stopped at triples gives
$R-F_1+F_2/2-F_3/6$. The cubic gains $(F_3-F_2)/12$ over that bound.

## A signed arithmetic target

Write $f_p=\nu_H(p)/p$. Let $D_r$ sum the products $f_{p_1}\cdots f_{p_r}$
over ordered distinct primes in $(u,y]$. For each tuple of primes the
error is its actual intersection count minus $R$ times this product.
Sum these errors at order $r$ to obtain $\Delta_r=F_r-RD_r$. Define

$$
 G=\Delta_1-\frac5{12}\Delta_2+\frac1{12}\Delta_3,\qquad
 B_* = 1-D_1+\frac5{12}D_2-\frac1{12}D_3 .
$$

[`intersection_bound`](TupleTransfer/IntersectionErrors.lean) proves
$R(y)+G\ge R B_*$. The normalization uses the observed $R$. In
particular, underpopulation at the fifth root does not itself count
toward $G$. No separate absolute error estimates are needed.

For every admissible pair and all sufficiently large $x$,
[`pair_reference`](TupleTransfer/CubicReference.lean) proves
$B_*\ge 21/400$. Indeed $L=\sum f_p\le\log(\rho(u)/\rho(y))$
is eventually below $11/6$, and $\mu=|H|/(u+1)$ is eventually
below $1/1000$. Use $D_2\ge L(L-\mu)$ and $D_3\le L^3$.

Combining this with the [fifth-root supply](LOWER.md) and the
[comparison to prime tuples](WINDOWS.md) gives
[`pair_cubic_test`](TupleTransfer/CubicTest.lean) for all sufficiently
large $x$,

$$
 \boxed{ G\le R/25 \quad\Longrightarrow\quad R(y)\ge R/80,\qquad
 \frac{\pi_H(x)(\log x)^2}{x}\ge P_H/110. }
$$

Here $\pi_H(x)$ counts starts giving actual primes and
$P_H=S_H(2e^{-\gamma})^2$ is the limiting sieve prediction at $y$.
The comparison accounts for the two ends of the interval. A survivor
at $y$ need not itself be a prime pair.

### What finiteness would force

[`reference_moment_limit`](TupleTransfer/MomentLimit.lean) proves that
the product sums $D_r$ tend to $\lambda^r$ for **every fixed order**.
For a supplied starting power $\alpha$ in dimension $k$ and a final
cutoff of logarithmic depth $1/2$ at most $\sqrt x$,
$\lambda=k\log(1/(2\alpha))$. The two estimates behind the proof are

$$
 (1-\mu)\log\frac{\rho(u)}{\rho(y)}
 \le L\le\log\frac{\rho(u)}{\rho(y)},\qquad
 (L-r\mu)D_r\le D_{r+1}\le L^{r+1}.
$$

For the fifth root and $k=2$, $\lambda=\log(25/4)$.
If there were only finitely many prime pairs,
[`forced_gap`](TupleTransfer/ForcedGap.lean) would give

$$
 \liminf_{x\to\infty}\frac{G}{R}\ge
 1-\lambda+\frac5{12}\lambda^2-\frac1{12}\lambda^3
 \approx 0.05386148.
$$

Thus any fixed upper bound strictly below this limit on an unbounded
subsequence would suffice for infinitude. The 4% test also gives the
explicit normalized lower bound above.

### Why use three intersections?

The following are exact statements about polynomials in $T$ that
minorize the indicator of zero on the nonnegative integers. Weights depending
on the identities of the primes are outside this comparison.

* If $F_1\le 2R$ and $2(F_1-R)\le F_2\le 5(F_1-R)$, a nonnegative
  measure on $\{1,2,5\}$ has these same first two factorial moments
  and mass $R$. Put $v=F_1-R$. Its weights at 5 and 2 are
  $(F_2-2v)/12$ and $(5v-F_2)/3$, with the rest at 1.
  Every quadratic minorant therefore gives a nonpositive bound.
* If $C\ge0$, $F_2\le F_3\le2F_2$ and $4F_2\le6F_1+F_3$, there is
  a matching measure on $\{0,1,3,4\}$ with weights
  $C$, $(6F_1-4F_2+F_3)/6$, $(2F_2-F_3)/6$, $(F_3-F_2)/12$.
  The cubic is exact there, so no degree-three minorant can improve
  on it using those moments.

[`pair_degree_barrier`](TupleTransfer/DegreeBarrier.lean) proves both
conditions for the **reference** moments $(1,D_1,D_2,D_3)$ at all
sufficiently large $x$ for admissible pairs, using the
[frequency bounds](TupleTransfer/MomentRange.lean). The scan below
checks both conditions separately for the **actual** moments.

## Finite twin check

[`cubic_twins.cpp`](../checks/cubic_twins.cpp) checks every integer
$10^4\le x\le 10^{10}$. The [output](../checks/cubic_twins.csv)
records the minimum of $C/R$ and a conservative upper bound on $G/R$
in each range. The last range includes its upper endpoint.

| Range starts at | Minimizing $x$ | $C/R$ at the minimum | Upper bound on $G/R$ |
| ---: | ---: | ---: | ---: |
| 10,000 | 98,549 | 10.51373% | 0.01433% |
| 100,000 | 160,871 | 8.60238% | -0.07327% |
| 1,000,000 | 1,419,629 | 8.26840% | 0.22879% |
| 10,000,000 | 69,330,731 | 6.62331% | 0.30920% |
| 100,000,000 | 714,868,967 | 5.99520% | 0.45748% |
| 1,000,000,000 | 8,587,277,687 | 5.60329% | 0.56482% |

Both moment conditions held throughout. The ordinary bound through
triples was negative at every cutoff after $2{,}785{,}560$ in the
scan. At the smallest cubic fraction, $x=8{,}587{,}277{,}687$, the
integer lower bound is $\lceil112892138/12\rceil=9{,}407{,}679$
survivors. The observed count is $23{,}870{,}821$.

After 2 and 3, only starts $6j+5$ remain. A prime enters the band at
$p^2$ and moves to the starting sieve at $p^5$. Between such events
the reference is constant. The moments change only on inserting a
new start. The scan compares integer ratios by cross multiplication.
It encloses $D_r$ in units of $10^{-12}$, rounding outward on each
update $D_r\gets D_r+(2r/p)D_{r-1}$ in descending order.
The `gap_bound` row records where the largest upper bound was obtained.

[The independent tests](../checks/test_cubic_twins.py) use exact rational
reference values at the recorded points, enumerate the first decade
using direct prime-divisor lists, and can re-sieve all recorded cases
from scratch. From `primektuples/lean/checks` on Linux run

```sh
g++ -O3 -std=c++17 cubic_twins.cpp -o /tmp/cubic_twins
/tmp/cubic_twins 10 > /tmp/cubic_twins.csv
diff cubic_twins.csv /tmp/cubic_twins.csv
python3 -B test_cubic_twins.py --witnesses
```

This is computational evidence. The sweep and its results are outside
the Lean proof.

## A separate test with a moving sieve

At a trial prime $p$, let $N_p=R(p-1)$ and $d_p=N_p-R(p)$.
[`pair_concentration`](TupleTransfer/EarlyConcentration.lean)
proves, for all sufficiently large $x$ and every admissible pair,
simultaneously for all $p\le v=\lfloor x^{0.1617}\rfloor$ and every
residue $a$,

$$
 \#\{n\in S(p-1):n\equiv a\bmod p\}\le\frac{399}{200}\frac{N_p}{p}.
$$

The [integer certificate](TupleTransfer/PairTable.lean) at rows 371
and 311 controls the total population from below by $0.826$ times
its prediction and each progression from above by $1.647$ times
its prediction. Passing to the progression costs one unit of depth.
The [fixed initial primes](TupleTransfer/ClassRatio.lean) use the
Legendre error directly.

For the [comparison with crowded classes](PARTNERS.md), put $e_p=\max(0,d_p-2 f_p N_p)$. This allows a sparse forbidden residue
to offset a crowded one. [`early_excess`](TupleTransfer/ClassExcess.lean)
shows both the aggregate and the individual excesses vanish through $v$.
Define

$$
 E=\sum_{v<p\le y}\left(\frac{\rho(y)}{\rho(p)}\right)^2 e_p.
$$

The weights discount early losses. Since $\rho(p)/\rho(p-1)=1-f_p$,
the change in weight cancels the allowance $2f_pN_p$ up to $f_p^2N_p$.
[`excess_bound`](TupleTransfer/WeightedExcess.lean) sums this to give

$$
 R(y)+E\ge
 \left[\left(\frac{\rho(y)}{\rho(v)}\right)^2-
 \frac{|H|}{v+1}\log\frac{\rho(v)}{\rho(y)}\right]R(v).
$$

For admissible pairs this eventually exceeds $0.086M(y)$.
[`pair_excess_test`](TupleTransfer/ExcessTest.lean) gives
$E\le0.075 M(y)\Rightarrow R(y)>0.011M(y)$ and
$\pi_H(x)(\log x)^2/x\ge P_H/100$.

The two tests use different starting cutoffs and denominators.
The finite scan measures only the fixed-set cubic test.

## Conditioning on two obstructing primes

One way to group the signed error is to condition on two hits.
Write $d_{pq}=|A_p\cap A_q|-Rf_pf_q$ and consider

$$
 J_{pq}=\sum_{r\ne p,q}
 \left(|A_p\cap A_q\cap A_r|-f_r|A_p\cap A_q|\right).
$$

All primes are in the same fifth-root to square-root band. Adding
and subtracting $f_r|A_p\cap A_q|$ in the triple term gives the
following rearrangement of the research target,

$$
 12G=12\Delta_1+\sum_{p\ne q}
 \left[J_{pq}-(5-L+f_p+f_q)d_{pq}\right].
$$

For large $x$ the coefficient of $-d_{pq}$ is at least $19/6$.
This suggests estimating the bracket jointly on ranges of $pq$.
An unusually large double intersection reduces the error through
the second term. The question is whether the conditional count at
the third prime offsets that reduction. The sum still requires a
new arithmetic bound. The [follow-up proof](CONDITIONING.md)
formalizes this regrouping, optimizes the coefficients locally
and gives a second test with fewer intersections.
