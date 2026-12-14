# Fixed-interval bounds for the distance-two rates

The target is `PrimeFourier.FixedArcBounds` in [FixedArcs.lean](Multisets/FixedArcs.lean). This note records what is proved in Lean about that target. The original statement is unchanged. **The bound for the full rough set remains open in the formalization.**

## The simultaneous requirement

Use the notation of [§6 and §9 of the research note](One-and-two-columns.md#6-shorter-proof-of-the-estimate-needed-for-theorem-2). Fix $0<\eta<1/2$, let $x$ tend to infinity, and write $L=\log x$. The shift sum is $A=\sum_a(\log a)e(2a\alpha)$ over the primes in $(\eta x/4,\eta x/2]$. The product sum $B$ has frequencies $bc$ and the two smooth prime weights. Write $S$ for `roughInterior` and $D_m=xM(m/x^2)$ for the prediction. The proof of `fixedMass_eq` identifies $\widehat{AB}(m)$ with the actual weighted count.

Set $U=x/L^4$ and $R=T=x/L^3$. For all sufficiently large $x$ we need two continuous functions on the circle, $\chi$ and $V$, satisfying

$$
\|(1-\chi)A\|_\infty\le U,\qquad
\|\chi B-V\|_2\le R,\qquad
|\widehat{AV}(m)-D_m|\le T\quad(m\in S).
\tag{1}
$$

The middle bound is squared in Lean. All three must hold for the same functions. In particular, setting $V=\chi B$ solves the middle inequality in isolation and leaves the coefficient problem entirely intact.

## Unconditional construction on the full set

[FixedCutoff.lean](Multisets/FixedCutoff.lean) defines the continuous function

$$
\chi_0=\max(0,\min(1,2|A|/U-1)).
$$

It equals zero below $U/2$ and one above $U$. The first inequality of (1) follows pointwise. Parseval for the distinct frequencies $2a$ gives $\|A\|_2^2=\sum_a\log^2 a$. The prime number theorem and the lower bound on $a$ give, eventually,

$$
\frac{\eta}{16}xL\le\|A\|_2^2\le 2xL,\qquad
\|\chi_0\|_2^2\le 8L^9/x .
$$

The lower bound is `shifts_energy_lower` in [FixedWeights.lean](Multisets/FixedWeights.lean). In particular there is an active prime. If $p$ is the least such prime, adding $d\,e((m-2p)\alpha)$ to $V$ changes $\widehat{AV}(m)$ by $d\log p$ and leaves every earlier coefficient unchanged. Induction over the sorted indices gives a continuous trigonometric polynomial interpolating **every** $D_m$ exactly. [FixedInterpolation.lean](Multisets/FixedInterpolation.lean) proves `fixedCutoff_interpolate`. This proves the first and third inequalities together, even with zero tolerance in the third. The successive corrections can be large.

## The exact minimum at a fixed cutoff

For $F=\chi B$, let $e_m=\widehat{AF}(m)-D_m$ and $P_c(\alpha)=\sum_{m\in S}c_m e(m\alpha)$. At tolerance $T\ge0$, the minimum of $\|F-V\|_2$ over all models obeying the coefficient inequalities is

$$
\sup_{c\in\mathbb C^S}
\frac{|\sum_m\overline{c_m}e_m|-T\sum_m|c_m|}
{\|\overline A P_c\|_2}.
\tag{2}
$$

The quotient is defined to be zero at a zero denominator, as in Lean. Interpolation ensures that the corresponding constraints are consistent. The proof of `optimal_model` also proves attainment. In particular, `best_fixedCutoff` realizes the minimum for $\chi_0$. Showing (2) is at most $R$ for this particular choice would suffice. The original target permits other cutoffs.

The lower bound on the minimum follows from Cauchy–Schwarz. For the reverse inequality [CoefficientTest.lean](Multisets/CoefficientTest.lean) separates the target vector from the sum of an ellipsoid and a box. The ellipsoid is the image of the radius-$R$ ball in the finite span of the functions $\overline A e(m\alpha)$. The box consists of complex errors of modulus at most $T$ in each coordinate. A separating functional gives a test $c$ violating the inequality. This argument produces a continuous correction in the finite span. [FixedDual.lean](Multisets/FixedDual.lean) applies it to the prime sums and proves `fixedArcBounds_iff`.

## A test on the actual prime counts

Both unknown functions can be removed at the cost of allowing slack in $T$. Put

$$
J(c)=\int_{\{A\ne0\}} |B(\alpha)P_c(\alpha)|\,d\alpha .
$$

For $b\ge0$, the statement `PrimeTest` in [FixedScalar.lean](Multisets/FixedScalar.lean) is the inequality

$$
\left|\sum_{m\in S}\overline{c_m}
   \big(\widehat{AB}(m)-D_m\big)\right|
\le UJ(c)+R\|\overline A P_c\|_2+bT\sum_{m\in S}|c_m|.
\tag{3}
$$

* Equation (1) implies (3) for all $c$ with $b=1$.
* For any fixed $0\le b<1$, (3) for all $c$ implies (1).

For the second implication, use $W=1-\chi$ and $G=B\overline{P_c}$. The supremum of $\Re\int WAG$ subject to $\|WA\|_\infty\le U$ is $UJ(c)$. Continuous choices

$$
W_d=U\,\frac{\overline{AG}}{\max(d,|A|\,|AG|)}\qquad (d>0)
$$

approach the supremum by dominated convergence. This is proved in [MinorPhase.lean](Multisets/MinorPhase.lean). Initially $W_d$ depends on $c$. The lemma `CoefficientTest.simultaneous` uses separation of an open convex set to obtain **one** admissible cutoff working for all $c$. The slack in $T$ permits both the limiting phase argument and this separation step.

## Unconditional range of (3)

The product coefficient bound, the prime number theorem and a uniform bound on the smooth profile give

$$
|\widehat{AB}(m)-D_m|\le 5xL^2
$$

eventually, uniformly in $m$. Therefore the middle term of (3) suffices by itself whenever

$$
5L^5\sum_m|c_m|\le\|\overline A P_c\|_2 .
\tag{4}
$$

There is a useful range where this can be verified without computing any spectral norm. Call the phases compatible when $\Re(\overline{c_m}c_n)\ge0$ whenever $m-2a=n-2a'$ for two active primes. Expanding the squared norm in [FixedOverlap.lean](Multisets/FixedOverlap.lean) gives

$$
\|\overline A P_c\|_2^2\ge\|A\|_2^2\sum_m|c_m|^2
$$

because every off-diagonal term has nonnegative real part. Thus (4) follows if

$$
400 L^9\left(\sum_m |c_m|\right)^2 \le \eta x\sum_m |c_m|^2.
\tag{5}
$$

[FixedSparse.lean](Multisets/FixedSparse.lean) proves `primeTest_concentrated` with $b=0$. Nonnegative coefficients always have compatible phases. Arbitrary complex coefficients are allowed when the sets $\{m-2a\}_a$ are disjoint for different $m$. Spacing by at least $\eta x/2$ is sufficient.

By Cauchy–Schwarz, (5) holds on any set of at most $\eta x/(400 L^9)$ indices. On **every separated set of this size**, `fixedArcBounds_separated` proves all three bounds in (1) simultaneously, with $\chi=1$ and exact coefficient values. This uses (2) with $F=B$ and $T=0$. There is no claim that the models chosen for different subsets agree.

## More tests on the full rough set

Write $W=\sum_m |c_m|$ and $E=\|\overline A P_c\|_2$. The following three arguments independently prove (3) with $b=1/2$. They allow arbitrary complex coefficients.

### A uniform saving at high energy

For every fixed $\varepsilon>0$, [SievedTests.lean](Multisets/SievedTests.lean) proves

$$
\sup_{m\in S} |\widehat{AB}(m)-D_m|\le\varepsilon xL^2
\quad\text{for all sufficiently large }x.
\tag{6}
$$

To see the saving, fix a finite set $Q$ of odd primes. For large $x$, every $p\in Q$ is below $\eta x/4$. The roughness condition gives $p\nmid m$. If $2a\equiv m\bmod p$, then $p$ divides the product of the other two primes, which is impossible on the support of the bump. Thus we can delete one unit class for $a$ at each $p$.

[ShiftSieve.lean](Multisets/ShiftSieve.lean) proves that the number of primes $a\le x$ surviving these exclusions, multiplied by $L/x$, tends uniformly in such $m$ to

$$
\prod_{p\in Q}\left(1-\frac{1}{p-1}\right).
$$

The induction uses the prime number theorem for each unit class of a **fixed** modulus. Uniformity follows from finiteness of the classes. The product can be made arbitrarily small before choosing $x$. Each surviving shift contributes at most $2L^3$ by unique factorization, and $|D_m|\ll_\eta x$. This proves (6). Consequently `primeTest_sieved` covers $E\ge\varepsilon L^5 W$. The threshold in $x$ depends on $\varepsilon$.

### A bounded coefficient error at low energy

Let $H=\sum_a\log a$ over the active interval and form the polynomial

$$
V_0(\alpha)=\frac{x}{H}\sum_{0\le n\le x^2} M(n/x^2)e(n\alpha).
$$

[ProfileRegularity.lean](Multisets/ProfileRegularity.lean) proves a Lipschitz bound for the product profile. For every $m\in S$ and every active $a$, eventually $0\le m-2a\le x^2$. Shifting the argument of $M$ by $2a/x^2$ changes its value by $O_\eta(1/x)$. In the coefficient of $AV_0$ we average these values with weights $\log a/H$ and multiply by $x$. Thus [SampledProfile.lean](Multisets/SampledProfile.lean) and [SmoothModel.lean](Multisets/SmoothModel.lean) give

$$
\|V_0\|_2\le C_\eta x,\qquad
\sup_{m\in S}|\widehat{AV_0}(m)-D_m|\le C_\eta .
$$

Since $\|B\|_2\le 3xL$ eventually, Cauchy–Schwarz bounds the left side of (3) by $4xLE+C_\eta W$. Taking $C_\eta\le x/(4L^3)$, [LowEnergyTests.lean](Multisets/LowEnergyTests.lean) proves (3) whenever

$$
4L^5 E\le J(c)+LW/4.
\tag{7}
$$

In particular $16L^4E\le W$ suffices regardless of $J(c)$. This uses the integral and coefficient allowances of (3). The global estimate $\|B-V_0\|_2\le4xL$ by itself falls short of the target $x/L^3$ in (1).

### Local correction at any energy

For $I=\{m:c_m\ne0\}$ put $N(I)=\{m-2a:m\in I,\ a\text{ active}\}$. Only the frequencies in $N(I)$ enter the coefficients indexed by $I$. Replace $\widehat B(n)$ by $\widehat V_0(n)$ on $N(I)$ and keep every other coefficient of $B$. Each change has modulus at most $3L^2$ eventually. Orthogonality bounds the squared cost by $9L^4|N(I)|$. With $\chi=1$, [LocalModel.lean](Multisets/LocalModel.lean) therefore proves all three bounds of (1) on $I$, with half the coefficient tolerance, whenever

$$
9 L^{10}|N(I)|\le x^2.
\tag{8}
$$

[LocalTests.lean](Multisets/LocalTests.lean) proves (3) in this range. Two useful sufficient conditions follow.

* Any support with $|I|\le x/(18L^9)$ works since there are at most $2x/L$ active primes. No phase or separation hypothesis is needed.
* Any support in an interval $[b,b+r)$ of nonnegative integers with $r\le x^2/(18L^{10})$ works since $|N(I)|\le r+2x$.

The correction depends on $I$. Summing the local squared costs over a cover of the whole frequency range can exceed $x^2/L^6$.

## Exact remaining condition

`RemainingTests` asks for (3) with $b=1/2$ when (4) fails. [RealTests.lean](Multisets/RealTests.lean) proves that a counterexample to (3) always gives a real one. Write $r$ for the complex sum on the left before taking the modulus. Take $z=r/|r|$ if $r\ne0$ and $z=1$ otherwise. For $u_m=\Re(zc_m)$ the discrepancy becomes $|r|$, because each coefficient difference is real. Moreover

$$
2|P_u(\alpha)|\le |P_c(\alpha)|+|P_c(-\alpha)|.
$$

The weights $|A|$ and $|B|$ are even. Reflection invariance of Haar measure shows that both $E$ and $J$ decrease weakly, as does $W$. Nonzero real tests can then be normalized by homogeneity.

For **each fixed** $\varepsilon>0$, `remainingTests_iff_middle` in [MiddleTests.lean](Multisets/MiddleTests.lean) proves that `RemainingTests` is equivalent to checking (3) with $b=1/2$ for signed real tests satisfying **all** of

$$
W=1,\qquad
9L^{10}|N(I)|>x^2,\qquad
\frac{J(c)+L/4}{4L^5}<E<\varepsilon L^5 .
$$

The quantifiers are still for each fixed $\eta$ and all sufficiently large $x$. An arbitrarily small fixed $\varepsilon$ does not empty this interval as $x$ grows. Proving cancellation for these tests remains open here. The theorem `rates_of_middle` gives the three distance-two rates **conditional on** this outstanding estimate.

The note [Arithmetic estimates for the middle tests](Middle-tests.md) describes a further unconditional case using energy near the peaks of $A$. It also constructs a model from odd squarefree moduli and derives a sufficient criterion for the entire range in terms of three quantitative estimates on primes.
