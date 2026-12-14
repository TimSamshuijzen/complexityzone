# Arithmetic estimates for the middle tests

The target is [`MiddleTests ε`](Multisets/MiddleTests.lean). The [fixed-arc note](Fixed-arcs.md#exact-remaining-condition) gives its exact range. **The full theorem and the three unconditional distance-two rates are still open in this Lean development.**

Two results apply directly to that target.

* [`primeTest_peaks`](Multisets/PeakTests.lean) proves the test unconditionally when little of its energy comes from peaks of the prime-shift sum.
* [`middleTests_of_windows`](Multisets/ProductWindows.lean) proves the entire statement from three arithmetic estimates. They concern primes in progressions, a prime exponential sum away from rationals and a finite sum of squares for products of primes. The cutoff and approximating polynomial are explicit.

Throughout, fix $0<\eta<1/2$, put $L=\log x$ and use the shift and product polynomials $A,B$ of [the fixed-arc note](Fixed-arcs.md). Write $w$ for the smooth bump, $F$ for `productProfile` and $\mathfrak S$ for `singularConstant`. The predicted coefficient is $D_m=x(\eta/4)\mathfrak S F(m/x^2)$.

## An unconditional case inside the middle range

Let $\chi_0$ be the original cutoff based on $|A|$, with $U=x/L^4$. It vanishes where $|A|\le U/2$ and equals one where $|A|\ge U$. For $P_c=\sum_m c_m e(mt)$ write

$$
W=\sum_m |c_m|,\qquad
E=\|\overline A P_c\|_2,\qquad
E_0=\|\overline{\chi_0 A}P_c\|_2 .
$$

For all sufficiently large $x$, the required test holds whenever

$$
16 L^4 E_0 \le 3E+W.
\tag{1}
$$

There is no sign, support or spacing condition. In particular, a failing normalized middle test must have $16L^4 E_0>3E+1$.

The proof uses the sampled polynomial $V_0$ normalized by the shift mass $H_A=\sum_a\log a$. For each active prime $a$ the finite-difference estimate below applies with period $2a$. Summing over $a$ shows that the unnormalized sample $P$ satisfies $\|(H_A-A)P\|_2\ll_\eta H_A$. We have $H_A\gg_\eta x$ and, eventually, $H_A|1-\chi_0|\le 2|H_A-A|$. Hence [PeakModel.lean](Multisets/PeakModel.lean) proves $\|(1-\chi_0)V_0\|_2\ll_\eta 1$.

On the retained part use
$$
A\chi_0 B=\chi_0 A(B-V_0)+A\chi_0 V_0 .
$$
Cauchy–Schwarz bounds the first pairing by $4xLE_0$. The second differs from the predicted pairing by at most $K_\eta E+C_\eta W$. Each constant is eventually at most $x/(4L^3)$. Equation (1) puts the sum of these bounds within $(x/L^3)(E+W/2)$. The discarded part costs at most $UJ(c)$ as before.

## Constructing the arithmetic model

For an odd prime $p$ set
$$
f_p(n)=
\begin{cases}
-1 & p\mid n,\\
1/(p-1) & p\nmid n.
\end{cases}
$$
For a finite set $S$ of odd primes put $q_S=\prod_{p\in S}p$. Include the empty set, with $q_\varnothing=1$. The sum below runs over $q_S\le Q$, so the number of terms is at most $Q$. Define

$$
\rho_Q(n)=2\,\mathbf 1_{2\nmid n}
  \sum_{q_S\le Q}\prod_{p\in S} f_p(n),\qquad
V_Q(t)=\sum_{0\le n\le x^2}\rho_Q(n)F(n/x^2)e(nt).
$$

[DensityWeight.lean](Multisets/DensityWeight.lean) proves $|\rho_Q(n)|\le 2Q$. These coefficients are independent of the test vector and the observed shift counts.

### Arithmetic mean

A rough target $m$ is coprime to every prime at most $Q$ when $Q<\eta x$. Among the $p-1$ unit classes for $a$, exactly one gives $p\mid m-2a$. The resulting mean of $f_p(m-2a)$ is
$$
\frac{-1+(p-2)/(p-1)}{p-1}=-\frac1{(p-1)^2}.
$$

[ShiftAverages.lean](Multisets/ShiftAverages.lean) proves the product formula with errors for the actual prime shifts. For $r\le Q$, assume the sum of $\log a$ over the shift interval in each unit class modulo $r$, divided by $x$, differs from $(\eta/4)/\varphi(r)$ by at most $\delta$ (the Lean hypothesis uses strict inequality). Inserting $p$ replaces a progression sum $T_r$ by $(T_r-pT_{rp})/(p-1)$, where the progression is specified by $m\equiv 2a\bmod r$. The error grows by at most a factor $p$. This costs at most $q_S\delta$ per term.

[SingularSeries.lean](Multisets/SingularSeries.lean) proves the quantitative truncation bound

$$
\left|\mathfrak S-2\sum_{q_S\le Q}
 \prod_{p\in S}\frac{-1}{(p-1)^2}\right|\le C/\sqrt Q.
$$

Indeed every omitted term gains a factor $1/\sqrt Q$ after weighting it by $\sqrt{q_S}$. The resulting absolute sum is bounded by $2\exp(\sum_{n\ge1}4n^{-3/2})$. The proof expands finite Euler products first and then takes their limit. Consequently the discrepancy of $x^{-1}\sum_a(\log a)\rho_Q(m-2a)$ from $(\eta/4)\mathfrak S$ is at most $2Q^2\delta+(\eta/4)C/\sqrt Q$.

### Coefficient error

[RamanujanModel.lean](Multisets/RamanujanModel.lean) uses the Lipschitz bound on $F$ to replace $F((m-2a)/x^2)$ by $F(m/x^2)$ at total cost $O_\eta(Q)$. For $2\le Q$, $Q^2\le x$ and $\delta=Q^{-3}$, [ModelAccuracy.lean](Multisets/ModelAccuracy.lean) proves
$$
\sup_{m\ \mathrm{rough}}|\widehat{AV_Q}(m)-D_m|
 \le K_\eta x/\sqrt Q .
\tag{2}
$$

The two conclusions use different information about the cutoff.

* `ramanujan_growing` unconditionally gives some $Q(x)\to\infty$ making the error $o_\eta(x)$. It uses the project’s fixed-modulus progression theorem and caps the growing cutoff at $\lfloor\log x\rfloor$.
* `ramanujan_log` gives the required $x/(2L^3)$ error when $Q\ge L^8$ and the progression estimate holds at that $Q$. Convergence of an unspecified growing cutoff does not imply $Q(x)\ge L^8$.

## Concentration at rational frequencies

Write $z_d(t)=(x/Q)|1-e(2dt)|$. The continuous minor-arc mask in [RationalCutoff.lean](Multisets/RationalCutoff.lean) is
$$
G(t)=\prod_{1\le d\le Q}\min(1,\max(0,z_d(t)-1)).
$$
It is zero if any $z_d\le 1$, and one when every $z_d\ge 2$. The major arcs are the union $\mathcal M=\{t:\exists\,1\le d\le Q,\ z_d(t)<2\}$.

For any multiplier $v$ of period $k\le 2x$ with $|v|\le 2$, define $P_v=\sum_{0\le n\le x^2}v(n)F(n/x^2)e(nt)$. [PeriodicDifference.lean](Multisets/PeriodicDifference.lean) proves
$$
\|(1-e(kt))P_v\|_2 \le 4\,\operatorname{Lip}(F)k/x.
$$
After shifting by $k$, the multiplier agrees and the smooth weight changes by at most $\operatorname{Lip}(F)k/x^2$. The same bound holds across the ends by $F(0)=0$ and $F(y)=0$ for $y\ge1$. Orthogonality gives the displayed estimate.

Each term of $V_Q$ uses $k=2q_S$ and $G(t)\le z_{q_S}(t)$. Summing the resulting bounds in [ModelLocalization.lean](Multisets/ModelLocalization.lean) gives, unconditionally,
$$
\|G V_Q\|_2\le K'_\eta Q\le x/(2L^3)
\qquad (Q^2\le x,\ x\text{ sufficiently large}).
\tag{3}
$$

## The remaining estimates

For each fixed $\eta$ and all sufficiently large $x$, it suffices to find integers $Q,H>0$ with $L^8\le Q$, $Q^2\le x$, $4HQ\le x$ satisfying all three bounds below.

1. **Progressions.** `IntervalUniform` holds on $(\eta x/4,\eta x/2]$ for every modulus through $Q$ with error $Q^{-3}$.
2. **Prime exponential sum.** `ShiftMinor` gives $|A(t)|\le x/L^4$ wherever every $z_d(t)>1$.
3. **Product variance.** Let $r(n)$ be the sum of $w(b/x)w(c/x)\log b\log c$ over ordered prime pairs $b,c\le x$ with $bc=n$, minus $\rho_Q(n)F(n/x^2)$. Extend $r$ by zero outside $[0,\lfloor x^2\rfloor]$. The required bound is
$$
\sum_{d=1}^Q\sum_{n=0}^{\lfloor x^2\rfloor+2dH}
\left|\sum_{j=0}^{H-1}r(n-2dj)\right|^2
\le \left(\frac{Hx}{4L^3}\right)^2 .
\tag{4}
$$

[ProgressionWindows.lean](Multisets/ProgressionWindows.lean) and [ProductWindows.lean](Multisets/ProductWindows.lean) prove the left side of (4) dominates $(H/2)^2\int_{\mathcal M}|B-V_Q|^2$. The multiplier $\sum_{j<H}e(2djt)$ has modulus at least $H/2$ on the corresponding arc. Expanding its product with $B-V_Q$ and using orthogonality gives precisely the moving sums in (4). This argument includes overlapping arcs and the boundary terms.

One may instead prove $\int_{\mathcal M}|B-V_Q|^2\le (x/(2L^3))^2$ directly. [RationalTransfer.lean](Multisets/RationalTransfer.lean) combines this with (3) to bound $\|(1-G)B-V_Q\|_2$ by $x/L^3$. The prime exponential sum controls $\|GA\|_\infty$, and (2) handles the predicted coefficients. The resulting bound is valid for **every** complex test, hence for `MiddleTests ε` for every $\varepsilon$. These are sufficient conditions. The three arithmetic estimates above have not been proved in Lean here.
