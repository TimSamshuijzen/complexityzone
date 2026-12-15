# Lower bounds for one fixed pattern

Fix an admissible set $H$ of $k\ge1$ distinct nonnegative offsets.
Use the [single-cutoff convention](WINDOWS.md). Write $R(z)=R_H(x,z)$
for the number of $0\le n\le x$ for which no $n+h$ with $h\in H$ has
a prime divisor at most $z$. Write $r_z=\rho_H(z)$ and $X=x+1$.
Thus $X r_z$ is the prediction from complete periods of the sieve.

**The remaining problem.** At
$y=\lfloor\sqrt{x}\exp(-\sqrt{\log x})\rfloor$ the proof below gives a
lower bound with an explicit error term. It does not show that the
bound is positive there for general $k\ge2$. The new unconditional
positive bounds use smaller cutoffs. All offsets are fixed, including
in the error term, and the proof uses no average over patterns.

## Proven positive fractions

Let $\log z(x)/\log x\to\alpha>0$. Each conclusion holds for **all
sufficiently large integers** $x$.

| Pattern | Cutoff exponent | Lower bound for $R(z)/(Xr_z)$ |
| --- | --- | --- |
| Any admissible pair | $\alpha=1/5$ | $3/25$ |
| Any admissible pair | $0<\alpha<60/293$ | $9/1000$ |
| Any admissible $H$ | $0<\alpha<1/(6k+1)$ | Any fixed $d<1-((6k+1)\alpha)^{4k}$ |

[PairLower.lean](TupleTransfer/PairLower.lean) and
[UniformLower.lean](TupleTransfer/UniformLower.lean) prove the table.
By [the density limit](TupleTransfer/Cutoffs.lean),
$r_z(\log x)^k\to S_H(e^{-\gamma}/\alpha)^k>0$, with $S_H$ the singular
series. For twins, `twins_lower` specializes the second row to
$z=\lfloor x^{10/49}\rfloor$. This gives order $x/\log^2 x$.
Away from finitely many starts with a member below 2, each member then has
at most four prime factors counted with multiplicity. Indeed five factors
larger than $z$ would give a product larger than $x^{50/49}$.

For the specific cutoff $z=\lfloor x^{41/200}\rfloor$, the subsequent
[progression estimate](PARTNERS.md#extending-the-positive-fraction)
gives $R(z)/(Xr_z)\ge 3/1000$ for every admissible pair at all
sufficiently large $x$. This extends the range of the second row
by estimating deletions just beyond the grid cutoff.

For context, [Ford's sieve notes, §3.1 and Table 1](https://ford126.web.illinois.edu/sieve2023.pdf#page=38)
give the stronger classical dimension-two sifting limit bound $4.2665$.
Even its reciprocal is below $0.235$. Here the contribution is a
self-contained Lean derivation with explicit lower fractions and a
quantitative comparison with the requested cutoff. The classical
sifting limit is not an input to the proof.

## What must happen between the fifth root and the final cutoff

For pairs put $u=\lfloor x^{1/5}\rfloor$, $L=\sqrt{\log x}$.
For a prime $u<p\le y$ let $\nu_p$ be the number of residues occupied
by the offsets modulo $p$. For all sufficiently large $x$ it equals 2
throughout this interval. Write $D_p=R(p-1)-R(p)$ for actual deletions.

For any $A\ge0$, call $p$ exceptional if

$$
 D_p>A\,\frac{\nu_p}{p}R(p),\qquad
 E_x(A)=\sum_{\substack{u<p\le y\\p\ \mathrm{exceptional}}}\frac1p .
$$

This compares deletions with the **post-deletion** survivor count.
The comparison works even at a step that kills the last survivor.

[Theorem `pair_survival`](TupleTransfer/FixedSurvival.lean) proves the
following bound for all sufficiently large $x$, simultaneously for all
$A\ge0$.

$$
 \boxed{R(y)\ \ge\ X r_u
   \left[\frac3{25}\left(\frac{r_y}{r_u}\right)^A-90 E_x(A)\right].}
$$

To see it, a good step gives $R(p-1)\le (1+A\nu_p/p)R(p)$.
Since $1+Av\le(1-v)^{-A}$ for $0\le v<1$, their combined cost is at
most $(r_u/r_y)^A$. On an exceptional step, the class estimate gives
$D_p\le45 X r_{p-1}\nu_p/p\le90 X r_u/p$. In the forward lower bound
each additive loss is multiplied by factors at most one. This proves
the formula, with the general finite inequality in
[Exceptional.lean](TupleTransfer/Exceptional.lean).

### A concrete sufficient estimate

Take

$$
 A_x=\frac{\log(L/1000)}{\log(r_u/r_y)}.
$$

We have $r_u/r_y\to25/4$ and eventually $L>1000$, so $A_x$ grows like
$\log\log x/(2\log(25/4))$. The local tolerance therefore grows.
[Theorem `pairs_of_rare`](TupleTransfer/FixedSurvival.lean) proves that

$$
 \boxed{E_x(A_x)\le 1/L\quad\text{for arbitrarily large }x}
$$

would imply infinitely many prime pairs with these exact offsets.
This is the **unproved estimate**. In the other direction,
`persistent_loss` proves that finitely many pairs would force
$E_x(A_x)>1/L$ for every sufficiently large $x$.

Here is the numerical margin in the implication. The retained fraction
is $1000/L$. The estimate would leave at least $(120-90)Xr_u/L$ starts.
Since $r_u\log^2 x\to(25/4)P_H$, where $P_H=S_H(2e^{-\gamma})^2$,
the coefficient would be $187.5 P_H$. This exceeds $180 P_H$, the new
sufficient constant in [`pairs_of_nearRoot`](TupleTransfer/LastPrimes.lean).
The proof uses this strict margin to handle the limiting and endpoint
errors. It makes no claim about how large $x$ must be.

For any $k\ge1$, [`tuples_of_rare`](TupleTransfer/FixedSurvival.lean)
uses $u=\lfloor x^{1/(2(6k+1))}\rfloor$ and replaces $1000$ by $7Kk$
with $K=1+4(2(6k+1))^k$. The same $E_x(A_x)\le1/L$ suffices.
[ExceptionTest.lean](TupleTransfer/ExceptionTest.lean) also allows other
starting depths and lower fractions.

### Why the remaining estimate needs more information

Even the improved upper class bound controls $D_p$ relative to
$X r_{p-1}$, whereas exceptionality depends on the number of actual
survivors $R(p)$. An upper bound relative to the model becomes less
informative as the actual count falls.

A simple real-valued example illustrates the gap in the aggregate estimates.
On $u\le z\le y$ take $T(z)=X(r_z-r_y)$. It starts at a fraction
$1-r_y/r_u\to21/25$ of $Xr_u$, drops by exactly $X(r_{p-1}-r_p)$ at
each prime, and ends at zero. Thus even a stronger starting fraction
and a loss factor of one in these two inequalities allow extinction.
This example only concerns the inequalities. It does not realize the
residue classes of an integer sieve. Controlling how often a forbidden
class is unusually crowded among the remaining starts would use that
additional arithmetic structure.

The [follow-up analysis](THRESHOLDS.md) gives unconditional estimates
on the weighted exceptional-prime sums, a criterion on finitely many
thresholds and a fixed-power test for a positive normalized lower limit.

## Proof of the positive fractions

The Lean namespace is `TupleTransfer.Lower`.

1. **Keep the signs.** For one class modulo $Q$ coprime to the primes
   already sieved, let $t$ be the counting interval length divided by $Q$.
   Write $e$ for the count divided by $t\rho$ minus one. The recurrence
   [`signed_step`](TupleTransfer/ClassError.lean) uses the Chinese
   remainder theorem on the classes removed by the next prime. If each
   removed class has error at least $-f$, then
   $(e_{\rm new}+f)\rho_{\rm new}\le(e_{\rm old}+f)\rho_{\rm old}$.
   Reversing both signs gives the other inequality.
2. **Measure depth using the actual density.** Put
   $w=\rho(\log t-B)^k/C$ for $\log t>B$.
   [DepthScale](TupleTransfer/DepthScale.lean) takes
   $C>S_H e^{-k\gamma}$ and $S>1$ arbitrarily close to their limits.
   After a fixed prime index, $\rho_{\rm old}(\log p)^k\le C$ and
   $\rho_{\rm old}\le S\rho_{\rm new}$. Choose $B$ sufficiently large
   that the initial finite inclusion–exclusion error is negligible.
   [DepthStep](TupleTransfer/DepthStep.lean) shows that $w_{\rm new}\ge a^k$
   ensures $w_{\rm child}\ge(a-1)^k$ when $t$ is replaced by $t/p$.
3. **Cross one band.** Let $a<b$. If the signed error is bounded by
   $e$ above depth $b$, and the opposite error by $f$ above $a-1$,
   [Band](TupleTransfer/Band.lean) gives a bound $d$ above $a$ if
   $d\ge e$ and $(d+f)a^k\ge S(e+f)b^k$. The factor $S$ accounts for
   the prime crossing $b$. The lower error can always be capped at one.
4. **Close the recursion.** [PowerTail](TupleTransfer/PowerTail.lean)
   bounds $|e|w^4$ beyond the last grid point.
   [Bootstrap](TupleTransfer/Bootstrap.lean) proves the grid and the
   tail together by induction on the prime index. Within one stage the
   grid descends from the highest depth. Every use of a bound on a
   removed class is at an earlier prime index. This avoids assuming
   an estimate at an infinite starting depth.
5. **Check the numbers.** The pair grid has $a=j/60$, $120\le j\le840$,
   $D=10^{10}$, $S=1+1/D$. The two error columns are in units of $1/D$.
   For a current entry $v$, next entry $w'$ and opposite entry $r$,
   [GridRule](TupleTransfer/GridRule.lean) checks
   $(D+1)(w'+r)(j+1)^2\le D(v+r)j^2$ unless the trivial lower bound applies.
   [Certificate](TupleTransfer/Certificate.lean) also checks the junction
   with the power tail. [PairTable](TupleTransfer/PairTable.lean) uses
   kernel reduction for all 720 rows. Run
   `python3 checks/sieve_grid.py` from the parent Lean directory to
   regenerate and compare the columns. The
   [generator](../checks/sieve_grid.py) is outside the trusted proof.
6. **Return to integer cutoffs.** [LowerTransfer](TupleTransfer/LowerTransfer.lean)
   sends $C$ close enough to $S_H e^{-k\gamma}$ to use any $a$ with
   $a\alpha<1$. Rows 293 and 299 give the two lower fractions. Row 120
   gives an upper error $10.060457434$ at depth 2. Extending by
   monotonicity to depth $199/200$ gives a class count at most 45
   times the prediction. [LastPrimes](TupleTransfer/LastPrimes.lean)
   uses this bound through $\sqrt{x}$ and replaces the much larger
   constant in the [earlier loss estimate](WINDOWS.md).
