# Bitstring sieve: Lean 4 formalization

Lean 4 / Mathlib formalization of

> Tim Samshuijzen, *The Hardy-Littlewood k-Tuple Conjecture in the Distribution of Numbers
> Coprime with the Primorial* (January 2025; until December 2026 the title began with
> "Proof of"),
> `../TheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.tex`

The formalization follows the paper section by section. It was made from the revision of
July 2026. The [corrections](#corrections-to-the-paper) that it found are in the revision
of December 2026, and the equation numbers below are those of the paper. It compiles with
Lean 4.19.0 and Mathlib v4.19.0.

## Result

| | |
| --- | --- |
| Theorems in the project | 2674 |
| Proved completely (no `sorry`) | 2674 |
| Theorems that contain or depend on a `sorry` | **0** |
| Open statements, written as definitions (hypotheses) | 7 |
| Axioms | Lean's three standard axioms only; no `native_decide` |

`BitstringSieve/Audit.lean` reports the theorem count during the build. It checks for
unfinished proofs, unexpected axioms and changes to the status of the seven definitions.

The separate [transfer from the multiset grid](transfer/README.md) proves
`HardyLittlewood {a}` for every singleton and an averaged asymptotic for every
fixed nonempty pattern. One offset stays fixed. The others vary by small
multiples of a growing primorial. The proof also gives a criterion for the
fixed pattern in terms of centered prime correlations and a criterion for
twins in terms of the grid's diagonal zero fraction. The transfer has its
own build and audit, outside the counts above.

The [explicit cutoff theorem](transfer/SLOW_CUTOFF.md) takes the
primorial up to $\lfloor(\log\log x)^{1/3}\rfloor$ in this average.
The Lean 4.32.2 Chen package proves the shared `Slow` condition using
its verified distribution estimates. The average still leaves the
original fixed pattern open when it has two or more offsets.

The [mean-square theorem](chen/MEAN_SQUARE.md) proves the
Hardy–Littlewood asymptotic for almost all even gaps through $H$
whenever $x/(\log x)^A\le H\le x$ for any fixed nonnegative
integer $A$. The [shorter-window proof](chen/SHORT_WINDOWS.md) also
allows any subset of the even gaps through $x$ with at least
$x/(\log x)^A$ elements. The mean squared relative error
is $O((\log\log x/\log x)^2)$, uniformly in $H$. This is an
unconditional result for actual prime pairs in the Lean 4.32.2 build.
The exceptional gaps may include 2 at every scale.

The [prime-error band proof](chen/PRIME_BANDS.md) gives a power
bound linear in the width $J$ for every $J\ge1$. The imaginary
part has an additional logarithmic saving. The [real-part
estimate](chen/ADAPTIVE_WINDOWS.md) now gives the same mean-square
rate for all $H_0(x)\le H\le x$, where a single endpoint defined
from prime Fourier data satisfies $H_0(x)=o(x/(\log x)^A)$ for
every fixed $A$. The [separation proof](chen/POWER_WINDOWS.md)
raises the unconditional width certified from the progression level
$k$ from $k^7$ to $k^{43}$. It also gives a sufficient cutoff using
root-mean-square errors for $q\le\log^{32}(2x)$. The separate
[power-range proof](power/README.md) derives the short-interval
estimate in Lean 4.33.1 from the Riemann hypothesis for Dirichlet
$L$-functions ([Dirichlet GRH](DIRICHLET_BOUNDS.md#1-which-result-is-available)).
The project proves the implication and imports the Dirichlet GRH
theorem from an external Lean proof.
With it the [local large sieve](power/ROOT_BANDS.md) gives the
mean-square limit and relative rate throughout
$\sqrt{2x}(c\log(2x))^{18}\le H\le x$ for a fixed $c\ge64$.
The [phase estimate](power/ROOT_BANDS.md#3-away-from-the-small-denominators)
keeps nearby frequencies together and restores the exact cutoff $N/m$.
The [signed dyadic identity](power/PowerRange/BandSwitch.lean)
cancels the small cofactors before applying the
[Type II moment](power/PowerRange/Complement.lean) to the remainder.
An explicit sufficient cutoff is $\sqrt{2x}\log^{18}(2x)\log\log(2x)$.
For every fixed $\varepsilon>0$ this eventually includes all
$x^{1/2+\varepsilon}\le H\le x$.

The [pair results and input ledger](transfer/PAIR_RESULTS.md) give
two unconditional theorems in that build. Every fixed admissible pair
has arbitrarily large starts with both members squarefree products of
at most **three** primes. A triangular average of prime counts over
positive even gaps has lower limit at least $1-a$ in the stated
normalization when $H=o(x)$ and $\log x/H\to a$.

The [short-gap theorems](transfer/GAPS.md) give an upper bound
$17\,\mathfrak S(\{0,d\})x/\log^2 x$ simultaneously for every positive
even $d$ once $x$ is sufficiently large. A positive proportion of the
gaps below $\lceil 2\log x\rceil$ each carry at least $x/(2\log^2 x)$
prime pairs. Even with **consecutive** primes up to $x$, a positive
proportion each occur at least $x/(4\log^2 x)$ times. The qualifying
gaps can vary with $x$.

For [every admissible pattern](transfer/ALMOST_TUPLES.md) with $k$
offsets there are arbitrarily large starts at which the whole product
is squarefree and each member is greater than one with at most
$\lfloor(9k+7)/4\rfloor$ prime factors. The members can simultaneously
avoid all primes up to any prescribed bound.

The [shifted Chen package](chen/README.md) strengthens the fixed-pair
factor bound. At arbitrarily large starts the smaller member is prime
and the larger is prime or a product of two distinct primes. It uses
the same `Admissible` and `singularSeries` definitions in a separate
Lean 4.32.2 build, outside the counts above. In a [longer pattern](chen/README.md#longer-patterns)
the same prime and almost-prime conditions can hold at a chosen pair
while every other member has at most $16\log\log n$ factors at start $n$.

The [50-tuple package](gaps/README.md) proves that every admissible
pattern with at least 50 offsets contains a fixed pair that is prime
together at arbitrarily large starts. Some positive difference at most
246 thus occurs infinitely often. Among all positive integers, the
differences with this property have lower natural density at least
$1/30258$. The same pairs satisfy `WindowSupply`. The proof leaves the
choice of pair open and allows intervening primes. This separate Lean
4.33.1 build uses the general tuple theorem from PrimeGapsLib.

**Fixed gap two remains open.** The designated hypothesis is
[`TupleTransfer.FixedGap.SignedDivisorEstimate`](transfer/TupleTransfer/SignedDivisors.lean).
Lean proves that it would imply infinitely many twins. It keeps both
the signed tail and the error on its complement, whose evaluation is
argued on paper. None of the later range deletions is assumed in the
Lean proof. The earlier conditional tests below are retained for
reference. Further refinements using only least-factor bands or
member counts are paused pending information about the parity of the
unmarked factors at the actual shift.

The [fixed-pattern results](transfer/WINDOWS.md) prove Mertens' product
theorem and the equivalence between equation (16) with `c = (e^γ/2)^k`
and Hardy–Littlewood for every admissible pattern. They give a quantitative
bound on how many composite tuples survive when the sieve stops early.
A lower bound for survivors of order `x/(log x)^(k+1/2)` at the specified
cutoff, with a sufficient constant, would imply infinitely many prime tuples.

The [fixed-pattern lower bounds](transfer/LOWER.md) prove that at the
fifth root of `x` every admissible pair retains at least 12% of the
complete-period prediction for all sufficiently large `x`. They also
give a smaller positive fraction through `x^(10/49)` and a bound in
every dimension. At the cutoff near the square root, the remaining
question is how often a prime removes an unusually large share of the
surviving starts.

The [exceptional-prime analysis](transfer/THRESHOLDS.md) bounds the
combined deletions from those primes and gives an equivalent condition
for a positive lower bound of order `x/(log x)^k`. It includes a finite
check of the twin deletion ratios for all `10000 ≤ x < 10^10`.

The [weighted transfer](transfer/WEIGHTED.md) gives a sufficient
threshold-two estimate for pairs. It also identifies which rates of
decay of the weighted sums preclude extinction in a real-valued model
on the same sequence of primes.

The [arithmetic comparison at each prime](transfer/COLLISIONS.md)
counts partners of a deleted start that share exactly the prime of
deletion and partners that survive it. Lean bounds the remaining
population using these counts. The notes give explicit sufficient
estimates for any fixed admissible pair, including twins.

The [bounds on exceptional classes](transfer/PARTNERS.md) extend the
unconditional lower bound for pairs through `x^(41/200)`. They also
give a sufficient test for positive normalized prime counts. A separate
integer scan verifies the local comparison for twins at every integer
from 100,000 through one billion.

The [residue and intersection estimates](transfer/CONCENTRATION.md)
bound every residue by 1.995 times the current mean through
`x^0.1617` for admissible pairs. A second approach counts overlaps
of up to three primes on the fifth-root survivor set. It gives a
positive lower bound at the square root if a single signed error is
small enough. The estimate for arbitrarily large cutoffs remains open.

The [conditional intersection bounds](transfer/CONDITIONING.md)
combine the double and triple errors for each pair of obstructing
primes. An optimized bound always improves or matches the cubic.
A restricted test omits all intersections involving two primes above
`x^(2/5)`. It gives a sufficient estimate for prime pairs.

The [adaptive gain bounds](transfer/GAINS.md) use the prime products
on each tuple member to bound the improvement over the cubic at any
initial cutoff of at least two. For every fixed admissible pair at
`floor(x^(2/25))`, Lean proves that the gain eventually reaches at
least 1/1400 of the starting count. A positive proportion at the
fifth-root cutoff remains open.

The [signed product estimates](transfer/SIGNED.md) bound the contribution
from products above `x^(9/10)` by 2.64% of the starting count for every
sufficiently large cutoff. The remaining estimate includes single hits
and products at most `x^(9/10)`.

For twins, [reflection of mixed intersections](transfer/REFLECTION.md)
counts both assignments of a pair of trial primes in a single progression.
The maximum occupancy of that progression bounds the intersection.
Every ordered mixed occurrence above `x^(9/10)` also improves the
signed upper bound by at least 1/12.

The [six-hit analysis](transfer/SHARING.md) shows that the large
pairs at such a start share a prime. Keeping the original short
sum and sharing unused credit across pairs guarantees at least
1/4 per ordered mixed tail occurrence and 7/6 at six hits.

The [weighted least-factor recurrence](transfer/MARGINALS.md) bounds
the full shared credit from separate counts on the two members.
Keeping the six-hit count gives an additional nonnegative payment
over the preceding bound. The signed short-product estimate remains open.

The [switched semiprime estimates](SWITCHED_SEMIPRIMES.md) isolate
the long part of a mixed divisor count on squarefree fifth-root
survivors. Lean checks the divisor inequality for prime pairs, the
least-factor test, the determinant progression and a finite upper sieve.
The analytic arguments on paper bound the full long term and show
that each dyadic range of the progression length parameter costs
`O(X/log³ X)`. The sign needed for infinitely many twins remains open.

The [absent divisor estimate](ABSENT_DIVISORS.md) proves that a
positive proportion of eligible ternary splits have no neighboring
divisor in the required interval at gap two. For products of the two
smaller factors just above the square root, this proportion tends to
one on dyadic intervals. Pairing the two orientations reduces the
upper constant for the entire long term from 3.504 to 2.934, with
2.887 sufficient in the signed test. These are analytic arguments
on paper. Lean checks the finite interval and sieve inequalities.

The [wider divisor estimate](WIDE_DIVISORS.md) treats
$X^{2/5}<e\le X^{7/15}$. A missing split can still be needed to
pay for two hits in the opposite direction. These exceptions account
for less than one eighth of all eligible splits in the band for
large $X$. For almost every largest part, more than 14% of the splits
in a specified size range are removable. The combined lower bound
has scale $X^{0.9781}/\log^2 X$, below the scale needed to improve
the signed constant. The analytic estimates are on paper.

The [bound for splits with at least one hit](HIT_SPLITS.md)
uses the smallest prime of a balanced split and Pascadi's distribution
estimate. On the full range of member sizes the upper constant for
the wider band is below 0.627 per sign, even counting every eligible
split. Applying this sieve across all balanced splits and keeping
the sharper divisor test near the square root reduces the signed
constant from 2.887 to 2.409 and the raw constant from 2.934 to
2.453. Lean checks the finite sieve and counting arguments. The
distribution and asymptotic estimates are on paper.

The [ordered comparison of trial primes](ORDERED_TRIALS.md)
combines the trial counts with unordered binary factorizations on the
same fifth-root sample. Each member uses its own square root. Lean
proves a lower bound for prime pairs in which all additional divisor
products are at most the endpoint. At $10^9$ the full sum is negative,
but its restriction to the lower half certifies 755,267 eligible pairs.
The estimates for the long part of this mixed third moment are on
paper. Positivity at unbounded cutoffs remains open.

The [companion counts](COMPANION_COUNTS.md) reduce the false cost
of marks on semiprimes. They combine separate short divisor sums on
cofactor intervals. At $10^9$ and width 21 the full-window bound
gives 1,856,820 eligible pairs. Lean proves the finite lower bound
and the error estimate in terms of collisions. For logarithmic width
the paper argument bounds this error by $O(X/\log^3 X)$ at gap two.
The sign at unbounded cutoffs remains open.

The [empty-group estimate](EMPTY_GROUPS.md) couples the gain to the old
score and isolates two residual costs. At $10^9$ the empty groups
alone add 5,770,578 units. With further corrections from separate
counts, the new bound gives **3,002,194 eligible pairs**. For gap two
and logarithmic width the corrected score differs from three times the
eligible pair count by $O(X/\log^3 X)$ on paper. This leaves the
main lower estimate open. Lean proves the finite cost identity, group
bounds and the decomposition of the negative cells.

The [adjacent-member estimates](ADJACENT_RECOVERY.md) give an
unconditional positive lower bound for the grouped four-factor
recovery term at gap two. For logarithmic group width its liminf
divided by the twin-prime scale is at least $320/3011499$. This
sieve estimate is on paper. Shared trial primes also recover the
three five-type credits from short counts, raising the full-window
bound at $10^9$ to **3,246,338 eligible pairs**. The combined score
still needs a lower estimate at unbounded cutoffs.

The [two-prescribed-prime estimate](COFACTOR_SIEVE.md) extends the
binary weight to six factors. At gap two and cutoff $X^{3/20}$ a
short count of two trials on each member gives a correction whose
liminf exceeds $1/30000$ of the twin-prime scale. The analytic
estimate is on paper. At the original fifth root the transfer still
has an error from extra prime divisors in $(X^{1/10},X^{1/5}]$.
The combined score at the lower cutoff can be negative.

The [signed correlation estimate](PARITY_SIEVE.md) treats the
lower-sieve error on $X^{0.19}<r\le X^{0.42}$ in a prescribed
four-prime family. A complementary upper bound gives the right
order of magnitude, with a constant far above the required $0.40$.
For the split $r=uv$, $u\le X^{0.048}$, the remaining correlations
have indices $d\mid u$, $e\mid v$ with $de^2>X^{0.3858}$. The
distribution and sieve estimates are on paper.

The [large-prime correlation bound](BAND_CORRELATION.md) uses
the separation in equation (12) of the signed sieve calculation.
The normalized contributions from individual primes in
$(X^{.1929},X^{.2}]$ have sum of absolute values with limsup
below $91$. A majorant retaining two prescribed primes improves
the full normalized upper bound from $2{,}410{,}000$ to $660$.
The sufficient estimate $0.40$ remains open. The asymptotic
arguments are on paper.

The [signed comparison with the exact quotient](FACTOR_CONTRAST.md)
retains $p,q$ and subtracts a short sieve test whose normalized
mean is unchanged when the prescribed $jf$ factorization is imposed.
It lowers the bound for the sum of absolute contributions from $91$
to $27$ and the full upper bound from $660$ to $570$. The analytic
estimates are on paper. Lean verifies the finite comparisons.

The [no-hit estimates](NO_BAND_HIT.md) retain the exact $pqjf$
factorization. Among cofactors rough through $X^{.22/3}$ there
is a positive lower bound for absence of primes in
$(X^{.1929},X^{.194}]$. On the full interval through $X^{.2}$
the normalized count with at most one hit has liminf above $4.79$.
The [single-hit analysis](SINGLE_HIT.md) improves this lower bound
to $5.297$. The upper bound for exactly one hit is below $4.442$
after removing the case where the quotient by that hit is prime
or a semiprime with its smaller factor below the band. Including
semiprimes with a sufficiently small factor still gives an upper
bound below $4.752$. Bounding the entire excluded prime and
semiprime case by $.318$ would suffice for the $4.76$ target. The full single-hit target and a positive no-hit lower
bound on the original band remain open.

The [forced prime estimate](FORCED_PRIME.md) centers the exact
$jf$ test and gives a signed upper bound below $.09398$ when the
smaller residual prime has exponent at most $.074$. For the full
test at shift two, the rational arcs through denominator
$X^{1/3-\eta}$ give the comparison mean. The bound $.094$ on
the complementary integral at shift two is open.

The [shifted Gauss sum calculation](GAUSS_PAIR.md) extends
the rational arcs to $X^{.445}$ for the whole sample and up to
$X^{.455}$ in boxes with a larger final prime. The fixed-shift
estimate on the remaining frequencies is open.

The [common-denominator calculation](JOINT_SPECTRUM.md)
extends the cutoff to $X^{39/80}$ for every box. At
$d\asymp\sqrt X$ it saves a power on complete sets of reduced
numerators if the right primitive conductor lies between
$X^\epsilon$ and $X^{.48}$ or the left one lies between
$X^\epsilon$ and $X^{.443}$. The case of two full conductors
and the $.094$ bound remain open. Lean checks the finite
inequalities. The analytic estimates are proved in the note.

The [relative phase calculation](RELATIVE_PHASE.md) uses
a smooth divisor identity to keep complete sums over reduced
numerators for the entire shifted count. Averaging over units
saves a power for families with a small relative conductor,
including some with both characters and their quotient primitive.
Equation (15) leaves a single restricted sum. The $.094$ bound
on it is open.

The [sum over denominators](CROSS_MODULI.md) removes the
small-left region of that formula and the small-right region
for $X^{.075}\le s\le X^{.119}$. The rest of the small-right
region reduces to a principal character sum near $\sqrt X$.

The [calculation of the principal character on multiples](PRINCIPAL_MULTIPLES.md)
removes that term too. The Möbius signs square on coprime
multiples. Maynard's triple-convolution estimate applied to
$sr,\ell,ab$ bounds the absolute progression discrepancies
through $X^{.585}$, including $s=1$. The result is
$\Delta(G_H)=\mathcal B+o(1)$ with only the pairs of large
conductors in equation (15) of the relative phase calculation.
In particular both $pq\mid n+2$ and $jf\mid n+2$ can be
controlled separately on average. Their simultaneous
occurrence in equation (12) of the new note still needs
the upper bound $.094$ after centering and normalization.

The [three pairings at shift two](THREE_PAIRINGS.md) give
upper bounds for arbitrary selections on any three prime
positions in each mesh cell. The contribution with a prime
at least $79$ dividing all of $pq-jf,pj-qf,pf-qj$ has absolute
limsup below $.090$. A failure of the full $.094$ estimate
would force a positive mass of hits with many completions
in all four directions. Two comparison weights agree on
all six pair divisibility estimates on the interval but
differ on the exact sample.
They lack the prescribed factorization of $t-2$.

The [nearby completions argument](ANCHORED_COMPLETIONS.md)
keeps one of $a,b,\ell$ fixed and uses both exact factorizations
at two different hits. A failure of the $.094$ bound would
force a positive mass of hits with at least twelve distinct
nearby companions each. With $b$ fixed and $p$ varying, the
two residual products $U,V$ satisfy $pV-p'U=4h$ with
$p'=p+2bh$. The normalized short pair count in (10) is bounded.
An upper limit of $.098$ at the shorter window in any one
direction would suffice and remains open.

The [short determinant argument](SHORT_DETERMINANTS.md)
evaluates the mixed correlations after subtracting a comparison
on each side. It keeps $qjf$ and the prescribed prime $a$.
The fourth moment controls exceptional windows even under the
weight of both exact factorizations. Equation (18) permits
comparison tests chosen using both endpoint primes and selected
residual factors. For $p$ varying, equation (14)
defines the remaining signed pair sum $Q$. An upper limit
of $.00829$ for $Q$ would give $J_p<.098$ in the limit.
The upper bound for $Q$ remains open.

The [congruence error estimate](CONGRUENCE_ERRORS.md)
uses the determinant to sum the rounding errors over the step
and the two prime endpoints. For separate coefficients it extends
the label range to $d,e\le X^{.3255}$, so $de$ can reach
$X^{.651}$. The comparison applies on the original $qjf$ rows.
For the full labels $a\ell,a'\ell'$ the estimate covers low
Fourier frequencies through $X^{.063}$ for the crossed weights.

The [three-prime calculation](THREE_PRIME_INDICES.md)
keeps $p'$ separate in $p'a\ell$. For these weights it reaches
$X^{.1999}$ in frequency at the full labels and $X^{.7908}$
in label product for the complete frequency sum. The latter
covers all allowed $(as,a's')$. At the largest $(a\ell,a'\ell')$
a repeated prime and frequency in the Cauchy–Schwarz bound
still cost too much. The $.098$ bound remains open.

The [joint factor estimate](JOINT_FACTORS.md) takes factors
from both indices before Cauchy–Schwarz. If their product has
exponent between $x+.01325$ and $x+.0341$, it saves a power
at the full $X^{.804}$ label product for all frequencies.
After expanding the six prime indicators, the remaining
blocks have combined small product $\ll X^{.01996}$ and
one to five ordinary integer variables in each slot.
The estimate on these blocks is still open.

The [two-variable completion](DUAL_WINDOWS.md) obtains the
additional $X^{.0066}$ saving on thin regions of the dual sum
and in mean square over two varying Mellin twists. In the
integrated problem the product of the six remaining interval
frequency scales is $\ll X^{.01996}$. The uniform bound for
the broad dual range at small fixed twists remains open.

The [sum across frequency bands](CONDUCTOR_BANDS.md) gives
the saving at fixed twists for conductors $d\le qX^{-.0133}$
and for sparse sets of product residues at larger conductors.
At the upper corner it allows $X^{.3887}$ selected residues
per modulus. The dense weighted correlation remains open.

The [paired Gauss phases](PHASE_PAIRING.md) reduce the weighted
correlation to a positive mean square. At the largest labels
and natural frequency length the remaining exponent in the
square is $.0062$ for the additive frequency weights.
The note gives a sufficient short-interval estimate for the
remaining product coefficients.

The [RH and Dirichlet GRH applications](DIRICHLET_BOUNDS.md)
give an exceptional-set bound for singleton windows under RH.
Under Dirichlet GRH, the shifted tuple average needs only
$(\log X)^{2+\epsilon}$ choices per moving offset, with one
offset fixed. At the largest scales the weighted estimate
holds for any $X^{.4984}$ primitive characters per index for
the original separated prime weights. The full fixed-shift
estimate remains open. These applications are paper deductions.
They do not import the external Lean proofs of RH and Dirichlet GRH.
Only the separate [power-range package](power/README.md) imports
the Dirichlet statement.

The [centered neighboring correlations](NEIGHBOR_CORRELATIONS.md)
give a mean-square Hardy–Littlewood estimate under Dirichlet GRH
with $(\log X)^\beta$ choices per moving offset, $\beta>2k+2$.
For pairs with $\beta=8$ at most $O_\delta((\log X)^7)$ shifts
have error above a fixed $\delta>0$. The analysis bounds sparse
frequency selections at the original gap. A comparison set
shows how every neighboring count and every proper subpattern
can agree with the prediction while the fixed pattern is absent.

The [factorization tests on simultaneous changes](ROUGH_CHANGES.md)
distinguish that comparison set from genuine primes. If the
normalized twin count tends to zero and the marked changes match
the model, the [weighted mean at neighboring gaps](ROUGH_CHANGES.md#a-fixed-positive-excess-by-averaging-the-marked-starts)
must exceed its prediction by a fixed positive amount. This
alternative is unconditional and extends to each fixed even gap.
Under Dirichlet GRH the variance is small, so a shortage of twins
forces at least 2.8029 marked changes on the scale of the
sixth-root test for almost every shift, against a model value
below 2.2932. An upper bound excluding this excess remains open.

The [joint bounds for two and three factors](JOINT_COUNTS.md)
lower the unconditional upper constant for $B_6$ to 3.5412
and raise the sufficient threshold for twins to 2.8637.
A parity construction tests the limits of divisor data.
A remaining signed sum uses only starts with both members
composite. The estimates needed to close the gap remain open.

The [signed Möbius tail](MOBIUS_TAIL.md) cancels after imposing
an extra divisor of the composite neighbor, in a specified
range. Comparing two nearby cutoffs restricts the positive
contribution to integers with many prime factors and a divisor
in a narrow band. An alternative smoothed sum excludes prime
factors through $X^{1/221}$ with limiting error below $10^{-6}$.
The target $0.5705$ remains open.

The [active prime calculation](ACTIVE_PAIRS.md) uses factors of
both composites to remove positive terms with at most three active
primes from an upper bound. Repeating the correction imposes a
product threshold and exclusions depending on the neighbor.
Separately, a second Buchstab subtraction improves the upper
bounds on $B_6$ and the signed tail to 3.53933 and 1.24622.

The [adaptive divisor budget](ADAPTIVE_BUDGET.md) uses the
neighboring prime factors to prevent repeated charges. Positive
terms require at least five active primes. The absolute tail
from 49 factors on is below $10^{-6}$ in the limit.
A wider sieve integral improves the unconditional upper
bounds on $B_6$ and the signed sum to 3.52686 and 1.23375.
The target $0.5705$ remains open.

The [overlapping product estimates](OVERLAPPING_PRODUCTS.md)
use the neighboring primes to count up to five replacements on
one integer. A new charge covers every active set, and the
absolute contribution from multiple repayments can be made
arbitrarily small. A parity example shows why the marked sieve
bounds alone still leave a gap. A third Buchstab subtraction
gives $B_6<3.51162+o(1)$ and lowers the upper bound on the
signed sum to 1.21851. The target 0.5705 remains open. A
[criterion for that bound](OVERLAPPING_PRODUCTS.md#7-a-test-on-two-short-factorizations-with-unit-weights)
uses counts with exactly two or three prime factors on each side.

The [same-parity estimates](SAME_PARITY.md) raise the lower bound
for the four product counts combined to 4.1375 and reduce the upper
bound for different lengths to 5.6512. An unconditional character
estimate at shift two gives separate tests for pairs of semiprimes
and pairs of three-prime products. On scales associated with real
zeros of unbounded quality, both counts have positive lower bounds.
The unconditional same-parity lower bound remains open.

The [odd-neighbor estimates](ODD_NEIGHBORS.md) give the main term
on rational arcs for the exact three-prime pairs in the restricted
family at gap two. For every integer cutoff from 10,000 through one billion,
an exhaustive check gives an odd proportion of at least 39/109.
For any fixed positive multiple of log X, a positive fraction of
the even gaps up to that size have a positive odd proportion.
The asymptotic lower bound at gap two remains open.

The [gap-two phase estimates](ODD_PHASES.md) reduce the signed
target to a sum over denominators above `X^0.465` for a selected
region of the six prime factors. They remove both principal
projections and give cancellation for characters of small relative
order even at full conductor. The remaining signed estimate on
that region is open.

The [evolution of a pattern correlation](CORRELATION_FLOW.md) follows
the tuple bias divided by the singleton bias raised to the pattern size.
At each prime the lost starts correspond exactly to shorter intervals
in the old bitstring with the offsets translated and multiplied by the
inverse of that prime. Lean checks the finite recurrence, the change
of variables and the calculus step. The notes derive an equation for
every subsequential limiting profile and prove absolute convergence
of the signed integral at the square. Averaging over all invertible
multipliers gives a reference term of about 0.965301 on the
Hardy–Littlewood scale for twins. The signed difference for the
actual inverse multipliers remains open.

The [partial inverse calculation](INVERSE_PROJECTION.md) keeps the
actual residue at each earlier prime through the sixth root. The
projected signed excess for twins has limsup at most 0.7068. In the
remaining sum, all single-prime terms cancel asymptotically, as do
some families of products beyond the square root. Lean verifies the
finite expansion and the local character identity. The sieve estimates
are in the notes. The upper bound on the full excess remains open.

[Summing at the largest preceding prime](LARGEST_PRIME.md) gives
additional cancellation for products with arbitrarily many prime
factors. A signed count on pairs surviving through the sixth root
lowers the projected limsup bound to 0.355101. It also bounds the
remainder plus the normalized twin count between 0.6102 and 1.3119
up to vanishing errors. This leaves an open estimate on the
remainder alone.

The [simultaneous least-factor estimates](SIMULTANEOUS_FACTORS.md)
retain both cofactor restrictions at gap two. The signed contribution
from two active members is at least 35% of the single-active weight,
up to vanishing errors. The comparison also narrows the interval
for the remainder plus the normalized twin count to [0.6664, 1.25935].
The active primes through the fifth root give a positive net credit.
The notes isolate a sufficient condition on the larger least factors.

[Beyond the fifth root](FIFTH_ROOT.md), each composite has at most
four prime factors. The normalized count of pairs with two or three
factors on each side is at least 0.8914 plus the normalized twin count,
up to vanishing errors. The signed difference in this range plus the
twin count lies between 1.4266 and 2.8093 in the same sense. A new
sufficient test needs double-composite terms only for a semiprime
beside another semiprime or a product of three primes. This test and
the earlier 1.0535 bound remain open. The note explains why the
earlier bound conflicts with two standard predictions taken together.

[Neighboring semiprimes](SEMIPRIME_PAIRING.md) shows that the
proposed change of pairing would require a normalized excess of
at least 1.1172 in a count outside the fifth-root sample. A signed
correlation on two- and three-factor anchors measures the change
exactly. A stronger, unproved progression estimate separating
even and odd factor counts would give 1.3924 for the 1.405 test.
The unconditional bound on that test remains open.

[Cofactor overlap](COFACTOR_OVERLAP.md) accounts for neighbors
that carry several marked primes but only one loss. At least
0.7818 units of weight cancel in the limit. The resulting analysis
gives an unconditional upper bound of 78.3127 on the limiting
signed difference. The 75.591 target remains open. A smaller
comparison uses prime and three-prime neighbors of the same
semiprime population.

The [prime and three-prime comparison](PRIME_TRIPLE.md) counts
all prime factors of a neighbor between the fifth root and
$X^{1/3.501}$. Reversing pairs gives a lower bound of 0.14833
for triples paired with primes or marked semiprimes. It lowers
the upper bound on $V$ from 4.00789 to 3.68398 and the one on
$E-L_0$ to 77.98872. The $1.2862$ target remains open.
An exact divisor identity isolates a count above the band that
detects a change invisible to the smaller divisors.

The [larger-divisor estimate](LARGE_DIVISOR.md) uses the weight
$\log p\log q/\log^2 X$ on a semiprime $pq$. The two semiprime
ranges have a positive difference in weighted mass. The calculation
evaluates the contribution through the square root and cancels
some larger moduli. A signed sum remains, so the positive main
term alone does not give a positive lower bound for $D_0$.

The [signed cofactor calculation](BALANCED_TRANSFER.md) uses Möbius
inversion to combine neighbors with and without a prime above their
square root. The short divisor sum cancels the previous main term.
Equation (6) isolates two remaining sums. Removing one of them uses
an **unproved** extension of Hughes, [arXiv:2612.15815v1,
Theorem 28](https://arxiv.org/html/2612.15815v1#S8). The reduction to
(9) is argued on paper. Retain the many-interval term unless the
extension in (8) is proved. The bound needed for $V$ remains open.

The [three- and four-factor comparison](SHORT_PAIRS.md) keeps
both signs of the semiprime weight. It proves sharp slopes
$2/3$ and $3/4$ for the two local contributions and bounds the
upper error from grouping the closest pair of the three smaller
factors by $0.003491+o(1)$. The grouped sum and the contribution
from five or more factors still need a joint estimate.

The [common-divisor comparison](LONG_COFACTOR.md) retains
$pq=hr\pm2$ on the prime and semiprime cofactor columns. It
bounds their combined error after admitting specified composite
$q$ and proves a lower bound for the overlap at the same $h$.
The analytic estimates are argued on paper. At $X=10^8$ the
[direct check of (1)](LONG_COFACTOR.md#direct-check-of-1) gives
an absolute error of $0.22944670$. The asymptotic remainder has
no explicit bound at this scale.

The [least-factor calculation](LEAST_QUOTIENT.md) writes each
composite quotient as $q=k\ell$ with $k$ its least prime factor.
It proves $C\ge P_{3,-}+P_{4,+}-0.63614-o(1)$ and separates two
contributions of opposite sign at $pk^5=\sqrt X$. The stronger
signed estimate needed for the twin-prime argument remains open.

The [study of survival through intermediate sieve depths](SURVIVAL.md) extends the
formalization beyond the paper. For any fixed integer `d ≥ 2`, the total number of tuples
lost between the cutoffs `p_n/d` and `p_n`, divided by the cumulative full-depth
expectation, tends to zero. This holds for every admissible pattern. The study also
compares varying cutoffs and gives a constant upper bound on the actual-to-expected
ratio in each prime-square window.

The [quadratic bound for double composites](QUADRATIC.md) treats the two members
of a twin candidate separately. If each is sieved through `p_n^α`, their joint
composite count divided by the full expectation is `O((1−α+1/log p_N)²)` for
`15/16 ≤ α ≤ 1`. Lean checks the reduction to an explicit estimate for
integer points in residue classes (`Quad.Distribution`). Sections 3–4 of the
note give a mathematical proof of that input outside Lean.

The [linear term for mixed pairs](MIXED.md) separates composite–prime
from prime–composite starts. Lean proves an unconditional upper bound
`O(β−α+1/log p_N)` for the normalized loss in either orientation between
exponents `1/2 ≤ α ≤ β ≤ 1`. It also isolates the signed divisor sum
that controls the slope and bounds the remaining double composites using
the quadratic input above. The note derives the predicted slope
`e^(2γ)/2` per orientation for an average over gaps. The coefficient at
the single gap two remains open.

The [cancellation study](CANCELLATION.md) replaces the mixed-pair tail
by a signed sum over squarefree composite partners with only large prime
factors. Lean checks the finite identities for the sieve weights, the
pairing on a prime divisor and the comparison with the original tail.
The note gives the analytic estimate for the discarded small factors
and identifies the remaining cancellation at gap two.

The [complementary divisor study](COMPLEMENT.md) pairs each unitary divisor
with its complement. Its weight vanishes identically on partners with
3, 5, 7, ... distinct prime factors. Lean checks the finite identities
and the reduction to an even-factor sum given the first moment.
The note derives that moment at gap two and computes the even-factor
coefficients for ordinary integers as a comparison.

The [two-block study](TWO_BLOCK.md) separates products of distinct
primes from partners with repeated prime factors. At gap two it
reduces the proposed coefficient $2\log 2$ to a weighted cofactor
error. The coefficient and its first correction are derived on paper
for an average over shifts. The fixed-gap cancellation remains open.

The [four-prime determinant study](DETERMINANT.md) writes the two
factorizations as $rs-pq=\pm h$. At gap two it isolates the correlation
of two centered cofactor tests in specified ranges. For almost all
even gaps it derives a mean-square estimate and a correction depending
on the prime divisors of $h$. Lean verifies the finite local counts,
the progression and the conditional centering argument.

The [short prime shifts study](SHORT_SHIFTS.md) estimates how many
shifts reach each partner, in mean square over partners. This gives
a signed mean over shifts of size $X^{2/15+\varepsilon}$. At gap two
it evaluates the baseline obtained by averaging trials in short
intervals and residue classes. This predicts the change in covariance
when one prime is added to the modulus, independently of the unknown
gap-two count. Lean checks the finite identities and the reduction
to cancellation within these cells given the baseline limit. The
analytic estimates are outside Lean.

The [accumulation study](ACCUMULATION.md) follows the residue classes
over the whole sample until they become singletons. It derives a sum
of the covariance increments up to primorials $W\le X^{13/15-\varepsilon}$
and evaluates a comparison based on common prime divisors through
the final step. The remaining endpoint discrepancy is reduced on
paper to pairs of characters with large conductors. Lean checks
telescoping, endpoint identities and the conditional limit argument.

The [equal-conductor study](EQUAL_CONDUCTOR.md) inverts the local
character sums. One prime beyond the singleton endpoint, equal
conductors carry a limiting weight of about $0.385282$ on the
signed gap discrepancy. With a larger modulus or shorter intervals
the problem reduces to one triple of conductors. Lean checks the
local real matrix identities, matched weights and a conditional
limit equivalence. The analytic estimates are outside Lean.

The [Jacobi phase study](JACOBI_PHASES.md) fixes the character
coefficients of the maximal triple and varies the power of its
normalized phase. At the earlier resolutions the cosine and
$i$ times the sine each carry half the discrepancy up to an error
smaller than $X$ times any fixed inverse log power. With shorter
intervals or a larger primorial, only the first power can contribute
at the target scale in any fixed Laurent polynomial. Its cancellation
remains open. Lean checks the local identities, the finite splitting
formulas and a conditional limit argument. The analytic bounds are
proved in the note.

The [arithmetic alignment study](ALIGNMENT.md) conditions the first
harmonic on the smaller prime $p$ of a trial $pq$. For the prime
partner test it transfers the signed discrepancy to a count where
both the free cofactor and the shifted partner are rough composites.
The comparison errors are summable in absolute value over $p$.
When $(1-\alpha)\log X/\log\log X$ tends to infinity, rows near
$\sqrt X$ can be discarded. For thinner strips a prime progression
term remains. A stronger sufficient criterion involves pairs of
distinct trials sharing $p$. Lean checks the finite identities,
inequalities and conditional reduction. The analytic estimates
and the open correlation are described in the note.

The [study of distinct trials sharing a prime](SHARED_PRIME.md)
evaluates the contribution of the local singular series to the
centered distinct-pair count. Its signed average tends to $-1/4$
per row. For the actual primes a four-form sieve shows that an
arbitrary sparse set of separations cannot carry a leading error.
The remaining one-sided correlation bound on ordinary separations
is open. Lean checks the finite local counts, arithmetic identities
and variance reduction. The analytic estimates are outside Lean.

The [prime separation study](PRIME_STEPS.md) recovers the variance
of each long cofactor row using only separations $6kr$ with $r$
prime, weighted by $k\log r$ and averaged over $k$. Restricting $k$
to multiples of five reveals the extra variance among three allowed
classes. A one-sided bound on powers of a primorial would suffice
for cancellation and remains open. Lean checks the finite identities
and inequalities. The analytic transfer is proved in the note.

The [fixed primorial power study](FIXED_POWER.md) isolates the
binary split that can cancel the full parent variance at one
multiplier. As both the primorial and its exponent grow after
the sample limit, the signed upper limits converge to the
supremum of the variances over all fixed residue moduli. Whether
that supremum vanishes is open. A correction using successive
residue counts gives a separate sufficient test at one fixed power.
Lean checks the finite identities and inequalities. The analytic
and limiting arguments are in the note.

The [binary and ternary interaction study](BINARY_TERNARY.md)
reduces the joint term at $k=30$ to 18 primitive character sums
modulo 1080. Its average over a grid of digit depths is small for the
actual primes. The estimate at a prescribed depth remains open.
A separate local-model calculation gives a secondary term with
coefficient $\log(9/8)$ after removing the shared diagonal and
leading terms. Lean checks the six-cell identities, depth summation
and quadratic calculation. The analytic arguments are in the note.

The [single-character study](SINGLE_TWIST.md) takes one of the
18 twists and writes it as a sum of six primitive partner twists.
For each row, removing the small divisors leaves a signed sum on
composite partners with two large factors. Away from the upper
edge both forms can be split this way. Cancellation on the
remaining equation is open. Lean checks the local phase identities,
factor split and convolution algebra. The analytic estimates
are in the note.

The [short determinant lines study](SHORT_LINES.md) gives a power
saving for the signed divisor sums through step `X^(1+θ)` for
each fixed `0 < θ < 1/38`, including lines with at most one
solution. It applies to every centered test of the allowed
classes modulo 1080 and retains the absolute value in each row.
The longer steps still require cancellation. Lean verifies the
divisor weights and finite parts of the argument. The analytic
estimates and a further range using a preprint are in the note.

The [two distinguished primes study](DISTINGUISHED_PRIMES.md)
counts representations at the fixed gap with prescribed prime
residues. Averaging modular collisions of rational fractions
extends the comparable range to exponents below `8/15` and
the uniform step range to `X^(1+δ)` for `0 < δ < 1/18`.
The first estimate takes absolute values for each choice of
the row, first divisor and small partner factor. The remaining
tail is open. Lean checks the finite collision bound, moment
inequality and exponent calculations. The analysis is in the note.

The [lift variance study](LIFT_VARIANCE.md) subtracts the zero
frequency and switches to complementary divisors in the fourth
and sixth moments. For the required separated coefficients this
gives a power saving at the balanced endpoint. The comparable
exponent now reaches `8/15 + 10⁻⁷`, and the uniform step exponent
reaches `1 + 1/18 + 10⁻⁷`. The latter retains absolute values in
the original rows. Lean checks the finite identities and exponent
bounds. The analytic proof is in the note.

The [local density study](LOCAL_DENSITIES.md) retains all the
prime powers shared with denominators in the divisor switch.
For comparable sizes it reaches every fixed exponent below
`7/13` with separate errors for each small partner factor, and
below `6/11` with one fixed factor or the original Möbius sum.
A fourth moment inside the switched sixth moment extends the
uniform step range to `X^(1+δ)` for every fixed `0 < δ < 1/14`.
The signed tail remains open. Lean checks finite identities
and exponent bounds. The analysis is in the note.

The [selected inverse frequencies study](SELECTED_FREQUENCIES.md)
fixes one inverse and completes the second moment in the row
modulus. Combined with the centered fourth moment it reaches
every fixed `δ < 1/11` in the original step bound `D ≤ X^(1+δ)`.
Two additional regions extend to fixed `δ < 1/10`. With separate
errors for each small partner factor the uniform prime count
reaches fixed `δ < 3/47` on boxes near or above the square root.
Lean checks the finite identities and exponent comparisons.
The analytic estimates are in the note. The longer steps remain open.

The [Kloosterman rectangle study](KLOOSTERMAN_BOXES.md) uses
a fourth moment over pairs of unit coefficients and a stratification
theorem from a preprint of Fouvry, Kowalski, Michel and Sawin.
It gives cancellation at the previous transition after averaging
over the selected inverses. The original step estimate reaches
`δ = 1/11 + 1/2000` and the separate-error uniform count reaches
`δ = 3/47 + 1/2000`. The prescribed three-prime asymptotic now
includes `β = 6/11 + 1/4000`. Lean checks finite identities and
exponent bounds. The analytic proof is in the note.

The [prime-square calculation](PRIME_SQUARES.md) gives an exact
signed lift formula and a saving even for one fixed `y = p²` at the
previous transition. Grouping the other factors by residue class
improves the joint second moment. With the same preprint input the
original step estimate reaches `δ < 16/169`, the uniform count with
separate errors reaches `δ < 25/373` and the prescribed three-prime
asymptotic reaches `1/2 < β < 23/42`. Lean checks lift identities,
local costs and exponent comparisons. The analytic estimates are
in the note. The full signed tail remains open.

The [column-ratio study](COLUMN_RATIOS.md) proves the sharp order
`M₄ ≍ p²` for prime squares at interval length `P ≍ √p` by counting
critical choices with two common columns. The prime-square argument
is elementary. With the preprint input for primes of exponent one,
the rectangle estimate extends to cubefree moduli without a loss
for square factors. At the previous transition the normalized second
moment is now `O(K^(-1/8+ε))` for each cubefree partner. The note
also separates the repeated rows and columns in the prime-modulus
sample. Lean checks finite inequalities and algebra. The analytic
proofs and the remaining signed average are discussed in the note.

The [distinct-rectangle estimate](DISTINCT_RECTANGLES.md) bounds the
mean absolute remainder in that sample by `O(K^(-5/8+ε))`.
It uses a second moment after removing repeated coordinates and
counts exceptional rectangles with short integer relations.
The squarefree bound and the weighted average improve the original
step range to `δ < 373/3921`, the separate-error uniform range to
`δ < 613/8913` and the prescribed three-prime asymptotic to
`1/2 < β < 1034/1887`. These analytic arguments use the same
trace-function preprint. Lean checks the finite algebra, the
pigeonhole relation and the exponent comparisons.

The [reciprocal-section argument](RECIPROCAL_SECTIONS.md) gives
`V(q,K) ≪ q^ε (1/q + 1/K^4)` for the distinct second moment at
squarefree moduli. At a prime of size `K^4` the selected mean
absolute remainder is `O(1/K)`, and the mean of the fourth root
of the full rectangle average has order `K^(-1/4)`. Applying the
earlier analytic reductions gives `δ < 8/81` for the original
rows and fixed partners, `δ < 2/29` for separate errors and
`1/2 < β < 11/20` for the prescribed representation. Lean checks
finite algebra and exponent inequalities. The geometric proof
and its analytic applications are outside Lean.
The signed tail on longer steps remains open.

The [gap-average study](GAP_AVERAGES.md) varies the scalar `h`
in the selected finite-field sample. Over any growing set of
distinct nonzero gap residues, the full rectangle average has
mean absolute error `o(1/K)` about `2/K`. At each fixed gap the
repeated coordinates alone have mean absolute error
`O(K^(-11/8))` using the earlier eighth moment. Lean proves the
finite fourth-moment inequality from two bounds on overlaps.
The point counts and trace estimates remain outside Lean.
The signed distinct mean at gap two is still open.

The [quartic-fibre study](QUARTIC_FIBRES.md) expresses the fixed-gap
signed mean through the remaining six cohomology dimensions of a
resolved quartic K3 surface at each regular level. Removing the
zero level and all extra singularities costs `O(K^(-2))`. The
remaining correlation cannot be concentrated on sets of average
size `p^(3/4-δ)` for fixed `δ > 0`, or on a progression of length
`o(p)` per denominator pair. Cancellation over all regular levels
remains open. Lean checks finite identities and inequalities.
The geometric and analytic arguments are outside Lean.

The [level-translation argument](LEVEL_TRANSLATES.md) shows that
at a fixed gap the block averages of the regular traces contribute
`o(1/K)` for every growing minimum block length. It allows a
quadratic phase and a different arithmetic ordering for each
denominator pair. This uses a short reciprocal-sum estimate of
Bourgain and Garaev. A separate power saving applies to averages
of bounded products at three further terms of a progression.
The covariance within blocks at gap two is still open. Lean
checks finite algebra and inequalities.

The [quartic monodromy argument](QUARTIC_MONODROMY.md) gives
the full orthogonal group in dimension six for each rectangle
and separates its translates from each other and from the
Kloosterman factors. This yields square-root cancellation for
individual mixed differences and a Gaussian limit for the
scaled covariance on short disjoint blocks for small families.
One rectangle cancels against the entire gap-two weight.
Summing the bounds over the full set of rectangles is too costly.
Lean checks finite steps including the block covariance estimates
given the moment bounds. The geometry and limit law are outside Lean.

The [rectangle overlap study](RECTANGLE_OVERLAPS.md) bounds
the complete second moment with arbitrary rectangle weights.
At a fixed gap the pairs sharing a row or column contribute
`O(K^(-3))` in the square of the signed mean and `O(K^(-5/2))`
in the mean of the square. Independent random row and column
restrictions preserve the signed mean to within `o(1/K)` in
root mean square for any growing expected side length.
The disjoint contribution remains open. Lean checks the finite
Gram, incidence and root identities. The uniform geometric
count and asymptotic deductions are outside Lean.

The [two-sample calculation](PRODUCT_MATRICES.md) rewrites
the squared bias of individual rectangles using the entrywise
product of two Kloosterman matrices. Pairs with a matching
arithmetic coordinate cost `O(K^(-9/4))` in normalized energy.
A sixth moment gives cancellation on growing blocks when one
of `d,e,j` varies, averaged over the two fixed coordinates and
rectangles. The exact triple diagonal contributes asymptotically
`1/N`. The unrestricted signed estimate remains open. The
argument uses the stratification theorem of Fouvry, Kowalski,
Michel and Sawin. Lean checks finite identities and inequalities.

The [scalar ratio study](SCALAR_RATIOS.md) estimates the signed
off-diagonal on each denominator line. Averaging over gaps gives
a diagonal asymptotic even for gaps of the form `2a^m` when
`gcd(m,p-1) = o(K/sqrt(log K))`. The argument uses multiplicative
convolution and a comparison of the four corner sets. At gap two
the study bounds pairs of reduced height at most `L` by
`O(K^(-1/2) L^(5/4))` on the diagonal scale, averaged over
denominators and rectangles. The full fixed-gap sum remains open.
Lean checks finite parts of the argument.

The [second moment across gap characters](GAP_CHARACTER_MOMENT.md)
gives an argument for the scalar diagonal asymptotic for almost all
gap multipliers. It estimates the square of the signed off-diagonal
before averaging the denominator lines. The proof uses triangular
changes of variables, Fourier transformation of Kloosterman products
and the stratification theorem of Fouvry, Kowalski, Michel and Sawin.
The geometric and limiting arguments are outside Lean. The exceptional
set could still contain the prescribed gap two.

The [fixed-gap triangular correlation](FIXED_TRIANGLES.md)
separates equal Kloosterman inputs in the square at gap two.
A fourth moment improves the general upper bound from order
`K^4` to `K^3` for a fixed matrix list. The argument isolates
the exact diagonal among terms with at least four coordinate
constraints. Three signed sums remain, including pairs sharing
one scaled cell. The analytic estimates are outside Lean.

The [shared-cell estimate](SHARED_CELLS.md) keeps the gap at
two and fixes one triangular matrix and the first row of the
other. The signed sum for exactly one common cell tends to zero
in mean square over partner rows. For a prescribed partner,
the sum of squares over lines through its row is small, and
the cross terms with determinant close to zero modulo the
prime are controlled. The other cross terms remain open. On
the original prime lists the contribution from this overlap
among matrices with the same first row is `o(A^4)` for
`A ≥ K^(5/4)`. This leaves the fixed-`A` limit open. Lean
checks the finite identities and inequalities.

The [large determinant calculation](LARGE_DETERMINANTS.md)
keeps both matrices fixed at gap two. It bounds the contribution
from the tail of the arithmetic second-moment matrix uniformly
over determinant intervals. In a sharp large band the signed
sums in any two nonzero residue classes modulo a prime of size
`K^2` differ by `O(K^(-1/6))`. The leading eigenvectors can
still carry a common contribution. Lean verifies finite steps
of the argument. The asymptotic estimates are outside Lean.

The [constant direction study](CONSTANT_DIRECTION.md) uses
a complete second moment for pairs of rectangles sharing one
cell. With independent second rows it bounds the contribution
from sparse sets of multiplicative characters and eigenvalues
of low algebraic degree. Grid transposition eliminates odd
character ratios. The even ratios can still add coherently
at gap two. Lean checks finite steps. The analytic estimates
and the exact modular computations are outside Lean.

The [even ratio study](EVEN_RATIOS.md) sharpens the complete
second moment to $O(K^{-6/5})$ by counting rational lines
through the exceptional set. Equal-length blocks of even
ratios have a small signed difference in mean over generator
orderings at gap two. A triangular weight bounds the full
contribution using a single shorter block. Its common term
remains open. Lean checks the finite identities and
inequalities. The analytic estimates are outside Lean.

The [denominator twist study](DENOMINATOR_TWISTS.md) resolves
each gap ratio by a second character, using the change from
$(d,e)$ to $(ad,e/a)$ in the field. The product count gives
uniform cancellation estimates for whole intervals at each
second character. A fourth moment controls arbitrary sparse
selections. The triangular test reduces to a mixed sum with
both characters nontrivial. That sum remains open. Lean
checks finite steps. The asymptotic estimates are outside Lean.

The [two cubic lines](CUBIC_LINES.md) complete one denominator
in its square class. Quadratic trace cancellation and a divisor
count bound the signed contribution of additional input
collisions. With fixed rational matrices one may also exclude
up to $K^{4/5-\epsilon}$ prescribed ratios at each cross-copy
comparison. The remaining correlation at 30 distinct inputs
is open. Lean checks finite steps. The trace and asymptotic
estimates are outside Lean.

The [common-cell height estimate](COMMON_HEIGHTS.md) uses
the remaining short denominator and a sixth moment through
one cell. For fixed rational matrices it removes all ratios
of height up to $K^{19/18-\epsilon}$ at the nine comparisons
between common cells. One can at the same time exclude
ratios of height up to $K^{2/9-\epsilon}$ at the other
216 comparisons. The signed contribution at larger heights
remains open. Lean checks finite inequalities in this
analytic argument.

The [Möbius-weighted squares](MOBIUS_SQUARES.md) select
the height band from $K$ to $\lfloor\sqrt p/2\rfloor$.
The diagonal cancels exactly. A multiplicative energy
estimate removes thin strips around prescribed rational
slopes at the original phase. The whole band has a
decaying root mean square under quadratic modulation.
The original phase zero remains open outside the strips.
Lean checks finite steps. The analytic estimates are
outside Lean.

The [phase-zero alignment](PHASE_ZERO.md) separates
the forced nonprincipal mean from the covariance of
the two character lists. A Galois orbit argument bounds
the trace energy at sufficiently large character orders.
Any $K^{1/2-\epsilon}$ such characters together have
vanishing absolute contribution. The full covariance
and principal energy remain open. Lean proves the complex
power-sum limit and finite steps. The trace estimates
and asymptotic results are outside Lean.

The [prime-order coset covariance](PRIME_COSETS.md)
controls the absolute mass of selected cosets and lowers
the cutoff for discarding the order means to
$K^{17/9+\epsilon}$. For fixed coset size one may discard
any $K^{64/33-\epsilon}$ nonzero cosets. A short interval
example shows how a large covariance can survive centering.
For cosets of size three the difference from the identity
shift comes entirely from partially occupied triples.
Lean checks finite steps. The analytic estimates and
the full signed cancellation problem remain outside Lean.

The [signed sum over partial triples](PARTIAL_TRIPLES.md)
removes the pairs of parallel common cells using a sixth
moment restricted by the coordinate gcd. On the other
pairs, any $K^{1/9-\epsilon}$ direction frequencies have
negligible total cost. The remaining correlation is a
covariance on the original square class of grid directions.
Lean checks finite identities. The analytic argument
and the open covariance estimate are outside Lean.

The [three directions on the short band](DIRECTION_CYCLES.md)
give a $K^{-1/6+o(1)}$ signed average for one expanded
pair with nonparallel common cells, keeping both denominators
fixed. A separate count of polynomial matches gives negligible
total contribution from any $K^{17-\epsilon}$ such pairs.
The full family can have order $K^{20}$. Averaging the short
denominator before squaring gives a second moment whose exact
diagonal costs $O(K^{-7/6})$. Lean checks finite identities
including moment exchange. The analytic estimates and the
full covariance remain outside Lean.

The [two independent directions](DIRECTION_LAGS.md) admit
$K^{7/12-\epsilon}$ partner directions per direction in both
orders at negligible total cost, allowing every short scale.
This removes all returns to the same triple modulo sign.
The parallel-cell error improves to $O(K^{-19/36+o(1)})$.
Averaging over the relative direction characters controls
most twists. The principal twist remains open. Lean checks
finite moment inequalities and correlation identities.

For [large rational heights](LARGE_HEIGHT.md), group the
anchored sums by their first scalar and take the inner product
across the two samples. The contribution with both inner
products at most $K^{-2+1/36}$ in absolute value costs
$O(K^{-1/36+o(1)})$ even after summing absolute values over
lags. Before squaring, a separate estimate reduces the original
signed sum to terms with at least one anchored weight larger
than $K^{-2+1/18}$ in absolute value. The contribution from
these rare large values remains open. Lean checks finite steps.
The analytic estimates are outside Lean.

For [exceptional anchors](ANCHOR_TAILS.md), write $A=K^2 a_{bz}$.
The two averages of squared private weights have limiting
correlation $1/3$ from shared traces along the anchor's row
and column. In the signed sum one can discard products
$|A A'|\le K^{17/90}$ at cost $O(K^{-1/144+o(1)})$.
When only one anchor exceeds $K^{1/18}$ in magnitude, its
two private sums can both be required to reinforce across
rows and columns. Pairs of large anchors remain open.
Lean checks finite identities and inequalities.

For [two anchors on the same grid](CROSSING_CELLS.md), the
two crossings account for an explicit term in the product of
the side energies. After expanding the anchors into shapes,
all pairs sharing a physical cell cost $O(K^{-7/24})$ in the
nonparallel signed sum, even with the large-anchor restrictions.
The remaining shapes occupy 14 distinct cells and can still
share rows or columns. Lean checks the finite algebra and
matching exponents. The analytic estimates are outside Lean.

For [one common private row](PRIVATE_ROW.md) and disjoint
column triples, the row inner product has mean square
$O(K^{-3/5})$. The weighted sum costs $O(K^{-1/20})$ outside
a set of samples on which three matrix statistics are
simultaneously large. The later shifted moment below
also controls the contribution from that set.

The [row-energy tail estimate](ROW_ENERGY_TAIL.md) gives
a sampled fourth moment $O(K^{3/4})$ and a separate bound
for correlations concentrated on a few neighbors. In the
signed estimate the remaining rows have energy between
$K^{1/3-\epsilon}$ and $K^{11/20+\epsilon}$ and effective
support $\gg K^{7/10-\epsilon}$. The unrestricted exponent
improves from $1/10$ to $13/160$. The arithmetic estimates
are outside Lean.

For [two different roots in the same matrix](TWO_ROOT_TAIL.md),
the cube of the matrix mean has bounded arithmetic average.
Keeping their inner product through other rows and estimating
a tenth moment of their direct Gram entry improves the signed
bound to $O(K^{11/420})$.

The [shifted moment for aligned pairs](ALIGNED_EDGES.md)
gives a power saving for the full single-private-row
contribution with disjoint column triples. The signed bound
is $O(K^{-1/130}(\log(2K))^{1/26})$, also for the transposed
configuration. The key input is a sampled absolute thirteenth
moment of the off-diagonal Gram entries. Lean checks finite
algebra and exponents. The analytic estimates and the resulting
power saving are outside Lean.

For [an anchor row shared with a private row](ANCHOR_PIN.md)
with disjoint column triples, the signed sum reduces to the
first clean anchor times a prescribed strip and a free
rectangle up to $O(K^{-1/10})$. A second moment for two
six-cycles with a common root gives the unrestricted bound
$O(K^{1/30})$ before estimating the mixed moment.

The [square of slopes](SLOPE_SQUARES.md) bounds that mixed
four-cycle and six-cycle moment by $O(K^{3/20})$, giving
$O(K^{-1/40})$ for the anchor-to-private overlap. All shape
pairs sharing a row or column together contribute
$O(K^{-1/130}(\log(2K))^{1/26})$. The remaining signed term
can be restricted to six distinct rows, six distinct columns
and 30 distinct trace inputs. Cancellation there remains open.
Lean checks finite algebra. The analytic results are outside Lean.

For the [cubic rotations of the separated mass](CUBIC_ROTATIONS.md),
one can remove all triples meeting rational height at most
$K^{1.13}$ and the $K^{2.02}$ largest remaining scores while
preserving the earlier error. The proof bounds degrees and
numbers of vertices at the same direction. The collective
signed sum of the remaining scores is open.

For the [numerator sums at a fixed denominator](NUMERATOR_SUMS.md),
a short Fourier sum and divisor counting give an absolute
bound of $K^{-7/12+o(1)}$ per denominator. One may discard
any $K^{23/40}$ denominators within the previous error.
An identity eliminates the unknown shared-denominator pair
term. The resulting comparison between disjoint signed
pairs and quadruples is open. A second criterion uses the
fraction of subsets producing small signed sums when the
same integers are retained on both axes. Lean checks finite
steps.

For the [disjoint fourfold comparison](FOURFOLD_RELATIONS.md),
a sharper row estimate brings the squared mass for the
original weights down to $O(K^{-129/80+o(1)})$. All
multiplicatively dependent rational quartets can be
removed from both sides with an absolute power saving.
The remaining lower bound for the disjoint fourfold sum
is open. The note also gives a test using the two pure
occupancies and the sign of one mixed term.

The [occupied and missing members](ORBIT_NORMS.md) have a
common description by primitive points on the cubic lattice.
Grouping absolute scores by their Eisenstein norm divided by
$p$ gives a squared sum of $O(K^{-107/660+o(1)})$.
Pairs with nearby labels or small determinant can be removed
from the signed square. The remaining comparison of equal
and different types is open.

The [even-factor comparison](EVEN_PAIRS.md) returns directly to
the twin-prime asymptotic. It gives an analytic argument that
a signed sum over pairs of squarefree composites, each with
an even number of prime factors, differs from the twin count
by $O(X/(\log X)^{2+1/500})$. A uniform absolute bound allows
truncation to bounded factor counts. The signed asymptotic
is open. Lean checks the finite transfer and the equivalence
with `HardyLittlewood {0,2}` given three moment estimates.
The estimates and truncation argument are outside Lean.

The [three-or-more comparison](THREE_OR_MORE.md) uses two
nearby cutoffs to remove all semiprime entries from a second
signed test. Each side now has at least three prime factors.
For exactly three factors on both sides the limiting test
counts products of three primes at gap two with each largest
prime smaller than the product of the other two. Uniform
truncation to fixed factor counts remains open for this weight.
Lean verifies the finite formulas and conditional equivalence.
The analytic estimates are outside Lean.

The [signed and absolute tail study](HYBRID_SIGNS.md) pairs
the two weights at gap two. The signed limit is 2 in units
of the predicted twin count. The absolute tail above every
fixed factor count diverges in those units. The same
divergence holds when the second weight is multiplied by
the Möbius function, in which case signed cancellation would
give the twin asymptotic. Lean verifies the sine series,
kernel signs and limit transfers given the input estimates.
The prime distribution and integral bounds are outside Lean.

The [comparison for arbitrary patterns](COMPOSITE_TUPLES.md)
replaces the prime count on a dyadic interval by a signed sum
supported on starts with at least two composites. For every
fixed pattern, one may retain only starts with all prime factors
above $X^{1/s}$ at a cost that decays faster than any fixed
exponential in $s$ on the conjectured scale, up to arbitrary
log savings. Lean checks the finite identities, product bounds
and conditional transfer to `HardyLittlewood`. The analytic
estimates are outside Lean. The signed asymptotic remains open.

An [integer version of the comparison](BAND_COUNTS.md)
uses just the number of distinct prime factors in one
interval per composite. A [test with random binary words](PATTERN_MASKS.md)
shows that all lower order pattern predictions in compatible
progressions can coexist with complete absence of a chosen
pattern in a set sieved through a growing cutoff. It also
gives [two tests on genuine primes](PATTERN_MASKS.md#7-a-second-test-supported-on-the-actual-primes)
using bounded weights or a partition. Lean verifies the
finite probability formulas. The construction of the
infinite sets and the analytic estimates are outside Lean.

The [proper divisor product study](PROPER_PRODUCTS.md)
gives an equivalent cancellation problem with no prime
indicator for any fixed admissible pattern. The computable
regions yield the singular series via a Dickman integral.
At gap two the remaining sum runs over four large factors
with $ce-ad=2$ and has signs $\mu(d)\mu(e)$. Lean verifies
the finite partition and support. The analytic estimates
are outside Lean and the remaining cancellation is open.

At gap two the [central divisor calculation](CENTRAL_DIVISORS.md)
gives cancellation when both Möbius arguments are at
most $X^{0.532}$, even after taking absolute values of
individual row sums. It also removes some unequal ranges
using a small prime on one side. This calculation uses
Pascadi's November 2026 preprint [arXiv:2611.34917v1](https://arxiv.org/abs/2611.34917v1),
Corollaries 4.10 and 1.4, as stated in the [input ledger](CENTRAL_DIVISORS.md#input-ledger).
Lean checks finite sieve bounds and exponents. The
analytic results are outside Lean. Cancellation for
the remaining large divisors is open.
For [any fixed admissible pattern](CENTRAL_DIVISORS.md#8-extension-to-every-fixed-admissible-pattern),
one can also remove the region where the two largest
divisors are at most $X^{0.52}$ and the product of the
others is at most $X^{0.0077}$.

The [rough Möbius factorization](ROUGH_INVERSE.md) extends
the gap-two rectangle to every fixed exponent below $4/7$,
using the classical Deshouillers–Iwaniec estimate.
[Entire rows](ROUGH_INVERSE.md#8-removing-whole-rows-regardless-of-the-other-divisor)
can be removed if the smaller argument has a suitable
factor, with the larger argument unrestricted.
[Selected factors in the remaining region](SPLIT_DIVISORS.md)
give further cancellation up to exponent $0.59$ on
both arguments or $0.655$ on the larger one when
the other is at most $X^{0.50}$. In the first range
a [three-prime restriction](SPLIT_DIVISORS.md#6-the-three-prime-exception-gives-a-nonzero-main-term)
on both arguments has a nonzero signed main term.
[The same constant occurs for every admissible pattern](SPLIT_DIVISORS.md#7-a-main-term-inside-every-fixed-admissible-pattern)
when the product of the other divisors is sufficiently small.
[For general patterns](ROUGH_INVERSE.md#6-application-to-the-determinant-and-to-larger-tuples)
the caps can be $X^{0.55}$ on the largest two divisors
and $X^{0.009}$ on the product of the rest.
The [centered logarithm calculation](CENTERED_DIVISORS.md)
also estimates individual rough divisor errors in
intervals near the square root. Lean checks the finite
convolution, complementary identity and exponent bounds.
The analytic estimates are outside Lean. The joint
sign correlation needed at gap two is open.

The [quarter factor calculation](QUARTER_FACTORS.md)
reduces the square of exponents $(0.571,0.580]$ to
three prime configurations with an explicit main term,
or six convolutions with short arithmetic coefficients.
The [largest divisor argument](DOMINANT_DIVISOR.md)
changes one coefficient on the proper-divisor remainder
for any fixed pattern. At gap two it permits restricting
the larger Möbius argument to an even number of primes
on the entire sum.

The [simultaneous replacement](TWO_COMPOSITE_DIVISORS.md)
at gap two makes **both** arguments composite and
keeps all prime factors of both members below
$X^{1/2+o(1)}$. In a [second version](TWO_COMPOSITE_DIVISORS.md#7-removing-the-two-largest-primes-from-each-member)
each member must still exceed $X^{0.099}$ after
dividing out its largest two primes. The target there
is a signed asymptotic with the full singular series.
An [integer weight](TWO_COMPOSITE_DIVISORS.md#8-an-integer-weight-without-logarithms)
gives the transfer for any fixed even gap, and a
[sum of absolute discrepancies](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors)
is estimated over the short factors on one side.
The [small-prime calculation](INTEGER_MARKS.md) also
bounds the sum of absolute discrepancies across the
two exact lists of prime factors through $\exp(\sqrt{\log X})$.
A [variant with different parameters](INTEGER_MARKS.md#7-prescribing-additional-divisors-of-fixed-power-size)
adds a prescribed divisor through $X^{0.033}$ on
each member and excludes members with just one prime
factor through that cutoff by Möbius inversion.
The [sieve by prime intervals](ROUGH_BLOCKS.md) gives
a quantitative transfer to the true restriction through
$X^{1/s}$. At any fixed desired precision the contributing
members each have between three and a fixed number of
prime factors. The main term remains to be evaluated.

A [wider cutoff](POSITIVE_PAIRS.md) gives a positive
contribution of order at least $X/\log^2 X$ from actual
starts with a balanced triple on one side and three to
five primes on the other. The signed count can also have
large negative terms. As the short exponent $t$ decreases,
each sign occurs on at least a constant times $X/(t\log^2 X)$
starts for sufficiently large $X$, even with a fixed gap.
The net count still requires a sharper cancellation estimate.

The [smooth cutoff calculation](PROFILE_BIAS.md) evaluates
the extra main term when two Möbius cutoffs overlap. Two
profiles can approach each other uniformly while producing
very different sums against a prime at the neighboring position.
For one [explicit choice](PROFILE_BIAS.md#71-a-single-limit-with-growing-factor-count)
the difference has order $X/(\log X)^{15/8}$ and comes from
members with more than $\lfloor(\log\log X)/100\rfloor$
prime factors. The prime-pair count cancels from this difference.
An [estimate on both members](TWO_LARGE_COUNTS.md) gives
an asymptotic for the product of the differences when both
factor counts exceed this bound. For cutoff exponents below
$1/210$, the [resulting comparison](TWO_LARGE_COUNTS.md#6-a-comparison-using-the-square-on-the-low-members)
uses equal profiles below the factor-count threshold and
separate profiles above it. The signed remainder at prime-pair
precision is still open.

With [moving sharp cutoffs](LOW_POSITIVE.md) there is an
integer comparison nonnegative on every member with at most
$\lfloor(\log\log X)/100\rfloor$ factors. Where **both**
factor counts exceed this bound, the positive and negative
masses are each $\gg_h X/(\log X)^{8/5}$ but their difference
is $O_h(X/(\log X)^{1.85})$. This is cancellation on the
arithmetic sample. It does not evaluate the main term at
scale $X/(\log X)^2$.

At [two roughness cutoffs](ROUGH_SIGNS.md), the same weight
has positive and negative signed means of opposite sign
depending on which cutoff is used. On high members with no
prime through $\sqrt{T/B}$ the positive and negative pair
masses are each of order $X$. At this scale an absolute
estimate attributes the large negative contribution to
opposite signs of the two short Möbius sums on one member.
Against a balanced triple or a prime, each mass is of
order $X/\log X$. The remaining error still exceeds
prime-pair precision.

The [three-prime region](THREE_PRIME_REGION.md) removes a
positive-area set of three-prime members from both sides of
the integer comparison by changing weights on products of
at least four primes. The [five-prime calculation](FIVE_PRIMES.md)
counts $n=pqr,\ n+h=abc$ in specified ranges with $p,q,a,b,c$
prime. It gives a lower bound of order $X/\log^2 X$ with
$r$ a product of at most six primes and isolates a signed
remainder for the case $r$ prime. The estimates also apply
to [almost every product $bc$](FIVE_PRIMES.md#5-fixing-the-product-of-two-of-the-primes)
in the interior of its range.

An [ordered correction](ORDERED_CORRECTION.md) uses a prime
factor of $n+h$ to remove selected factorizations $n=tqr$
with $q,r$ prime and $t$ arbitrary from the signed comparison.
A finite Dirichlet inverse accounts for all overlaps when
$t$ is composite.

The [extension to composite factors](GROUPED_FACTORS.md)
works in both orientations simultaneously. It groups the
complement of a prime into three factors, tests a divisor
of the other member, and resolves overlaps by successive
mergers. The signed asymptotic remains open. The
distribution input here requires a selected prime larger
than $X^{3/8}$ and leaves triples near equal exponents.

The [divisor tests in short intervals](DIVISOR_OBSTRUCTION.md)
give two nonnegative models on actual integers with identical
divisor data through any fixed exponent below one. These models
allow gaps to vary. A [separate result at the exact shifts](SHIFTED_OBSTRUCTION.md)
gives signed cancellation for every fixed pattern. With a
divisor $d$ at one designated position, it allows the other
divisors to have least common multiple through
$\sqrt{X/d}\,X^{-\epsilon}$. At $d\le X^{5/8}$ the signed test
uses only primes, semiprimes and balanced triples.
For its [correlation with a neighboring prime](ROUGH_BLOCKS.md#4-application-to-the-neighboring-prime)
one can replace that prime by a signed count on composites
with at least three factors, again with a quantitative error.
Lean checks finite identities and inequalities. The
analytic arguments are outside Lean, and the required
correlation is open.

**"No `sorry`" does not mean that the conjecture is proved.** Sections 2 to 8 of the paper
are proved, some of them in a corrected form (see [Corrections](#corrections-to-the-paper)).
The last step of the paper is not proved, and nobody knows a proof. Until 4 December 2026
it was a theorem with a `sorry`. It is a **hypothesis** now: a definition of type `Prop`,
which every theorem about prime tuples takes as an assumption. The paper does the same from
its revision of December 2026 (Section 9, equation (16)).

The open statements, from strong to weak:

| Lean name | What it says | Status |
| --- | --- | --- |
| `StatisticallyRepresentative H` | in the single windows `[p_n², p_{n+1}²)`: actual / expected → 1 | **false on average** for `k = 1` (the limit is `e^γ/2`); what the paper said until December 2026 |
| `WindowRatio H c` | in the single windows: actual / expected → `c` | for `k = 1` it implies Brocard's conjecture for all large `n`, an open problem (`brocard_of_windowRatio`) |
| `AverageWindowRatio H c` | summed over the first `N` windows: actual / expected → `c` | **the Hypothesis of the paper** (eq. (16)). [Proved for singletons](transfer/WINDOWS.md) at `e^γ/2` and equivalent to Hardy–Littlewood at `(e^γ/2)^k` for admissible patterns |
| `WindowLowerBound H` | infinitely many windows contain at least `c · A_{k,p_n}` candidate tuples, for some `c > 0` | open for `k ≥ 2` |
| `WindowSupply H` | infinitely many windows contain a candidate tuple | **equivalent to the next line** (`windowSupply_iff`) |
| `InfinitelyManyPrimeTuples H` | infinitely many prime tuples with pattern `H` | for `{0, 2}` the twin prime conjecture |
| `HardyLittlewood H` | `π_k(x) ~ 𝔖(H) · x / (ln x)^k` | proved for `k = 1` in the [transfer](transfer/README.md). Open for fixed admissible patterns with `k ≥ 2`. |

So the honest summary is: the formalization verifies the sieve, the counting, the constants
and the limits of the paper; it proves that long windows are statistically representative
and that short ones need not be; and it shows precisely that the remaining step is not a
detail but the whole difficulty of the conjecture.

## Files

| File | Paper | Content | `sorry` |
| --- | --- | --- | --- |
| `BitstringSieve/Basic.lean` | §2 | `prm n` = `p_n` (with `p_0 = 1`), primorials | 0 |
| `BitstringSieve/Sieve.lean` | §2, §3 | `CONCAT`, `STRETCH`, `AND`, `NOT`, `NEXT1` on lists of bits; the recurrence; it generates the primes; symmetry | 0 |
| `BitstringSieve/Counting.lean` | §4 | exact number of candidate tuples (Chinese remainder theorem) | 0 |
| `BitstringSieve/Density.lean` | §5 | `G`, densities, eq. (5) to (9) | 0 |
| `BitstringSieve/SieveBound.lean` | §6 | `p_n · ρ(p_n) → ∞` by an elementary argument | 0 |
| `BitstringSieve/Border.lean` | §6 | border of candidate elimination; `A_{k,p_n} → ∞` | 0 |
| `BitstringSieve/Bitmatrix.lean` | §7, §8 | bitmatrix, `J`, eq. (14), row index of elimination | 0 |
| `BitstringSieve/RowBalance.lean` | §8 | eq. (15) with an error bound and as a limit | 0 |
| `BitstringSieve/SingularSeries.lean` | §5 | the constant of the conjecture exists, for every pattern | 0 |
| `BitstringSieve/Legendre.lean` | §6, §9 | candidate tuples in an interval at any position: the mean over all positions, Legendre's bound, long windows, an upper bound for the window | 0 |
| `BitstringSieve/Tests.lean` | §9 | the empty stretch before `p_{n+1}`; the symmetric countermodel | 0 |
| `BitstringSieve/Main.lean` | §6, §8, §9 | the hypotheses and what follows from them | 0 |
| `BitstringSieve/SieveScale.lean` | extension | a logarithmic weight for the sieve recurrence | 0 |
| `BitstringSieve/ClassSieve.lean` | extension | a quantitative sieve estimate uniform in the residue class | 0 |
| `BitstringSieve/Elimination.lean` | extension | survival histories, witnesses for late losses | 0 |
| `BitstringSieve/ShortWindows.lean` | extension | an upper bound for each window and an early-stage asymptotic | 0 |
| `BitstringSieve/LateLoss.lean` | extension | fixed-divisor loss bound, limit, equivalence and sufficient condition | 0 |
| `BitstringSieve/DepthTransfer.lean` | extension | comparison for nondecreasing stopping indices | 0 |
| `BitstringSieve/ProductSieve.lean` | extension | upper sieve for the values of a product on a finite set | 0 |
| `BitstringSieve/FactorBands.lean` | extension | singleton density and prime count in a factor range | 0 |
| `BitstringSieve/DoubleComposite.lean` | extension | cover double composites by rectangles of factors | 0 |
| `BitstringSieve/Grid.lean` | extension | count local residue pairs and derive divisibility estimates | 0 |
| `BitstringSieve/MovingPairs.lean` | extension | separate moving cutoffs for the two members | 0 |
| `BitstringSieve/Quadratic.lean` | extension | normalized product bound under `Quad.Distribution` | 0 |
| `BitstringSieve/Mixed.lean` | extension | mixed pairs and the first prime that eliminates a start | 0 |
| `BitstringSieve/MixedBands.lean` | extension | count starts in bands of least prime factors | 0 |
| `BitstringSieve/MixedLinear.lean` | extension | unconditional linear bound on each interval of exponents | 0 |
| `BitstringSieve/MixedDivisors.lean` | extension | Möbius identity and signed tail on composite partners | 0 |
| `BitstringSieve/MixedSlope.lean` | extension | bound higher prime powers and isolate the slope criterion | 0 |
| `BitstringSieve/MixedLoss.lean` | extension | relate actual sieve losses to both mixed counts and the quadratic bound | 0 |
| `BitstringSieve/MixedKernel.lean` | extension | orthogonality and cancellation of paired divisor indices | 0 |
| `BitstringSieve/MixedCancellation.lean` | extension | compare the Möbius tail with the weight on rough composites | 0 |
| `BitstringSieve/MixedComplement.lean` | extension | complementary divisors, block parity and the even-factor criterion | 0 |
| `BitstringSieve/MixedTwoBlock.lean` | extension | smaller whole blocks, cofactor tests and the two-block residual | 0 |
| `BitstringSieve/MixedDeterminant.lean` | extension | determinant lines, local factors, centering and exceptional gaps | 0 |
| `BitstringSieve/MixedShortShifts.lean` | extension | partner hit counts, transfer and within-cell covariance | 0 |
| `BitstringSieve/MixedAccumulation.lean` | extension | accumulated increments, singleton endpoint and grouped counts | 0 |
| `BitstringSieve/MixedEqualConductor.lean` | extension | unit matching matrices, local projections and matched weights | 0 |
| `BitstringSieve/MixedJacobiPhases.lean` | extension | shifted Jacobi sums, phase powers, discriminants and group splitting | 0 |
| `BitstringSieve/MixedAlignment.lean` | extension | cofactor rows, rough composites, signed errors and variance | 0 |
| `BitstringSieve/MixedSharedPrime.lean` | extension | four local forms, triangular weights and centered distinct pairs | 0 |
| `BitstringSieve/MixedPrimeSteps.lean` | extension | finite Fourier projections, residue variance and geometric weights | 0 |
| `BitstringSieve/MixedFixedPower.lean` | extension | allowed digits, self-pair cancellation and signed variance bounds | 0 |
| `BitstringSieve/MixedBinaryTernary.lean` | extension | binary and ternary interaction, digit depths and quadratic coefficient | 0 |
| `BitstringSieve/MixedSingleTwist.lean` | extension | conductor 1080, half-period cancellation and large factors | 0 |
| `BitstringSieve/MixedShortLines.lean` | extension | truncated convolution, short determinant lines and Fourier modes | 0 |
| `BitstringSieve/MixedDistinguishedPrimes.lean` | extension | rational collisions, moment bounds and the prime factor ranges | 0 |
| `BitstringSieve/MixedLiftVariance.lean` | extension | variance on lifts, complementary divisors and exponent bounds | 0 |
| `BitstringSieve/MixedLocalDensities.lean` | extension | shared prime powers, shifted products and moment exponents | 0 |
| `BitstringSieve/MixedSelectedFrequencies.lean` | extension | inverse phases, selected second moment and step exponents | 0 |
| `BitstringSieve/MixedKloostermanBoxes.lean` | extension | rectangle inequality, local factors and step exponents | 0 |
| `BitstringSieve/MixedPrimeSquares.lean` | extension | prime-square lifts, local costs and improved step exponents | 0 |
| `BitstringSieve/MixedColumnRatios.lean` | extension | common columns, multiplicities, critical ratios and exponent bounds | 0 |
| `BitstringSieve/MixedDistinctRectangles.lean` | extension | short integer relations, second-moment costs and factor cutoffs | 0 |
| `BitstringSieve/MixedReciprocalSections.lean` | extension | node and critical-point algebra, squarefree counting and factor cutoffs | 0 |
| `BitstringSieve/MixedGapAverages.lean` | extension | gap overlaps and a fourth-moment sampling inequality | 0 |
| `BitstringSieve/MixedQuarticFibres.lean` | extension | quartic level counts, finite transform energy and sparse sums | 0 |
| `BitstringSieve/MixedLevelTranslates.lean` | extension | inverse shifts, Gram bounds, projection split and fourth moments | 0 |
| `BitstringSieve/MixedQuarticMonodromy.lean` | extension | critical collisions, weight and dimension identities, covariance estimates | 0 |
| `BitstringSieve/MixedRectangleOverlaps.lean` | extension | fixed rectangle, weighted Gram bounds, overlaps and random restrictions | 0 |
| `BitstringSieve/MixedProductMatrices.lean` | extension | independent products, edge covers, grouped squares and moment inequalities | 0 |
| `BitstringSieve/MixedScalarRatios.lean` | extension | scalar pairs, weighted ratio energy, signed roots and rank counts | 0 |
| `BitstringSieve/MixedGapCharacterMoment.lean` | extension | Parseval, primitive lifts, triangular transformations and Gram bounds | 0 |
| `BitstringSieve/MixedFixedTriangles.lean` | extension | fourth moment exchange, forced directions, anchored sums and diagonal count | 0 |
| `BitstringSieve/MixedSharedCells.lean` | extension | shared cells, covariance exchange, pairwise independence, variance and affine line means | 0 |
| `BitstringSieve/MixedLargeDeterminants.lean` | extension | signed matrix sums, spectral tail inequality and determinant incidence counts | 0 |
| `BitstringSieve/MixedConstantDirection.lean` | extension | shape exchange, primitive lifts, singular vectors and sparse character sums | 0 |
| `BitstringSieve/MixedEvenRatios.lean` | extension | fixed-column exchange, character ratios, interval errors and the triangular bound | 0 |
| `BitstringSieve/MixedDenominatorTwists.lean` | extension | reciprocal denominator changes, character columns, product energy and fourth-norm selection | 0 |
| `BitstringSieve/MixedCubicLines.lean` | extension | quadratic inputs, tuple energies, incidence bounds and the cycle equation | 0 |
| `BitstringSieve/MixedCommonHeights.lean` | extension | private row sums, projection variance, degree bounds and ratio energy | 0 |
| `BitstringSieve/MixedMobiusSquares.lean` | extension | Möbius selection, lifted phases, orthogonality and energy bounds | 0 |
| `BitstringSieve/MixedPhaseZero.lean` | extension | anchor directions, centered character sums, power-sum limit and orbit bound | 0 |
| `BitstringSieve/MixedPrimeCosets.lean` | extension | short ratios, coset moments, kernel shifts and integer variance | 0 |
| `BitstringSieve/MixedPartialTriples.lean` | extension | triple cycles, weighted ratio energy, direction means and common rays | 0 |
| `BitstringSieve/MixedDirectionCycles.lean` | extension | square-class masks, moments of translated sums and the Gram inequality | 0 |
| `BitstringSieve/MixedDirectionLags.lean` | extension | weighted moments, direction relations and multiplicative correlations | 0 |
| `BitstringSieve/MixedLargeHeight.lean` | extension | fraction exchange, four corners, matrix trace and fibre cutoff | 0 |
| `BitstringSieve/MixedAnchorTails.lean` | extension | shared-side count, overlap identity, strip energies and tail bounds | 0 |
| `BitstringSieve/MixedCrossingCells.lean` | extension | crossings, prescribed coordinates, matching costs and threshold changes | 0 |
| `BitstringSieve/MixedPrivateRow.lean` | extension | single-row factorization, Gram exchange, truncation and exponents | 0 |
| `BitstringSieve/MixedRowEnergyTail.lean` | extension | centered rectangles, repeated rows, tail and concentration inequalities | 0 |
| `BitstringSieve/MixedTwoRootTail.lean` | extension | ordered roots, common edge removal, weighted factorizations and exponents | 0 |
| `BitstringSieve/MixedAlignedEdges.lean` | extension | interval shifts, collisions, reciprocal multiplicity, moments and exponents | 0 |
| `BitstringSieve/MixedAnchorPin.lean` | extension | prescribed strip, centered products, squared Gram kernel, row cutoff and exponents | 0 |
| `BitstringSieve/MixedSlopeSquares.lean` | extension | scaled row pairs, four-cycles, slope sums, excess, mixed Cauchy and exponents | 0 |
| `BitstringSieve/MixedCubicRotations.lean` | extension | orbit scores, degree bounds, centering and interpolation | 0 |
| `BitstringSieve/MixedNumeratorSums.lean` | extension | frequency multiplicities, numerator pairs and connected graph identities | 0 |
| `BitstringSieve/MixedFourfoldRelations.lean` | extension | rooted moments, bounded incidences and fourfold matching algebra | 0 |
| `BitstringSieve/MixedOrbitNorms.lean` | extension | cubic lattice, norm and scale identities, ranks and pair separation | 0 |
| `BitstringSieve/EvenPairs.lean` | extension | squarefree support, exact gap-two transfer and conditional twin equivalence | 0 |
| `BitstringSieve/ThreeOrMore.lean` | extension | neighboring divisor cutoffs, large blocks and the gap-two transfer | 0 |
| `BitstringSieve/HybridSigns.lean` | extension | signed coefficients, kernel signs and absolute tail obstruction | 0 |
| `BitstringSieve/CompositeTuples.lean` | extension | two or more composites, divisor products and the transfer for any pattern | 0 |
| `BitstringSieve/PatternMasks.lean` | extension | binary word probabilities, proper marginals and products | 0 |
| `BitstringSieve/ProperProducts.lean` | extension | overlap, partition and support for the proper divisor sum | 0 |
| `BitstringSieve/CentralDivisors.lean` | extension | block sieve bounds and exponents for the large proper divisors | 0 |
| `BitstringSieve/RoughInverse.lean` | extension | sifted Möbius convolution, centered divisor identity and exponent bounds | 0 |
| `BitstringSieve/QuarterFactors.lean` | extension | inverse expansion, prime configurations and exponent bounds | 0 |
| `BitstringSieve/DominantDivisor.lean` | extension | divisor selection, cofactor order and the two-sided correction | 0 |
| `BitstringSieve/ThreePrimeRegion.lean` | extension | marked prime ranges, cofactor support and sieve inequalities | 0 |
| `BitstringSieve/OrderedCorrection.lean` | extension | ordered factors and finite Dirichlet inversion for overlapping corrections | 0 |
| `BitstringSieve/GroupedFactors.lean` | extension | restricted divisor inversion, size ceilings and cancellation in both orientations | 0 |
| `BitstringSieve/DivisorObstruction.lean` | extension | transposition cancellation, nonnegative tensor weights and the approximation bound | 0 |
| `BitstringSieve/RoughBlocks.lean` | extension | truncation by products, the last occupied band and the error bound | 0 |
| `BitstringSieve/PositivePairs.lean` | extension | divisor signs, central interval, sieve penalties and exponent checks | 0 |
| `BitstringSieve/ProfileBias.lean` | extension | smooth comparison, normalization, diagonal lower bound and affine cancellation | 0 |
| `BitstringSieve/TwoLargeCounts.lean` | extension | summation over local prime assignments and removal of the two low-count slices | 0 |
| `BitstringSieve/LowPositive.lean` | extension | nonnegative replacement on low counts, support margins and forced cancellation | 0 |
| `BitstringSieve/RoughSigns.lean` | extension | integral sign inequality, local Fourier and divisor factors and absolute sign error | 0 |
| `BitstringSieve/OvertoneLedger.lean` | extension | divisor counts and a sufficient weighted criterion for prime pairs | 0 |
| `BitstringSieve/SwitchedSemiprimes.lean` | extension | restricted semiprimes, determinant progression and finite sieve bound | 0 |
| `BitstringSieve/AbsentDivisors.lean` | extension | empty divisor intervals, orthogonal local functions and a finite sieve bound | 0 |
| `BitstringSieve/WideDivisors.lean` | extension | exact reverse double hits, simultaneous charge removal for balanced triples and exceptional sets | 0 |
| `BitstringSieve/HitSplits.lean` | extension | Rosser sieve prefixes, two prime ranges, and the signed bound for nonempty divisor sets | 0 |
| `BitstringSieve/JointSieve.lean` | extension | local trial cutoffs, semiprime cancellation, and the binary weight | 0 |
| `BitstringSieve/OrderedTrials.lean` | extension | ordered complements, a short upper bound for mixed triples, and reflection | 0 |
| `BitstringSieve/CompanionCounts.lean` | extension | separating marks on cofactor intervals, two-sided bounds and the collision error | 0 |
| `BitstringSieve/EmptyGroups.lean` | extension | empty-group gain, exact costs, control of the old score and five-type credits | 0 |
| `BitstringSieve/AdjacentRecovery.lean` | extension | forced recovery, group bounds, trial matching and directed credits | 0 |
| `BitstringSieve/CofactorSieve.lean` | extension | six-factor binary bound, two prescribed trials and fifth-root transfer | 0 |
| `BitstringSieve/ParitySieve.lean` | extension | signed divisor correlations, complementary bounds and main-term comparison | 0 |
| `BitstringSieve/BandCorrelation.lean` | extension | large-prime separation, negative contributions and reverse distribution bounds | 0 |
| `BitstringSieve/FactorContrast.lean` | extension | signed factorization test, negative slopes and recovered cofactor counts | 0 |
| `BitstringSieve/NoBandHit.lean` | extension | rough cofactors avoiding band primes, single hits and short sieve levels | 0 |
| `BitstringSieve/SingleHit.lean` | extension | second-hit subtraction, factor counts, sieve levels and single-hit estimates | 0 |
| `BitstringSieve/ForcedPrime.lean` | extension | forced prime size, character sums, conductor losses and signed comparison | 0 |
| `BitstringSieve/GaussPair.lean` | extension | paired character energy, fixed shift, moment split and denominator range | 0 |
| `BitstringSieve/JointSpectrum.lean` | extension | common denominators, moment inequalities and conductor ranges at the square-root scale | 0 |
| `BitstringSieve/RelativePhase.lean` | extension | orbit averages, relative character restrictions and the balanced denominator estimates | 0 |
| `BitstringSieve/CrossModuli.lean` | extension | common divisors of moduli, dispersion, inverse switch and product groupings | 0 |
| `BitstringSieve/PrincipalMultiples.lean` | extension | Ramanujan sums on multiples, centered progression sums and triple-convolution exponent bounds | 0 |
| `BitstringSieve/ThreePairings.lean` | extension | overlapping prime pairs, common congruences, projection bounds and permutation weights | 0 |
| `BitstringSieve/AnchoredCompletions.lean` | extension | common factors in nearby products, overlapping deletion tests and short determinant counts | 0 |
| `BitstringSieve/ShortDeterminants.lean` | extension | local gap factors, mixed windows, signed pair expansion and sufficient threshold | 0 |
| `BitstringSieve/CongruenceErrors.lean` | extension | inverse class, quotient recovery, phase separation and trilinear exponent bounds | 0 |
| `BitstringSieve/ThreePrimeIndices.lean` | extension | shared modulus, ratio collisions, grouped coefficient norms and spectral exponent bounds | 0 |
| `BitstringSieve/JointFactors.lean` | extension | two-sided inverse phases, ratio collisions, subproduct selection and local exponent bounds | 0 |
| `BitstringSieve/DualWindows.lean` | extension | Fourier energy, weighted repeated products, spectral costs and exceptional twists | 0 |
| `BitstringSieve/ConductorBands.lean` | extension | conductor lifts, two Gauss transforms, character norms and exponent bounds | 0 |
| `BitstringSieve/PhasePairing.lean` | extension | inverse phase cancellation, centered square, lifted levels and additive mode bounds | 0 |
| `BitstringSieve/DirichletBounds.lean` | extension | residue variance, translated anchors, sparse selections and the phase obstruction | 0 |
| `BitstringSieve/NeighborCorrelations.lean` | extension | signed lags, Fourier energy, symmetric differences and odd parity | 0 |
| `BitstringSieve/RoughChanges.lean` | extension | composite corners, residue masses, variance and sieve margins | 0 |
| `BitstringSieve/JointCounts.lean` | extension | least-factor partition, joint sieve constraints and parity comparison | 0 |
| `BitstringSieve/MobiusTail.lean` | extension | divisor marks, changes between cutoffs, signs and smoothing | 0 |
| `BitstringSieve/ActivePairs.lean` | extension | pair charges, additional primes, subset induction and sieve levels | 0 |
| `BitstringSieve/AdaptiveBudget.lean` | extension | four active factors, terminal sets, aggregate costs and tail bounds | 0 |
| `BitstringSieve/OverlappingProducts.lean` | extension | second differences, five replacements, overlaps and the third sieve level | 0 |
| `BitstringSieve/SameParity.lean` | extension | sign restrictions, character energy, local factors and conditional bounds | 0 |
| `BitstringSieve/Audit.lean` | | checks: no `sorry`, the axioms, the hypotheses are definitions | 0 |
| `checks/*.py` | | the numerical checks quoted below | |

## What is proved

| Separate [TupleTransfer build](transfer/PAIR_RESULTS.md) | Lean |
|---|---|
| At most four prime factors per member of every admissible pair, counting multiplicity | `Lower.infinitelyMany_four_factors` |
| At most three per member, both squarefree, with a quantitative lower bound | `Lower.Richert.count`, `Lower.Richert.infinitelyMany_three_factors` |
| Unconditional lower bound averaged over short even gaps | `ShortGaps.finite`, `ShortGaps.lower` |
| Conditional implication from the open signed divisor estimate to infinitely many twins | `FixedGap.exact_dyadic`, `FixedGap.twins` |

| Paper | Statement | Lean |
| --- | --- | --- |
| eq. (1) | The recurrence `S_{p_{n+1}} = AND(CONCAT(S_{p_n}, p_{n+1}), NOT(STRETCH(S_{p_n}, p_{n+1})))`, `p_{n+1} = NEXT1(S_{p_n})`, started with `S_1 = (1)`, is implemented literally on lists of bits. Bit `i` of `S_{p_n}` is 1 exactly when `i` is coprime with `p_n#`, and `NEXT1(S_{p_n})` is the next prime. | `sieve_correct`, `bit_eq_true_iff`, `NEXT1_S_eq_nth` |
| eq. (2) | `S_{p_n}` has length `p_n#`. | `length_S` |
| §3 | The bitstring is a palindrome (without its last bit). | `bit_symm` |
| eq. (3) | The number of 1s is `∏ (p_i − 1)`. | `count_ones_S`, `count_ones_formula` |
| eq. (4), corrected | The number of candidate tuples with offsets `H` in one period is `∏_{p ≤ p_n} (p − ν_p(H))`, where `ν_p(H)` is the number of different residues of the offsets modulo `p`. | `candidateCount_primorial` |
| eq. (4), as in the paper | `∏ (p_i − k)` for twin primes, prime quadruplets `{0,2,6,8}` and sextuplets `{0,4,6,10,12,16}`. | `twin_count`, `quadruplet_count`, `sextuplet_count` |
| eq. (5), (6) | `G` and the density as a product. | `G_eq_inv_rho`, `rho_eq_prod` |
| §5 | The density of candidate tuples tends to 0. | `rho_tendsto_zero` |
| eq. (7), (8) | The densities of "least prime factor is `p_n`" add up to 1. | `hasSum_lpfDensity` |
| eq. (9) | `(1/2) · G_{p_n,1}² / G_{p_n,2}` converges to `C₂ = ∏_{p ≥ 3} (1 − 1/(p−1)²)`, and `C₂ ≥ 1/2`. | `twin_constant_partial`, `twin_constant_limit`, `twinConstant_pos` |
| eq. (9), every pattern | `G_{p_n,1}^k / G_{p_n,k}` converges for every pattern with `k` offsets. The limit is positive for every admissible pattern. It is 1 for single primes and `2·C₂` for twin primes. | `singularPartial_tendsto`, `singularSeries_pos`, `singularSeries_single`, `singularSeries_twin` |
| §6 | A candidate prime of `S_{p_n}` before `p_{n+1}²` is a prime; the candidate tuples between `p_n²` and `p_{n+1}²` are exactly the prime tuples there. | `prime_of_candidate_lt_sq`, `windowStarts_eq` |
| eq. (11), (13) | `A_{k,p_n} → ∞` for every admissible pattern. | `expectedCount_tendsto_atTop` |
| §6, §9 | `A_{k,p_n}` is exactly the mean over all positions: an interval of length `L` that takes each of the `p_n#` positions once meets `L · p_n#_k` candidate tuples in total. | `sum_intervalCount_period` |
| §7 | Bitmatrix; every black column has exactly one white square; centrosymmetry. | `matEntry_eq_true_iff`, `black_column_unique_zero`, `bitmatrix_centrosymmetric` |
| eq. (14) | `1 + J_{p_n} · p_{n−1}# ≡ 0 (mod p_n)`; `J = 1, 1, 4, 3, 10, 10` for the first six primes. | `J_spec`, `J_values` |
| §8 | Row index of elimination `R(c) = 1 + ((J·c) mod p_n)`. | `eliminated_row_iff` |
| §8 | A manipulated `J` does not change the first row. | `first_row_independent_of_J` |
| §8 | All rows together eliminate `φ(p_{n−1}#)` candidates. | `sum_rowElims` |
| eq. (15), corrected | Every row eliminates `φ(p_{n−1}#) / p_n` candidates up to an error of at most `2^{n−1}`; the ratio tends to 1, for every choice of rows. | `rowElims_balance`, `rowElims_ratio_tendsto` |
| §9, first fact | In an interval of length `L`, at **any** position, the number of candidate tuples of `S_{p_n}` is `L · ρ` up to an error of at most `2 · (k+1)^n` (Legendre's sieve for tuples, in residue classes). | `classCount_bound`, `intervalCount_bound`, `intervalCount_bound_pow` |
| §9, first fact | **Long windows are statistically representative**: for a window at least `(k+2)^n` times as long as the window of the paper, actual / expected → 1, at every position. | `longWindow_ratio_tendsto` |
| §9, second fact | **A short stretch can be empty**: no candidate tuple of `S_{p_n}` starts in `[2, p_{n+1} − w)`, and the expected number in that stretch tends to infinity. | `intervalCount_before_next_prime`, `expected_before_next_prime_tendsto` |
| | An upper bound for the window of the paper: at most `(p_{n+1}² − p_n²) · ρ(p_m) + 2 · (k+1)^m`, for every `m ≤ n`. | `windowStarts_card_le` |
| §9 | The Hypothesis (eq. (16)) with any `c > 0` gives infinitely many prime tuples. | `infinitelyMany_of_averageWindowRatio` |
| §9 | The same statement for the single windows implies the Hypothesis. | `averageWindowRatio_of_windowRatio` |
| §9 | For single primes, the statement for the single windows implies that the number of primes between `p_n²` and `p_{n+1}²` tends to infinity. So for all large `n` there is at least one prime there, and at least four (Brocard's conjecture). | `primes_between_squares_of_windowRatio`, `prime_between_squares_of_windowRatio`, `brocard_of_windowRatio` |
| §9, third fact | "Infinitely many windows contain a candidate tuple" ⇔ "infinitely many prime tuples". For `{0, 2}`: ⇔ the twin prime conjecture. | `windowSupply_iff`, `windowSupply_twin_iff` |
| §9 | The asymptotic frequency of Hardy and Littlewood gives infinitely many prime tuples; for `{0, 2}` it is `π₂(x) ~ 2·C₂·x/(ln x)²`. | `infinitelyMany_of_hardyLittlewood`, `twin_prime_asymptotic_of_hardyLittlewood` |

Several of these proofs are not in the paper. `A_{k,p_n} → ∞` is stated in the paper without
proof; the proof here (`SieveBound.lean`) needs neither Mertens' theorem nor the prime
number theorem. Equation (15) was argued statistically in the paper; here it is a theorem
(Legendre's inclusion–exclusion, `resCount_bound`), and it does not use the mean of
`J_p / p`. The paper computes the constant for twin primes; `SingularSeries.lean` proves
that the same limit exists for every pattern (each prime `p > k²` gives a factor between
`1 − k²/p²` and 1, `tuple_factor_bounds`). The three facts of Section 9 were found here.

## The hypothesis, and why it is a hypothesis

```lean
def AverageWindowRatio (H : Finset ℕ) (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.range N, ((windowStarts H n).card : ℝ)) /
      (∑ n ∈ Finset.range N, expectedCount H n)) atTop (𝓝 c)

theorem infinitelyMany_of_averageWindowRatio (hadm : Admissible H) (hc : 0 < c)
    (h : AverageWindowRatio H c) : InfinitelyManyPrimeTuples H
```

`windowStarts H n` are the candidate tuples of `S_{p_n}` between `p_n²` and `p_{n+1}²`, and
`expectedCount H n` is the paper's `A_{k,p_n}`. The paper writes the numerator as
`π_k(p_{n+1}²)`; the two differ by a bounded number, which does not change the limit.

The weakest form, `WindowSupply H` (infinitely many windows contain a candidate tuple), **is
equivalent to the conclusion** (`windowSupply_iff`, proved). For `H = {0, 2}` it *is* the
twin prime conjecture (`windowSupply_twin_iff`). For single primes it is true and proved
(`window_supply_single`, from Euclid's theorem). So no further work on Sections 2 to 8 can
prove it. A new mathematical idea is necessary.

### Why the argument of the paper does not prove it

1. **Scale.** The symmetry and row balance in Sections 7–8 describe a whole period
   (length `p_n# ≈ e^{p_n}`) or a whole row (length `p_{n−1}#`). The window length
   `(p_{n+1} − p_n)(p_{n+1} + p_n)` depends on the prime gap and is at least
   `4·p_n + 4` for `p_n ≥ 3`. The mean over *all* positions of this window is exactly
   `A_{k,p_n}` (`sum_intervalCount_period`). The question concerns *one* position.
   The new upper bound (`window_upper`) applies there but allows the count to be zero.
   For twins, `checks/intervals.py` shows how much the count varies across positions.

   | `p_n` | length | mean = `A_{2,p_n}` | min | max | the window itself |
   | --- | --- | --- | --- | --- | --- |
   | 7 | 72 | 5.14 | 3 | 7 | 4 |
   | 11 | 48 | 2.81 | 1 | 5 | 2 |
   | 13 | 120 | 5.93 | 2 | 9 | 7 |
   | 17 | 72 | 3.14 | **0** | 7 | 2 |
   | 19 | 168 | 6.56 | 1 | 11 | 4 |

   In `S_17` there are positions where an interval of that length contains no candidate
   twin prime at all. (The paper says the same in Section 6: the largest distance between
   candidate twin primes in `S_17` is 108, more than `19² − 17² = 72`.) In general, a
   periodic and symmetric pattern can have a large mean and an empty window
   (`arbitrarily_large_mean_with_empty_window` in `Tests.lean`: period `4L`, 1s exactly at
   the positions `L` to `3L`, window `[0, L)`).
2. **The error term.** The exact tool to count candidate tuples in an interval is
   inclusion–exclusion (Legendre's sieve). It is proved here for tuples
   (`classCount_bound`): the error is at most `2 · (k+1)^n`, one unit for each term of the
   inclusion–exclusion, and it does not get smaller when the interval gets shorter. For the
   window of the paper the bound is useless: for twin primes at `p_n = 19` the expected
   number is 6.56 and the bound is 8748. Sieve theory (Brun, Selberg) exists to reduce this
   error, and it succeeds when the sieving primes are below `x^{1/u}` for a large fixed `u`.
   It does not reach `x^{1/2}`, which is where the border of candidate elimination is.
   Selberg's *parity problem* explains why: there are sets of numbers (for example the
   numbers with an even number of prime factors) that give the same counts in residue
   classes as the primes, within the available error, but contain no primes. The bitmatrix
   analysis uses only counts in residue classes, so it cannot tell these sets apart.
3. **There is a sustained local phenomenon ahead of the border, and for single primes it is
   known exactly.** By the prime number theorem the density of primes near `x = p_n^u` is
   `1 / (u · ln p_n)` for `1 ≤ u ≤ 2`. By Mertens' theorem the density of candidate primes
   in the whole bitstring `S_{p_n}` is `∏ (1 − 1/p) ≈ e^{−γ} / ln p_n`. So in `S_{p_n}` the
   local density of 1s, divided by the mean density, is

   | position | `[2, p_n]` | just after `p_n` | `p_n^{1.78}` | just before `p_n²` |
   | --- | --- | --- | --- | --- |
   | local density / mean density | 0 | `e^γ ≈ 1.78` | 1 | `e^γ/2 ≈ 0.89` |

   The start of every bitstring is not uniform at all: it is empty up to `p_n`, then it has
   78 % more 1s than the mean, and at the border it has 11 % less, for ever. For twin
   primes the deficit at the border is about 21 %, `(e^γ/2)² ≈ 0.7931` (this is what Hardy
   and Littlewood predict and what the numbers show). This is the kind of thing that
   Section 8 of the paper said could not exist. It has a simple cause: position 0 is the one
   place where the multiples of all primes are in phase.

   | up to `x` | primes / `Σ A_1` | twin primes / `Σ A_2` |
   | --- | --- | --- |
   | 10⁵ | 0.9005 | 0.8031 |
   | 10⁶ | 0.8953 | 0.7986 |
   | 10⁷ | 0.8930 | 0.8016 |
   | 10⁸ | 0.8918 | 0.7954 |
   | limit | 0.8905 | 0.7931 |

   (`checks/windows.py`. Up to 10⁸ every window contains a twin prime, so the *conclusion*
   is in good health; it is the *reason* that fails.) Beyond `p_n²` the ratio is
   `e^γ · ω(u)` with Buchstab's function `ω`, and it tends to 1 very fast as `u` grows. So
   "statistically representative" is true far from the start of the bitstring, and it is
   not true at `p_n²`, where the paper needs it.
4. **The argument proves too much.** It uses the length of the window only through "the
   expected number tends to infinity". Two cases show that this is not enough.
   * *Proved here.* No candidate tuple of `S_{p_n}` starts in `[2, p_{n+1} − w)`, where `w`
     is the width of the pattern (`intervalCount_before_next_prime`), and the expected
     number of candidate tuples in that stretch tends to infinity
     (`expected_before_next_prime_tendsto`). The stretch has length about `p_n`; the window
     has length `4·p_n + 4` or more.
   * *From the literature.* Rankin (1938) proved that there are infinitely many gaps
     between consecutive primes that are longer than `ln x · f(x)` with `f(x) → ∞`. At
     least half of such a gap lies between some `p_n²` and `p_{n+1}²`. That half contains
     no candidate of `S_{p_n}`, and its expected number of candidates, about
     `e^{−γ} · f(x)`, tends to infinity.

   Thus a large expected count alone cannot guarantee a survivor in the chosen window.

### What was done about it (4 December 2026)

The earlier version of this file gave four pieces of advice under "What can be done". They
are carried out as follows.

* **Make the paper conditional.** Done, in Lean and in the paper. The two `sorry`s
  (`window_supply`, `hardy_littlewood_asymptotic`) are definitions now (`WindowSupply`,
  `HardyLittlewood`), and the theorems that depended on them have them as assumptions
  (`infinitelyMany_of_windowSupply`, `windowSupply_twin_iff`,
  `twin_prime_asymptotic_of_hardyLittlewood`, …). The paper states the Hypothesis in
  Section 9 and says in the abstract, in Sections 6, 8 and 9 and in the conclusion that it
  is not proved. Its title no longer begins with "Proof of".
* **Use a hypothesis that can be true.** Done, with a correction. The advice was to
  replace "ratio → 1" by "ratio → `(e^γ/2)^k`" or by "at least `c · A_{k,p_n}`". Both are
  in Lean (`WindowRatio`, `WindowLowerBound`). But the ratio for the *single* windows is
  too strong, already for single primes: it implies that the number of primes between
  `p_n²` and `p_{n+1}²` tends to infinity (`primes_between_squares_of_windowRatio`), so
  that Brocard's conjecture (at least four primes there) holds for all large `n`
  (`brocard_of_windowRatio`). Brocard's conjecture is open. Even one prime there for all
  large `n` (`prime_between_squares_of_windowRatio`) is open. It follows from Legendre's
  conjecture, but the Riemann hypothesis is not known to give it: where `p_n` and
  `p_{n+1}` are close, the window has length about `4·√x`, and the Riemann hypothesis
  gives a prime only in intervals of length about `√x · ln x`. The paper says
  "on average", and that is the right form: `AverageWindowRatio H c`, the ratio of the
  *sums* over the first `N` windows. It follows from the form for single windows
  (`averageWindowRatio_of_windowRatio`). The [transfer](transfer/WINDOWS.md)
  proves it for `k = 1` with `c = e^γ/2`, and proves equivalence to Hardy–Littlewood
  for admissible patterns at `c = (e^γ/2)^k` (see [below](#the-asymptotic-frequency)).
* **Prove what is within reach.**
  * *Longer windows:* done at the level of Legendre's sieve. For a window that is
    `(k+2)^n` times as long as the window of the paper, the ratio tends to 1 at every
    position (`longWindow_ratio_tendsto`). Such a window is still a vanishing part of the
    period (for twin primes it is shorter than the period from `p_n = 23` on, and its share
    tends to 0). The extension `early_interval_ratio` gives the same limit for any
    lengths `L → ∞` with `log p_n / log L → 0`. A large fixed power of `p_n` gives a
    bounded relative error in this argument. Convergence requires a growing exponent.
  * *Upper bounds.* The later theorem `window_upper` proves that every window in the
    paper contains at most a constant times `A_{k,p_n}` candidates. Its proof uses
    the recurrence in `classCount_succ`. The [transfer package](transfer/GAPS.md)
    now proves a logarithmic upper bound on the global twin count as a case of
    `ShortGaps.uniform_upper`. The convergence of the reciprocal sum in Brun's
    theorem remains outside this build.
  * *State of the art outside this 4.19 build.* The work of Zhang (2013), Maynard and Tao
    (2013) and Polymath8b (2014) led to the [50-tuple theorem](gaps/README.md).
    For every admissible pattern with at least 50 members, at least *two* members
    are prime at the same time infinitely often. [Chen's theorem](chen/README.md) gives infinitely
    many primes `p` such that `p + 2` has at most two prime factors. Requiring all members
    of a fixed admissible pattern to be prime infinitely often remains open for `k ≥ 2`.
* **A test for any new argument.** Two of the three tests are theorems now (`Tests.lean`).
  Before you trust an argument that the window contains candidate tuples, check that it
  1. fails for the symmetric countermodel (`arbitrarily_large_mean_with_empty_window`);
  2. does not predict "actual ≈ expected" with ratio 1 (point 3 above);
  3. does not also apply to the stretch `[2, p_{n+1} − w)` of `S_{p_n}`
     (`intervalCount_before_next_prime`), or to the long gaps of Rankin.

  The argument of Sections 8 and 9 of the paper, as it was until December 2026, fails all
  three.

Where the window of the paper lies, in one line:

| stretch of `S_{p_n}` | length | actual / expected |
| --- | --- | --- |
| `[2, p_{n+1} − w)` | about `p_n` | 0 for every `n` (proved: `ratio_before_next_prime`) |
| the window `[p_n², p_{n+1}²)` | `4·p_n + 4` or more | **the Hypothesis**; expected limit on average `(e^γ/2)^k` |
| any position | `(k+2)^n` times the window | → 1 (proved: `longWindow_ratio_tendsto`) |

## The asymptotic frequency

```lean
def HardyLittlewood (H : Finset ℕ) : Prop :=
  Tendsto (fun x : ℕ =>
    (tupleCount H x : ℝ) / (singularSeries H * x / Real.log x ^ H.card)) atTop (𝓝 1)
```

`singularSeries H` is the limit of `ρ_H / ρ_1^k`, the paper's `G_{p_n,1}^k / G_{p_n,k}`.

* **The constant exists and is positive**, for every admissible pattern
  (`singularPartial_tendsto`, `singularSeries_pos`). So the open statement is only about the
  count of prime tuples.
* **It gives infinitely many prime tuples** (`infinitelyMany_of_hardyLittlewood`).
* **For `k = 1`**, the constant is 1 (`singularSeries_single` for `{0}`).
  [`TupleTransfer.hardyLittlewood_singleton`](transfer/TupleTransfer/Reduction.lean)
  proves the asymptotic at every offset using `Multisets.progression_count`.
* **`k ≥ 2`** is open.
* **It is the Hypothesis of the paper with `c = (e^γ/2)^k`** for admissible patterns.
  [`hardyLittlewood_iff_averageWindowRatio`](transfer/TupleTransfer/WindowLaw.lean)
  proves both directions. By [Mertens' theorem](transfer/TupleTransfer/Product.lean) `ρ_H(p_n) ~ 𝔖(H) · (e^{−γ} / ln p_n)^k`. Added up over the windows up to
  `x = p_{n+1}²`, the expected numbers give `Σ A_{k,p_i} ~ (2e^{−γ})^k · 𝔖(H) · x / (ln x)^k`.
  So `π_k(x) / Σ A_{k,p_i} → c` says `π_k(x) ~ c · (2e^{−γ})^k · 𝔖(H) · x / (ln x)^k`,
  which is the conjecture exactly when `c = (e^γ/2)^k`.

Note that the paper derives the right *constants* but that the estimates (10) and (12),
read with ratio 1, give the wrong *frequency*: added up over all windows they are
`(2e^{−γ})^k` times the Hardy–Littlewood prediction (1.123 for primes, 1.261 for twin
primes; see the table above). The constants are right because in the ratio
`G_{p_n,1}^k / G_{p_n,k}` of equation (9) the factors `e^{−γ}` cancel. The frequency needs
the factor because the sieve heuristic at the level `√x` is not exact (Pólya, *Heuristic
reasoning in the theory of numbers*, 1959). The paper has this factor since December 2026.

## The eliminator mean was removed

Until December 2026 the paper had an equation (15) that said: the mean of `J_{p_n} / p_n`
over the first `n` primes tends to 1/2. The project had this statement as a third `sorry`:

```lean
theorem eliminator_mean_half :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, (J (prm i) (primorial (prm (i - 1))) : ℝ) / prm i) / n)
      atTop (𝓝 (1 / 2))
```

On 4 December 2026 it was removed from the project and from the paper, because the proof
does not need it. The equation that is now (15) in the paper was (16) until then.

* The paper used it to argue that the rows of the bitmatrix get equal numbers of
  eliminations. That is proved for *every* residue class and therefore for every possible
  value of `J` (`resCount_bound`, `rowElims_balance`). The "demon" paragraph of the paper
  is a theorem.
* As a statement of its own it is believable: the mean over the first 20 000 primes is
  0.5008 (`checks/eliminator_mean.py`). But it is an equidistribution statement about one
  number per prime (`−(p_{n−1}#)⁻¹ mod p_n`), with no family to average over. Problems of
  this kind (for example the distribution of `((p−1)/2)!` or of the Wilson quotients modulo
  `p`) are open, and "primes do not divide each other" does not give it.

## Corrections to the paper

Found while formalizing the revision of July 2026. All of them are checked in Lean or by
the scripts in `checks/`. All are applied in the revision of December 2026 (`.tex` and
PDF); each item says how.

1. **Equation (4)**, which was `p_n#_k = ∏_{i=π(k+1)}^{n} (p_i − k)`.
   * It holds only when the `k` offsets have `k` different residues modulo every prime in
     the product. In general the factor is `p − ν_p(H)`. Example: sexy primes `{0, 6}` in
     `S_5` have 6 candidate pairs, the formula gives 3 (`sexy_count_ne_paper`); with the
     pattern read literally as `1000001` there are 2 (`literal_sexy_count_ne_paper`).
   * The lower limit `π(k+1)` is wrong when `k` is prime: for `k = 3` the product starts
     with `p_2 − 3 = 0` (`paper_formula_three_eq_zero`), but `{0, 2, 6}` has 2 candidate
     triplets in `S_5` (`triplet_count`). The product must run over the primes larger
     than `k`, and the primes up to `k` must be counted separately.
   * *In the paper now:* the rule before the equation counts the different residues of
     the positions of the 1s; the general count `∏ (p_i − ν_i)` is given; the lower limit
     is `π(k)+1` in equations (4), (5), (6), (12), (13) and in the limits of Sections 5
     and 9; the candidate sexy primes are no longer counted by `p_n#_2` (their number is
     `2 · p_n#_2`).
2. **Equation (9)**: in the third line the factor `· 2` had to be `· 1/2`
   (`p_n#_2 / p_n# = (1/2) · ∏_{i=2}^{n} (p_i − 2)/p_i`). The next lines and the final
   product were right. *In the paper now:* `· 1/2`.
3. **Table 1** did not agree with the formula `R(c) = 1 + ((J·c) mod p_n)` of the same
   section. It agreed with `1 + ((J·(c − 2)) mod 11)` and one column missing (its entries
   added up to 47, not to `φ(210) = 48`). With the formula of the paper, the actual
   eliminations per row of `M_11` are `5, 4, 4, 5, 3, 6, 3, 5, 4, 4, 5` (`table_M11`), and
   the first row has 5 eliminations for every `J`, not 4. *In the paper now:* the table
   has the values of the formula (`checks/table1.py`); every column adds up to 48.
4. **Equation (15)** (it was equation (16)) had `n` on the right of a limit over `n`. The
   correct statement is "the ratio tends to 1" (`rowElims_ratio_tendsto`). *In the paper
   now:* the limit of the ratio, and the bound `2^{n−1}` on the difference
   (`rowElims_balance`).
5. **The mean of `J_p / p`** (it was equation (15)) was stated without proof and is not
   needed (see [above](#the-eliminator-mean-was-removed)). *In the paper now:* the equation
   and the comparison with dice are removed; the paragraph that followed says that it
   holds for every possible value of `J`.
6. **Equations (10) and (12)**: the sign `≈` hides a factor `(e^γ/2)^k` (see point 3
   [above](#why-the-argument-of-the-paper-does-not-prove-it)). *In the paper now:* a
   paragraph after equation (10) and a sentence after equation (12) give this factor.
7. **The final step** (Sections 6, 8, 9, abstract, conclusion) was presented as proved. It
   is not: the row balance of Section 8 is about rows of length `p_{n−1}#`, and the window
   is a very small part of the first row. *In the paper now:*
   * Section 9 is called "The k-Tuple Conjecture under a Hypothesis". It states the
     Hypothesis as a new equation (16), says what follows from it (infinitely many prime
     k-tuples for every `c > 0`; the frequency of Hardy and Littlewood for
     `c = (e^γ/2)^k`), and gives the three proved facts that show where the difficulty is
     (long regions, the empty region before `p_{n+1}`, the equivalence).
   * The sentences that said that symmetry and uniformity "prohibit" or "rule out" a
     sustained local phenomenon ahead of `p_n²`, and that this is "guaranteed by the fact
     that primes do not divide each other", are replaced: the rows are balanced, the region
     is much smaller than a row, and "we see no mechanism" is a reason to believe the
     Hypothesis, not a proof of it.
   * The abstract, the second paragraph of the introduction, the end of Section 6, the end
     of Section 8 and the conclusion say that the result is conditional.
   * The title was "Proof of the Hardy-Littlewood k-Tuple Conjecture in the Distribution of
     Numbers Coprime with the Primorial". "Proof of" is dropped, in the paper and on the
     web pages.
8. **"`A_{k,p_n}` increases with increasing `n`"** is not true as written: `A_{k,p_n}`
   depends on the gap `p_{n+1} − p_n` and goes up and down (for twin primes
   `5.14, 2.81, 5.93, 3.14, 6.56` at `p_n = 7, …, 19`; `checks/intervals.py`). What is
   proved is that it tends to infinity. *In the paper now:* "tends to infinity" in
   Sections 6 and 9, "increases on average" in the sentence before equation (10).

The **file names** of the paper follow the new title since 5 December 2026: the names of
the `.tex` and the `.pdf` began with `ProofOfThe…` and begin with `The…` now. The old web
address of the PDF redirects to the new one (`src/staticwebapp.config.json`).

Two misprints in the paragraph about prime quadruplets of Section 4 are corrected in the
same revision: "`2#_3 = 1` and `3#_3 = 1`" is now `#_4`, and "These 21 candidate prime
sextuplets" is now "quadruplets".

## Earlier Lean work

Two earlier Lean folders were removed from the repository on 4 December 2026. They are in
the git history: commit `64f4f61` is the last one that has them, in `src/primektuples/lean/`.

* `2026-08-08-gpt`: a sketch with 8 `sorry`s; it was not compiled.
* `2026-09-05-gpt6-astra-primorial-lean` (`PrimorialAudit.lean`): an audit with 0 `sorry`s;
  the open claims are definitions (its `LocalTupleSupply` is `WindowSupply` here). It
  models the sieve arithmetically and has the corrected count and the countermodel. Its
  Chinese-remainder proof is reused in `Counting.lean` and its countermodel in
  `Tests.lean`.
* This project: the bitstring operations of the paper themselves, all limits of Sections 5
  to 8, the bitmatrix, Legendre's sieve for tuples, and the equivalence that locates the
  gap.

## Build

The build output with Mathlib is about 6 GB, so build in a folder that is not synchronized
or deployed (not inside `src/`). Copy this folder there, then:

```
lake exe cache get
lake build
```

`lake build` prints no `declaration uses 'sorry'` warning and one line that starts with
`AUDIT:`. On this computer the toolchain is in WSL (Ubuntu): the build folder is
`~/primektuples-lean` and `~/sync-build.sh` copies the sources and builds.
