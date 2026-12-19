# Where Chen's sieve distinguishes the two kinds of pair

The [shifted proof of (28)](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main/ShiftedKeyInequality.lean#L801)
charges half a unit per middle prime divisor of the upper member.
This already distinguishes some semiprimes. It gives **exactly the same
full weight** to a prime and to a semiprime with both factors above the
cube root. The switched triple sum sees neither of these two cases.

The results below use the original sieve sets at the pinned revision.
All new Lean names are in `ChenPairs.Sieve`. There is no assumption
about parity equidistribution.

## A test on the actual neighbour

Fix an even gap $h>0$ and an integer scale $x$. Put $n=p+h$. The initial
set $S$ consists of primes $p\le x$ for which $n$ has no odd prime
divisor $\le x^{1/10}$. Discard the exceptional set $E$ from the
[source definition](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main/ShiftedKeyInequality.lean#L49).
The remaining **regular** primes satisfy $p\ne 2$, $p>x^{0.9}$,
$n\le x$ and $n$ squarefree. Their neighbours are odd.

Let $k$ count distinct prime divisors of $n$ in
$(x^{1/10},x^{1/3}]$. Call these marks. Test separately for a prime $q$
with

$$
q\mid n,\qquad x^{1/3}<q,\qquad q^2\le n.
$$

[Marks.lean](ChenPairs/Marks.lean) and [Switch.lean](ChenPairs/Switch.lean)
give the following partition. The weights shown are after the middle
sum, before charging any triple witnesses.

| Marks | Larger divisor test | Upper member | Count | Weight |
|---:|:---:|---|:---:|---:|
| 0 | No | Prime | $T$ | 1 |
| 0 | Yes | Two distinct primes above $x^{1/3}$ | $B$ | 1 |
| 1 | No | Two distinct primes, smaller one in the middle range | $L$ | $1/2$ |
| 1 | Yes | Three primes, exactly one in the middle range | $J$ | $1/2$ |
| $\ge 2$ | Either | At least three primes | | $1-k/2\le 0$ |

Here $T$ counts only regular prime pairs. The project's
`tupleCount {0,h} x` also includes prime pairs omitted by the cutoffs.

To see why the test works, two factors at most $x^{1/3}$ have product at
most $x^{2/3}<p$. On a semiprime, only the smaller factor can be a mark.
An unmarked regular composite must have two factors by
[Chen's classification](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main/ShiftedKeyInequality.lean#L118).
If there is just one mark $a$ and $n/a$ is composite, its least prime
factor is different from $a$ by squarefreeness. It must exceed $x^{1/3}$
and its square is at most $n/a$. This proves the other positive test.

The switched sum $\Omega$ counts ordered witnesses $(a,b,c)$ with
$a$ a mark, $b>x^{1/3}$, $ab^2\le x$, $abc\le x$, and $abc-h$ positive
with no prime divisor $\le x^{1/4}$. It can count the same product more
than once. It can also count lower coordinates that are composite.
`triples_eq` proves that projecting to distinct $abc-h$ and retaining
only regular one-mark coordinates gives **exactly** $J$. In particular
$J\le\Omega$. The proof uses the actual switched witnesses in Chen's
formalization.

## The exact accounting

Write $S,E$ also for the set sizes, and $M$ for the sum of the middle
counts in Lemma 9. Counting by the prime $p$ gives $M=\sum_{p\in S}k(p)$.
Define the nonnegative corrections

$$
F=\sum_{p\in E}k(p)+\sum_{p\in S\setminus E}\max(k(p)-2,0),
\qquad D=F+\Omega-J.
$$

[Accounting.lean](ChenPairs/Accounting.lean) proves both identities
at every scale, before any estimates.

$$
\begin{aligned}
T+B+(L+J)/2 &= S-M/2-E+F/2,\\
T+B+L/2 &= S-M/2-\Omega/2-E+D/2.
\end{aligned}
$$

The first line recovers the charge for third and later marks. The second keeps the overcount from the switch. Treating every
semiprime as a full success in the final count also drops $L/2$.

## Unconditional bounds

Let $A=C_h x/\log^2 x$, with $\mathfrak S(\{0,h\})=2C_h$ as proved in
[Normalization.lean](ChenPairs/Normalization.lean). [Scales.lean](ChenPairs/Scales.lean)
uses the [continuous profile bound](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/CountProfileBounds.lean#L33)
with the proved Bombieri–Vinogradov theorem. Equation (27) and the
profile give

$$
(8-10^{-6})\bigl(\tfrac12\log 2-0.0164725\bigr)>2.640808.
$$

Thus $S-M/2\ge 2.640808 A$ eventually. The exceptional set costs at
most $0.000003 A$ eventually. [Shifted Lemma 8](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main/ShiftedLemma8.lean#L74)
bounds $\Omega$ by $3.9404 A$ on large even scales. At an odd $x>1024$,
the next even integer cannot equal the third, fourth or tenth power
of a prime. All the old witnesses still qualify at $x+1$. Comparing
the logarithmic scales gives $\Omega\le 3.94041 A$ for every sufficiently
large integer $x$.

Consequently [Weighted.lean](ChenPairs/Weighted.lean) proves

$$
\begin{aligned}
T+B+(L+J)/2 &\ge 2.640805 A+F/2,\\
T+B+L/2 &\ge 0.6706 A+D/2.
\end{aligned}
$$

In particular `starts_lower` strengthens the earlier squarefree count
at offsets $\{0,h\}$ to

$$
\#\mathrm{starts}(0,h,x)\ \ge\
0.3353\,\mathfrak S(\{0,h\})\,x/\log^2 x+(D+L)/2.
$$

The numerical refinement uses slack in the verified estimates. The
additional terms are arithmetic counts. No lower bound of main-term
size for $D$ or $L$ is assumed.

## What remains indistinguishable

`full_weight_iff` proves that the two classes $T$ and $B$ together
are precisely the regular primes with empty mark set and no switched
witness. A weight depending only on those two observations assigns
the same number to both. Even the individual middle divisibility tests
coincide. Reassigning all $T$ mass to $B$ preserves both displayed
identities and both lower bounds when viewed as constraints on counts.
This is a test of the information in those constraints. It does not
assert that such a reassignment is possible for the integers.

[Progressions.lean](ChenPairs/Progressions.lean) isolates what would
distinguish them. Let $U$ be the unmarked regular primes. Then

$$
|U|=T+B,\qquad
B=\sum_{\substack{x^{1/3}<q\le\sqrt x\\q\ \mathrm{prime}}}
\#\{p\in U:p\equiv-h\pmod q,\ p+h\ge q^2\}.
$$

These progression slices are disjoint. The smaller factor of a
semiprime is the unique qualifying $q$. There is no test of the
primality of the quotient in the sum. `eventual_cover_of_finite_pairs`
shows that if the prime pairs are finite, these slices must eventually
cover $U$ exactly. Independently, `semiprimes_of_finite_pairs` shows
that $B+L/2$ would have to meet the second lower bound alone.

The unresolved comparison is between the size of the **same** sifted
set $U$ and its coverage by the larger moduli. Bounding these
progression counts without the no-mark condition, or replacing
$q^2\le p+h$ by $q^2\le x$, discards information. The exact split does
not prove a positive lower bound for $T$.

At gap two the [quotient sieve](COVERAGE.md) uses these same exclusions
to prove that the quotient is prime, then bounds each progression
uniformly. The contribution from any band shrinking to exponent $1/2$
is negligible on the scale $A$. The inner progressions can still
account for all of $U$ in the resulting inequalities.

## Finite checks

Run `python -B checks/chen_marks.py` from the parent Lean directory.
The [script](../checks/chen_marks.py) enumerates the switched witnesses
and the larger-modulus progressions independently of the factor-count
classification. Its default scales include both sides of $3^{10}$.
For $h=2$ it gives

| $x$ | $T$ | $B$ | $L$ | $J$ | $\Omega$ | $F$ | $D$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 737 | 437 | 883 | 155 | 825 | 2,184 | 2,854 |
| 1,000,000 | 5,573 | 3,396 | 7,754 | 1,875 | 7,692 | 19,248 | 25,065 |

At $x=100000$, both $31721+2=31723$ and $31751+2=113\cdot281$
are unmarked with no switched witness. The new divisor test finds
$113$ only in the second case. Both $113$ and $281$ are below $\sqrt x$,
so using the global square root alone would count this semiprime twice.
Across the full sample that shortcut gives 60 extra hits. In contrast,
$32381+2=13\cdot47\cdot53$ contributes twice to $\Omega$ and only once
to $J$. These finite tests check endpoints and multiplicities only.
