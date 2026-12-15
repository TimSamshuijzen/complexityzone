# Empty groups and the old score

For the fixed gap two and width $\lceil\log X\rceil$, write $Z$ for
the weight of **all** marks in groups containing no possible companion.
Let $S_0=C_{\rm loc}-H$ be the [old score](ORDERED_TRIALS.md).
Write $K$ for the **sum** of the local binary weights, $M$ for the
total mark weight, $N$ for the number of eligible prime pairs, and
$\mathcal N=\mathfrak S X/\log^2 X$ with the usual twin singular series.

The following are upper bounds for the losses at growing cutoffs.

$$
\begin{aligned}
 \limsup (M-Z)/\mathcal N &<12.758,\\
 \limsup (K-S_0-Z)/\mathcal N &<5.927,\\
 \limsup (3N-S_0-Z)/\mathcal N &<18.685,\\
 \limsup (3N-S_0)/\mathcal N &<46.986.
\end{aligned}
$$

There is a sharper **joint** estimate with observed short counts.
The score $Y$ constructed in Section 4 satisfies

$$
 \boxed{S_0+Z\le Y\le3N,\qquad 3N-Y=O(X/\log^3 X).}
$$

At $x=10^9$ the lower estimate for $Z$ from Section 3 is **4,010,063**.
The actual empty groups carry **5,770,578**. The old score is
$-200123$. With the additional corrections in $Y$ the lower bound is
**3,002,194 eligible prime pairs**.

These are relative and signed estimates. The first bound on its own
can be weaker than $Z\ge0$. There is no proof here of a positive
constant lower bound for $Z/\mathcal N$ or of positivity of $Y$ at
unbounded cutoffs. The latter would suffice for infinitely many twins.

## 1. What is lost in grouping?

Use the [two counts](COMPANION_COUNTS.md#2-a-filter-specifically-for-the-marks)
on the same sample throughout. Set $X=x+2$, $L=\log X$ and
$v=\lfloor X^{1/5}\rfloor+1$. Both $n,n+2$ are squarefree, at least
two, at most $X$, and all their prime factors are at least $v$.
Use both orientations $(m,t)$. A trial prime on a member is a prime
divisor no larger than its square root. A row is indexed by a smaller
divisor $1<b<\sqrt t$. Group by orientation, $b$ and
$\lfloor(t/b)/D\rfloor$ with $D$ a positive integer.

On a prime key $b$, let $W_i$ count trials $a$ on $m$ with
$bX<at$ and $ab^2>X$. Let $T_i=1$ if two trials $p<q$ on $t$ have
$t/(pq)=b$ and $p<b$. Otherwise $T_i=0$. On a composite key set
both to zero. Use subscripts $C$ for sums and $N_C$ for population.
Then

$$
 M=3\sum_i W_i,\qquad Z=3\sum_{T_C=0}W_C,\qquad
 Z_*=3\sum_i W_i(1-T_i).
$$

The row join in $Z_*$ is a diagnostic. In a mark we have $a>b$,
so $a^3>X$. Three such primes would have product greater than $X$.
Thus **$W_i\le2$**. Also $b>X^{1/4}$ since $a\le\sqrt X$.
On a group with $T_C>0$, at most $2T_C$ marks can have a companion
and at most $2(N_C-T_C)$ can lack one. Write $\lambda=Z_*-Z$.
With $[z]_+=\max(0,z)$ this gives

$$
 \lambda^-:=3\sum_{T_C>0}[W_C-2T_C]_+
 \ \le\ \lambda\ \le\
 \lambda^+:=3\sum_{T_C>0}\min(W_C,2(N_C-T_C))
 \ \le\ 6\sum_C T_C(N_C-T_C)\ \le\ 6\mathcal C_D. \tag{1}
$$

Here $\mathcal C_D=\sum_C\binom{N_C}{2}$. The middle sum counts
only pairs of different companion status. It vanishes on a group
consisting entirely of witnesses, however large the group.
For $L\le D\le L^3$ the [four-residue
sieve](COMPANION_COUNTS.md#5-counting-collisions-at-the-fixed-gap)
gives $\mathcal C_D\ll XD/L^4$.

## 2. Exactly what remains of the old cost

Use $P,S,D_3,B,F$ for prime, semiprime, unbalanced triple, balanced
triple and four-prime types. The subscript distinguishes $D_3$ from
the width. Their trial counts are respectively $0,1,2,3,4$.
Every prime of an $F$ member is below $X^{2/5}$ and every pair
exceeds $X^{2/5}$. Write $U$ for the number of ordered long pairs,
counting a trial $a$ on $m$ and trials $p<q$ on $t$ with $apq>X$
with weight two. Recall $C_{\rm loc}=K+U$ and $H=M+R+J$.
Here $R$ denotes [recovery](ORDERED_TRIALS.md#2-a-short-upper-bound-for-the-whole-long-term)
and $J$ charges two for each composite smaller divisor $b$ with
$bX<at$.

Split $U=U_B+U_F$ according as the complement $t/(pq)$ is prime
or composite. Split $R=R_B+R_F$ according as the remainder $e$
in a recovery term is prime or composite. Let $J_D$ be the charge
on composite keys with no pair of trials leaving that key. Then

$$
 \boxed{U_B=M-Z_*+R_B,\qquad U_F=J-J_D.} \tag{2}
$$

For the first identity fix $a$. A prime complement forces a balanced
triple $t=cde$ with $c<d<e<cd$. Only $d,e$ have a companion.
Put $h(f)=\mathbf1_{fX<at}$ and
$w(f)=3h(f)\mathbf1_{af^2>X}$.

* If $acd>X$, all three pairs are long, $w(d)=w(e)=3$, and there
  is no recovery. Any mark on $c$ is in $Z_*$.
* If $acd\le X$, then $h(e)=0$. Recovery is
  $[2h(c)+2h(d)-w(d)]_+$. The argument of the positive part is
  nonnegative, since $w(d)>0$ implies $h(c)=h(d)=1$. Adding back
  $w(d)$ gives exactly the ordered long count.
* In the absence of a long pair with prime complement, any retained
  mark at $b$ would supply such a pair since $bX<at$.
  Any positive recovery with prime $e$ would give $cX<at$,
  making $d,e$ such a pair as well.

For the second identity, a composite key $b$ is a product of two
primes. On $F$ the complementary two primes are trials, and the
order test is equivalent to their pair being long. On $D_3$ the
complement is a single large prime. No other type has such a smaller
composite divisor. Finally $R_F$ can only occur on $F$ because
$c,d$ are distinct trials and the remainder is composite.

Writing $V=J_D+R_F$, (2) gives the cancellation

$$
 \boxed{H=U+Z_*+V,\qquad S_0=K-Z_*-V,\qquad
             S_0+Z=K-V-\lambda.} \tag{3}
$$

This also explains why combining two separate worst-case estimates
for $Z$ and $S_0$ loses information. The entire row-level mark
weight $Z_*$ disappears from their sum.

## 3. An aggregate lower bound without the row join

For a left column $0\le w_i\le h$ and a right bit $g_i$ on a group
of size $n$, put $A=\sum w_i$, $G=\sum g_i$. Use the interval

$$
 [A-h(n-G)]_+ \ \le\ \sum w_i g_i\ \le\ \min(A,hG). \tag{4}
$$

Its length is at most $hG(n-G)$, since it is exact at $G=0,n$
and otherwise the upper bound is at most $hG$. Sum the endpoints
over groups to obtain the superscripts $-,+$ below.

* For $U_B$ use the [direct columns](COMPANION_COUNTS.md#1-two-separate-counts)
  **only on prime keys**. The left column counts $a$ with $bX<at$.
  The right bit asks whether $b$ is left by a pair of trials, with
  no order condition on $b$ relative to the pair. Use $h=4$ and
  double both endpoints. On composite keys the same prescription
  gives $U_F^\pm$ and hence $J_D^\pm=J-U_F^\mp$.
* For $R_F$, assign each recovery summand to the row $b=c$,
  the first of its two trials $c<d$. The left column sums the
  original recovery terms there. It only uses $acd\le X$ and
  size comparisons on $e=t/(cd)$. The right bit asks whether
  $t$ has four trials. Use $h=48$. Indeed there are at most
  four choices of $a$, at most three choices of $d$ per key
  and at most four units per term.

The two estimates are built from separate sums. In particular there
is no test of the primality of the recovery remainder in the left
column. From (1) and (2),

$$
 \boxed{M+R-U_B^+-R_F^+-\lambda^+\ \le\ Z\
      \le M+R-U_B^--R_F^--\lambda^-.} \tag{5}
$$

The lower endpoint uses $M$ over the entire sample and the penalty
on **occupied** groups. It does not sum the marks on empty groups.
The interval has length at most $(8+48+6)\mathcal C_D$. In particular
it determines the empty weight up to $O(X/L^3)$ at logarithmic
width. One can replace $\lambda^+$ by the mixed collision bound
in (1) to remove even the occupied-group mark totals.

For the old score the simultaneous bounds are

$$
 C_{\rm loc}-U_B^+-J-R_F^+-\lambda^+
 \ \le\ S_0+Z\ \le\
 C_{\rm loc}-U_B^--J-R_F^--\lambda^- . \tag{6}
$$

Equivalently, subtract $Z$ from both sides to bracket $S_0$.
This uses the exact cancellation $U_F+J_D=J$ before taking bounds.

## 4. Recover the negative cells too

The loss $E=3N-K$ from the [five-type
table](ORDERED_TRIALS.md#1-the-local-binary-weight) has a useful
factorization. Write $s(m)$ for the number of splits
$m=pqr$ with $p<q<r<pq$ and $p,q$ trial primes, allowing $r$
composite. Write $f(m)=\mathbf1_F(m)$ and
$\pi(m)=\mathbf1_P(m)$. In type order $P,S,D_3,B,F$ the values
of $s$ are $0,0,0,1,3$. On $F$ each of the three complementary
pairings contributes its larger pair as $pq$.

Over **both** orientations the exact identity is

$$
 E=\sum_{(m,t)}\left(
 2(\pi(m)+s(m))\mathbf1_{D_3}(t)
 +6s(m)\mathbf1_B(t)
 +18f(m)\mathbf1_F(t)\right). \tag{7}
$$

For example $B,B$ contributes six in each orientation, $F,B$
contributes eighteen in one orientation, and $F,F$ contributes
eighteen twice. A semiprime on either side gives zero. The
[Lean proof](BitstringSieve/EmptyGroups.lean) checks every cell.

### How to use short products in (7)

Use the existing prime keys $b$ on $t$. The right bit for each
term asks whether $b$ is the **smallest** trial on $t$ and $t$ has
the specified type. This is decided on $t$ alone. The key is unique.
For $B$ it satisfies $b^3\le X$. For $F$ it satisfies $b^4\le X$,
and for $D_3$ we have $b^2<\sqrt t$ since the product of the
two smallest primes is below $\sqrt t$.

In the left pass, process **every** prime key within the corresponding
size bound, without testing minimality or the type of $t$.

1. For $b^3\le X$, each split counted by $s(m)$ has $pq<r^2$,
   hence $(pq)^3<m^2$. The test $bpq\le X$ is short.
2. For $b^4\le X$, count triples of primes $p<q<r$ dividing $m$
   with $r<m/(pqr)$. This gives $f(m)$ exactly. There are at most
   four prime factors and only the three smallest can contribute.
   As $pqr<(m/(pqr))^3$, we get $(pqr)^4<m^3$ and $bpqr\le X$.
3. For the $D_3$ column, let $i$ be the trial count on $m$ and
   $A$ the number of smaller nontrivial divisors. Use the identity
   $\pi(m)=1-i+(A-i)+2s(m)-6f(m)$, checked by the five types.
   The term $A-i$ counts smaller pairs on $m$ and its products
   with $b$ are short. This avoids any joint primality test on $m$
   and the indicated type on $t$.

Outside the size bounds set the left column to zero. Apply (4) with
caps $3,3,1$ to the three respective left columns $\pi+s,s,f$,
then apply the coefficients $2,6,18$. This gives
$E^-\le E\le E^+$ with $E^+-E^-\le42\mathcal C_D$.

### A two-sided approximation

Define $V^\pm=J_D^\pm+R_F^\pm$ and

$$
 Y=S_0+Z+\lambda^-+V^-+E^- .
$$

Equation (3) gives an explicit error decomposition,

$$
 0\le 3N-Y=(\lambda-\lambda^-)+(V-V^-)+(E-E^-)
 \le(6+8+48+42)\mathcal C_D. \tag{8}
$$

In fact $Z+\lambda^-=3\sum_C[W_C-2T_C]_+$. The first two
corrections in $Y$ thus replace the previous capacity four by two.
One can also use the direct interval without $Z$,

$$
 C_{\rm loc}-U^++E^- \le 3N\le C_{\rm loc}-U^-+E^+ .
$$

This interval has width at most $50\mathcal C_D$. At $D=\lceil L\rceil$
both approaches have error $O(X/L^3)$. For example, a positive
limsup of $Y/\mathcal N$ is equivalent to a positive limsup of
$N/\mathcal N$. This is a main-scale equivalence only. Isolated
twins could be smaller than the error.

The restriction on products applies to individual additional divisor
tests after eligibility. The minimum, positive part and decision that
a group is empty are nonlinear operations on totals. As groups become
sparse, their totals can encode almost the entire row-level information.
An estimate for a linear sum over one column is insufficient to evaluate
these operations. At width one they recover the exact answer, which
illustrates the limitation.

## 5. Estimates without localized sums

There are bounds for $Z$ and $S_0$ using only coarse counts.
In this section $D_3,B,F$ also denote counts of member occurrences
of the indicated type, including both orientations. Let $S_h$ count
semiprime members whose trial exceeds $X^{1/4}$.

### Pointwise budgets

First,

$$
 \boxed{Z\ge M-6B-\lambda^+,\qquad
       K-2D_3-48F-\lambda^+\le S_0+Z\le K.} \tag{9}
$$

Only $B$ can have a companion. The opposite member can supply at most
one trial above $X^{1/3}$ unless it too is $B$. Indeed an unbalanced
triple has both trials below $X^{3/10}$, and two such large primes
on $F$ together with the other two would exceed $X$. With a single
supplying trial there are at most two retained marks. On $B,B$ a
supplying prime must be one of the two largest. The $2$ by $2$
comparisons between these largest trials give at most four marks
across both directions because the supplying prime must be strictly
larger. This proves $M-Z_*\le6B$.

For $J_D$ the small composite key exceeds $X^{2/5}$. At most one
trial can exceed that on the opposite member, since two such trials
with a third prime would have product above $X$ and a semiprime
has only one trial. Thus $J_D\le 2D_3$. There are three possible
recovery splits on $F$, each costing at most four per trial, so
$R_F\le48F$. This proves (9).

We also have

$$
 \begin{aligned}
 E+V &\le 2D_3+6B+48F,\\
 3N-S_0=E+V+Z_* &\le \tfrac32 S_h+\tfrac72 D_3+12B+63F. \tag{10}
 \end{aligned}
$$

Here is a verification. For $F,F$ the combined recovery is at most
48. For one member, give each prime the number of its occurrences
in the larger pairs of the three complementary pairings. These four
degrees sum to six and are nondecreasing in the prime. Replacing a
prime by a larger one in a pair of product above the square root
preserves the inequality. A recovery contribution is at most twice
the number of successful comparisons with the pair's endpoints.
The number of opposite trials larger than a given prime is
nonincreasing as the prime increases. Hence the degree-weighted
sum of those counts is bounded by $6/4$ times their unweighted
sum, by the reversed Chebyshev sum inequality. Across both directions
at most 16 comparisons succeed. This gives $2(6/4)16=48$.

For every other cell use $R_F\le12i$ when the opposite member has
$i$ trials. A $D_3$ member can incur $J_D$ only opposite $S$ or $B$.
For $Z_*$ a mark on $B$ can only target the smallest prime.
The number of possible targets on $D_3$ is at most one since
its trials have product below $\sqrt X$. On $F$ it is at most three,
since each target exceeds $X^{1/4}$. The supplying trial counts are
bounded by $0,1,0,2,1$ respectively. On $S,S$ only one direction
can succeed. All cells involving $P$ have no marks, as do cells
involving a semiprime outside $S_h$. Such a semiprime also cannot
cause a $J_D$ charge, but can cause recovery opposite $F$.

| Cell | Upper bound on $E+V$ | Upper bound on $Z_*$ |
|---|---:|---:|
| $P,D_3$ | 2 | 0 |
| $S,S$ | 0 | 3 |
| $S,D_3$ | 2 | 3 |
| $S,B$ | 0 | 9 |
| $S,F$ | 12 | 12 |
| $D_3,D_3$ | 0 | 0 |
| $D_3,B$ | 4 | 6 |
| $D_3,F$ | 30 | 3 |
| $B,B$ | 12 | 12 |
| $B,F$ | 54 | 21 |
| $F,F$ | 84 | 18 |

Omitted cells have both bounds zero. Summing the per-member
allowances in (10) covers each entry, using the zero restrictions
just given for small semiprimes.

### Numerical constants at gap two

Use $\mathfrak S=2\prod_{p>2}(1-1/(p-1)^2)$. With $J_B,J_F$
as in [the split integrals](ORDERED_TRIALS.md#4-absolute-estimates-at-growing-cutoffs)
set

$$
 J_D^{(0)}=\int_{2/5}^{1/2}\frac{\log(5z-1)}{z(1-z)}\,dz .
$$

This denotes unsieved mass, distinct from the charge $J_D$.
For $c<d$ and $t=cde$ of type $D_3$, fix
$z=\log(cd)/L$. The reciprocal-prime integral in the smaller prime is
$\int_{1/5}^{z/2} dr/(r(z-r))=\log(5z-1)/z$. Counting the remaining
prime above $cd$ gives the factor $1/(1-z)$ in the limit. To justify
the boundary, remove a fixed strip $1/2-\delta<z<1/2$ at cost
$O(\delta X/L)+o(X/L)$ by the unrestricted prime sum. Outside the
strip, deleting $e\le cd$ costs $O(X^{1-2\delta})$ by summing $cd$
over the possible products. Send $\delta$ to zero.

For $D_3,B,F$, respectively, the upper bounds for the limsup of the
member counts divided by $\mathcal N$ are

$$
 \frac{20}3 J_D^{(0)},\qquad \frac{20}3 J_B,\qquad \frac{20}3 J_F .
$$

For the additional $D_3$ case, use the outer boxes of the
[short-factor argument](HIT_SPLITS.md#2-why-the-short-factor-matters)
with $e$ prime and $e>cd$. Still $X^{1/5}<c<X^{1/3}$,
the coefficient on $de$ is bounded, and the same two independent
sequences satisfy its distribution hypotheses. The restriction
$e>cd$ only changes the boxes. This uses
[Pascadi, Propositions 4.4 and 5.2](https://arxiv.org/pdf/2505.00653v2#page=20),
including the sieve weight separation in Sections 3–4 of that note.
The upper coefficient is $10/3$ per orientation.

For $S_h$ the unsieved mass is
$\int_{1/4}^{1/2}dr/(r(1-r))=\log 3$. The
[mean absolute error proof](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior)
applies directly to two primes. In that proof take the first
coefficient to be the indicator of the smaller prime instead of
the convolution of two primes, and the second to be the indicator
of the larger prime. Discard products below $X/L^{20}$ and work in
outer boxes. Both variable lengths are at least $X^{1/5}$ and
at most $O(X^{4/5})$. The same small-conductor prime sum and
large-sieve inequality give level $X^{1/2-\xi}$ for each fixed
$\xi>0$. The [linear sieve calculation](ABSENT_DIVISORS.md#3-supply-of-eligible-splits)
as $\xi\downarrow0$ gives the coefficient four per orientation.
Thus $\limsup S_h/\mathcal N\le8\log 3$.

Combining positive coefficients in (9)–(10), using $\lambda^+=o(\mathcal N)$
at logarithmic width, gives the four upper constants in the introduction.
In order, their expressions are

$$
\begin{gathered}
 40J_B,\qquad
 \tfrac{20}3(2J_D^{(0)}+48J_F),\qquad
 \tfrac{20}3(2J_D^{(0)}+6J_B+48J_F),\\
 12\log 3+\tfrac{20}3(\tfrac72 J_D^{(0)}+12J_B+63J_F).
\end{gathered}
$$

The [rational check](checks/test_empty_groups.py) uses 8,000 cells
per integration interval. For the new integral it takes the numerator
at the right endpoint and denominator at the left endpoint.
The other integrals reuse the earlier outward bounds.

## 6. Full-window comparison

Use $D=\lceil L\rceil$ and take the ceiling of $Y/3$.

| $x$ | $S_0$ | Lower endpoint of (5) | $Z$ | $Y$ | Lower bound on $N$ |
|---:|---:|---:|---:|---:|---:|
| $10^4$ | 449 | 66 | 120 | 591 | 197 |
| $10^5$ | 2,066 | 650 | 1,011 | 3,453 | 1,151 |
| $10^6$ | 9,048 | 6,455 | 9,279 | 22,738 | 7,580 |
| $10^7$ | 48,402 | 47,380 | 74,913 | 158,887 | 52,963 |
| $10^8$ | 60,456 | 427,938 | 670,470 | 1,144,181 | 381,394 |
| $2\cdot10^8$ | 150,182 | 757,452 | 1,248,294 | 2,093,200 | 697,734 |
| $5\cdot10^8$ | 31,025 | 2,014,580 | 3,000,228 | 4,807,294 | 1,602,432 |
| $10^9$ | −200,123 | 4,010,063 | 5,770,578 | 9,006,580 | 3,002,194 |

At $10^9$ the diagnostic $Z_*=6312411$ exceeds $Z$ by 541,833.
We have $J_D=47690$, $R_F=503031$ and $K=6663009$. Thus
$K-47690-503031-541833=5570455=S_0+Z$. The earlier filtered score
was just three higher. The further terms $\lambda^-,J_D^-,R_F^-,E^-$
are $5685,43974,393056,2993410$ respectively. The verification count
is $N=3424499$. The largest remaining difference in (8) comes from
the bound on $E$, followed by the loss on occupied groups.

## 7. Verification and open question

[EmptyGroups.lean](BitstringSieve/EmptyGroups.lean) proves the
two-mark limit, the group estimate using mixed collisions,
the exact triangle and cost identities, the joint estimate for
the old score, and the five-type credit identity. The theorem
`short_certificate` accepts an upper estimate for the residual.
The theorem `restored` accepts a lower estimate for the negative
cells. The lemma `margins` proves (4) and its error bound. The
specific implementations of the auxiliary columns, the splitting
of the residual by factor type, the numerical constants and
the asymptotic deductions are mathematical arguments outside Lean.

The [C++ scan](checks/companion_counts.cpp) extends the
[earlier data](checks/companion_counts.csv). The appended fields
`empty` and `unnecessary` give $Z,Z_*$. Fields `unmatched` and
`false_recovery` give $J_D,R_F$. The mixed collision count in (1)
is `mixed_pairs`. The prefixes `blocked`, `prime`, `recovery`,
`unmatched` and `credit` identify estimates for $\lambda,U_B,R_F,J_D,E$.
Here `blocked_cap` means $\lambda^+$. The lower endpoint of (5)
is `gain_floor` and `restored` is $Y$. Direct row joins and the
prime-pair count are diagnostics only.

Run `lake build` in the Lean directory. From `checks` run

```sh
g++ -std=c++17 -O3 -Wall -Wextra companion_counts.cpp -o companion_counts
./companion_counts > companion_counts.csv
python3 -B test_companion_counts.py
python3 -B test_empty_groups.py
```

The Python checks cover all 64 records and independently enumerate
through $10^6$. One useful next target is a **lower estimate for
the two separate column totals after averaging over groups**, with
a quantitative bound on the loss from taking their minimum. For
example, in the $B$ term of (7) the certified contribution is
$6\sum_C[s_C-3(N_C-B_C)]_+$, where $B_C$ counts right gates
and $s_C$ counts the left splits on the allowed keys. Even accurate
global estimates of $\sum s_C$ and $\sum B_C$ would leave the
distribution of this positive part unresolved.
