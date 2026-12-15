# Shared credit from two least-factor counts

For $x\ge243$, the [shared payment](SHARING.md) can be bounded without
counting starts on which **both** members have three hits. Two weighted
counts on each member suffice. At $10^{10}$ they recover $99.74461\%$
of the full payment. If the joint six-hit count is also available,
the same data recover $99.92287\%$. These percentages describe one
finite computation. The inequalities below hold independently of it.

## Population and convention

Use $u=\lfloor x^{1/5}\rfloor$, $v=u+1$, $y=\lfloor\sqrt{x}\rfloor$.
The $R$ initial starts are the integers $0\le n\le x$ such that
$n(n+2)$ is coprime to $u\#$. For distinct primes $u<p,q\le y$ with
$pq>x^{9/10}$ take the **oriented** subset

$$
 A_{pq}=\{n\text{ among these starts}:p\mid n,\ q\mid n+2\}.
$$

Write $s=|A_{pq}|$. The two orientations $A_{pq},A_{qp}$ are disjoint.
For an oriented statistic $g_{pq}$ use the [ordered sum](TupleTransfer/AggregateMargins.lean)

$$
 \mathcal A(g)=\sum_{(p,q)}(g_{pq}+g_{qp})=2\sum_{(p,q)} g_{pq},
$$

where each sum ranges over **ordered** pairs as above. This agrees with
the old convention of counting both assignments inside each ordered
mixed cell. Thus $M=\mathcal A(s)$. A start can occur for more than
one pair. Let $N_t$ count occurrences with $t$ distinct trial divisors
of $n(n+2)$, and $C$ denote their full shared payment.

## Which first deletions to count

Fix one side, with $p\mid m$ and $m=n$. For the other side use $q$
and $m=n+2$. Write $r=P^-(m)$ for the least prime divisor. Both tail
primes exceed $x^{2/5}$, so $v\le r\le p\le y$. The number $a$ of
**distinct** trial primes dividing $m$ lies between one and three.
The useful tests are

$$
\begin{aligned}
 W_p(m)&=[m=p\ \lor\ m=p^2\ \lor\ m>py],\\
 [a=3]&=[pr^2<m],\\
 [a=1]&=W_p(m)-[W_p(m)=1\ \land\ pr^2\le m].
\end{aligned}
$$

The distinction between $<$ and $\le$ handles $m=pr^2$.
For example at $x=10^5$ take $n=16577=137\cdot11^2$ and
$n+2=16579=281\cdot59$. The left member has two trial divisors.
By contrast, at $n=22199=281\cdot79$ the right member $22201=149^2$
has one. Both examples satisfy the tail condition.

Here is why the tests work, including the endpoint $x+2$.

1. [The strict product bounds](TupleTransfer/TailPowers.lean) give
   $x+2<\min(p^2v,pv^3)$. Indeed $p^5>x^2$, $x\le v^5$ and $p\ne v^2$.
   For $p>v^2$, $pv^3\ge v^5+v^3$. For $p<v^2$,
   $(p^2v)^2\ge p^5+p^4$, so $x<p^2v$. Hence
   $4(x+1)\le4p^2v\le p^4$ and $(x+2)^2<p^5+p^4$.
   Four distinct trial divisors would require at least $pv^3$.
2. With three hits the two factors other than $p$ are distinct
   and at least $r$, so their product exceeds $r^2$. Conversely
   $pr^2<m<p^2r$ forces $r<p$ and $m=prb$ with $r<b<p$.
   Since $m<pr^3$, we have $b<r^2$. Every prime factor of $b$
   is at least $r$, hence $b$ is prime.
3. With one hit $r=p$, so $m<p^2r=pr^2$. Whenever $m<pr^2$,
   the cofactor $m/p$ is one or a prime. It adds no trial divisor
   precisely when it is one, equals $p$, or exceeds $y$.

The [cofactor argument](TupleTransfer/FactorMarks.lean) and
[trial-index equivalences](TupleTransfer/MarkCriterion.lean) are proved
in Lean, including the one-hit and three-hit tests.

## Weighted recurrence on the incomplete set

The [ZetaSieve recurrence](../../../riemannzetasieve/lean/ZetaSieve/Recurrence.lean)
splits a sum over copies of a wheel into the next wheel and a sum over
deleted multiples. Its transfer here keeps the finite endpoint, the other
member's restrictions and any weight on the original start. For $h=0,2$
let

$$
 B_k(A,h)=\{n\in A:(n+h,k\#)=1\},\qquad
 Q_d(A,h)=\{(n+h)/d:n\in A,\ d\mid n+h\}.
$$

For a prime $d=k+1$, [`quotient_step`](TupleTransfer/QuotientSweep.lean)
proves

$$
 \sum_{n\in B_k(A,h)} f(n)=
 \sum_{n\in B_d(A,h)} f(n)+
 \sum_{b\in B_k(Q_d(A,h),0)} f(db-h).
$$

Indeed $d$ is coprime to $k\#$ and the inverse map is $b\mapsto db-h$.
There is no full-period hypothesis. A composite step deletes nothing.
With a weight $w(n,d)$ depending on the deletion prime, sum the last
term through $z$. By [`wheel_sweep`](TupleTransfer/FirstFactorWheel.lean)
and [`sweep_quotient`](TupleTransfer/QuotientSweep.lean) this gives

$$
 F_h(w,z)=\sum_{n\in A}[P^-(n+h)\le z]\,w(n,P^-(n+h)).
$$

Only $z_p=\lfloor\sqrt{(x+2)/p}\rfloor$ is needed. A larger first
factor cannot pass even the weak test $pd^2\le n+h$. In particular
$z_p\le x^{3/10}\sqrt{1+2/x}$. Use the [two weights](TupleTransfer/MemberSweeps.lean)

$$
\begin{aligned}
 T &=F_h([pd^2<n+h],z_p),\\
 O &=\sum_{n\in A} W_p(n+h)-
       F_h(W_p(n+h)[pd^2\le n+h],z_p).
\end{aligned}
$$

Write $O_L,T_L$ for $p,h=0$ and $O_R,T_R$ for $q,h=2$ on the same
$A_{pq}$. These are counts of ones and threes. The two-hit count is
$s-O-T$ on each side. The [orientation proof](TupleTransfer/OrientedCredit.lean)
identifies the outputs with these four marginal counts. No test of
the relative locations of the left and right deletions is required.

## Bounding the aggregate

If two subsets of a population of size $s$ have sizes $l,r$, their
intersection lies between

$$
 f_-(l,r)=\max(0,l+r-s),\qquad f_+(l,r)=\min(l,r).
$$

For each choice of sign form the following numbers **before** summing
over prime pairs. The six-hit payment alone uses only $T_L,T_R$.

$$
\begin{aligned}
 j_\pm &= f_\pm(T_L,T_R),\\
 b_\pm &= f_\pm(O_L,O_R)+f_\pm(O_L,s-T_R)+f_\pm(s-T_L,O_R),\\
 J_\pm &= \mathcal A(j_\pm),\qquad B_\pm=\mathcal A(b_\pm)/12,\\
 C_\pm &= M/4+B_\pm+11J_\pm/12 .
\end{aligned}
$$

For every $x\ge243$, [`marginal_bounds`](TupleTransfer/AggregateMargins.lean)
gives the two unconditional bounds

$$
 \boxed{J_-\le N_6\le J_+,\qquad C_-\le C\le C_+.}
$$

To see the coefficients, label a start by its left and right hit
counts $a,b$. Since trial primes exceed two, the total is $a+b$.
The [shared rate](TupleTransfer/HitPatterns.lean) multiplied by 12 has
the following matrix, with both axes in the order $1,2,3$.

$$
 \begin{pmatrix}6&4&3\\4&3&3\\3&3&14\end{pmatrix}
 \quad\Longleftrightarrow\quad
 3+[a=b=1]+[a=1,b\ne3]+[a\ne3,b=1]+11[a=b=3].
$$

Apply the intersection bounds to each of the four indicators.
[`rectangle_bounds`](TupleTransfer/CreditMargins.lean) also keeps the
last indicator exact if desired. The following two observations
explain the precision of the bounds.

* As bounds from the four sizes alone they are sharp. Sort the two
  lists of labels in the same order. The one and non-three sets are
  initial segments, and the three sets are terminal segments, attaining
  every upper bound simultaneously. Reverse one list to attain every
  lower bound. Arithmetic can rule out those abstract matchings.
* In an orientation all starts are $5\bmod 6$ and fixed modulo $p,q$.
  Two starts must differ by at least $6pq$. If $x\le6pq$, positivity
  of the starts gives $s\le1$ and the endpoints agree. Consequently
  the two intervals collapse for **every** $243\le x\le6^{10}$, since
  $x\le6x^{9/10}<6pq$. At any larger cutoff only $pq<x/6$ can
  contribute uncertainty.

These last two deductions are elementary consequences of the formulas.
The Lean theorems establish the bounds without any assumption of
singleton cells or arbitrary realizability.

## Additional payment and the remaining signed estimate

If $N_6$ is known, the [extra payment](TupleTransfer/MarginBonus.lean)
is at least $B_-$ on top of the previous allowance. Even if individual
cell counts are discarded, retain the signed total

$$
 D=\mathcal A(O_L+O_R-T_L-T_R)=\sum_{t=2}^6(4-t)N_t.
$$

The second equality follows since each side contributes $2-a$ or
$2-b$. The last two terms of $b_-$ are $(O_L-T_R)_+$ and
$(O_R-T_L)_+$, so

$$
 \boxed{C\ge M/4+11N_6/12+B_-,\qquad
 B_-\ge \max(0,D)/12.}
$$

This version always dominates both the previous $M/4+11N_6/12$
and $C_-$. When $N_6$ is unavailable, $C_-$ need not dominate
the previous expression with the true $N_6$. The separate counts
do guarantee $C_-\ge M/4+11J_-/12$.

Let $S$ be the original [short sum](SIGNED.md) with $pq\le x^{9/10}$,
and $R_y$ the population after the square-root sieve. The old
reference lower bound is $0.0525R$ and the tail model is at most
$0.0264R$ eventually. Subtracting gives the following unconditional
inequalities for all sufficiently large $x$.

$$
\begin{aligned}
 R_y+S &\ge 0.0261R+C_-,\\
 R_y+S &\ge 0.0261R+M/4+11N_6/12+B_- .
\end{aligned}
$$

See [`marginal_survival`](TupleTransfer/MarginalTest.lean) and
[`bonus_survival`](TupleTransfer/MarginBonus.lean). In particular,
if $S\le0.0136R+C_-$ for arbitrarily large $x$, the survivor count
is at least $R/80$ along that sequence eventually.
[`pairs_of_margins`](TupleTransfer/MarginalTest.lean) gives a positive
limsup at the prime-pair scale. The [filtered version](TupleTransfer/MarginalTest.lean)
requires a coefficient strictly below $0.0136$.

The open step is to bound the signed short sum against these payments
on an unbounded sequence. There is no proof here that $D$ stays
positive or that $C_-$ remains close to $C$ asymptotically. The
recurrence still starts with $A_{pq}$, so estimating the distribution
of starts in incomplete progressions remains necessary.

## Numerical checks

The [segmented scan](../checks/marginal_credit.cpp) uses the common
first-factor limit $z=\lfloor\sqrt{(x+2)/(\lfloor x^{9/10}/y\rfloor+1)}\rfloor$.
It records the first prime on either side through $z$ and all possible
tail primes above $x^{9/10}/y$. A missing first prime is represented
by $z+1$. The intermediate primes are skipped. The [19 rows](../checks/marginal_credit.csv)
agree with all five $N_t$ columns of the [full sieve](../checks/shared_credit.csv).

Each allowance in the table includes $0.0136R$. Entries are percentages
of $R$. **Previous** uses $M/4+11N_6/12$, **lower** uses $C_-$,
**kept** adds $B_-$ to the previous payment, and **full** uses $C$.
The upper column uses $C_+$ for comparison only.

| $x$ | Previous | Lower | Kept | Full | Upper | $S$ | Filtered $S$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 2.26090 | 2.47778 | 2.47778 | 2.47778 | 2.47778 | 0.10533 | 4.74331 |
| $10^6$ | 2.54578 | 2.71869 | 2.71869 | 2.71869 | 2.71869 | 1.25432 | 4.89384 |
| $5\cdot10^7$ | 2.68105 | 2.88024 | 2.88024 | 2.88024 | 2.88024 | 1.78617 | 4.50308 |
| $10^8$ | 2.70182 | 2.90131 | 2.90143 | 2.90149 | 2.90152 | 1.75937 | 4.28204 |
| $10^9$ | 2.71382 | 2.93411 | 2.93546 | 2.93609 | 2.93717 | 2.06528 | 4.15212 |
| $2\cdot10^9$ | 2.73283 | 2.95589 | 2.95759 | 2.95845 | 2.95986 | 2.09956 | 4.04910 |
| $5\cdot10^9$ | 2.74341 | 2.97045 | 2.97279 | 2.97386 | 2.97607 | 2.13433 | 3.91654 |
| $10^{10}$ | 2.77212 | 2.99820 | 3.00113 | 3.00239 | 3.00524 | 2.09284 | 3.74258 |

At $10^{10}$ the first-factor limit is 999, while $y=100000$.
There are $577870\le N_6=583986\le587758$ ordered six-hit
occurrences. In twelfths of a unit, the lower, full and upper
payments are $37643036$, $37739420$, $37804844$. Restoring
the true six-hit count raises the lower figure to $37710312$.
Here $D=1374546$ and $12B_-=5262114$, so keeping the separate
cell totals is substantially better than pooling first.

The original short sum clears the lower allowance at all 19 endpoints.
The filtered sum exceeds even the upper column at all 19.
These checks do not give an effective onset for the reference estimates.

### A further restriction from the size of each member

One can tighten two lower bounds using only elementary restrictions
on the support of a mark. This refinement is a hand deduction from
the intersection inequality, checked in the numerical scripts. The
Lean theorems and the preceding table use the original $s$.

Let $e_1$ count the starts in the orientation satisfying
$W_p(n)=1$ or $W_q(n+2)=1$. Let $e_3$ count those satisfying
$n>pv^2$ or $n+2>qv^2$. Both one-hit sets are contained in the
first population, and both three-hit sets in the second since
$r\ge v$. Applying the intersection inequality within these
smaller populations gives

$$
 \begin{aligned}
 \Delta_1&=(O_L+O_R-e_1)_+-(O_L+O_R-s)_+,\\
 \Delta_3&=(T_L+T_R-e_3)_+-(T_L+T_R-s)_+,\\
 C &\ge C_-+\mathcal A(\Delta_1+11\Delta_3)/12.
 \end{aligned}
$$

With exact $N_6$ the extra term on top of $B_-$ is only
$\mathcal A(\Delta_1)/12$, since the payment for two triples
is already exact. The counts $e_1,e_3$ only use sizes and the elementary windows.

For example, at $x=10^8$ the orientation $(3779,4243)$ has two
starts, $3110117$ and $99315899$. Each member has one triple mark
across these starts. The original lower bound allows the marks to
lie at different starts. With $v=40$, the first start is too small
for either mark. Hence $e_3=1$ and both marks must be at the second
start. Indeed its members are $41\cdot641\cdot3779$ and
$89\cdot263\cdot4243$.

At this cutoff the two corrections are $\mathcal A(\Delta_1)=20$
and $\mathcal A(\Delta_3)=4$. They close the entire gap of
$20+11\cdot4=64$ twelfths. At $10^{10}$ the respective corrections
are $18198$ and $798$. The resulting payment rises to $37670012$
twelfths, or $99.81609\%$ of $C$. With the actual $N_6$ it reaches
$37728510$ twelfths, or $99.97109\%$.

### Reproduction

From [checks](../checks) run

```sh
g++ -O3 -std=c++17 -Wall -Wextra marginal_credit.cpp -o /tmp/marginal_credit
awk -F, 'NR > 1 {print $1,$3}' signed_tail.csv | /tmp/marginal_credit > /tmp/marginal_credit.csv
diff marginal_credit.csv /tmp/marginal_credit.csv
python3 -B test_marginal_credit.py --table
```

For these inputs $12(\lfloor x^{9/10}\rfloor+1)>x$, so at most
two starts occur in an orientation. The program stores the first
pair of labels and, for two starts, takes the extrema over the two
possible matchings. The column `double_cells` counts such cells
with the ordered multiplicity, `six_low` and `six_high` are $J_\pm$,
and `low12` and `high12` are $12C_\pm$. The two extra columns `extra_six` and
`extra_ones` count $\mathcal A(\Delta_3)$ and $\mathcal A(\Delta_1)$.
The bound in Lean allows any number of starts. The [Python checks](../checks/test_marginal_credit.py)
evaluate the rectangle formulas directly, solve the two congruences
and factor the members independently for the small rows and $10^8$,
check the boundary cases and compare the signed intervals using
rational arithmetic. The [Lean audit](TupleTransfer.lean) is independent
of these calculations.
