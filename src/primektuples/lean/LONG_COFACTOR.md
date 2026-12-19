# Comparing the two cofactors at the same long divisor

[Equation (10)](BALANCED_TRANSFER.md#7-the-estimate-still-needed)
remains open. I get a comparison **before summing away the common
divisor** $h$. It gives a new sufficient estimate involving only
composite anchor quotients in the three- and four-factor contribution.

Write $n=hr$, $m=pq=hr\pm2$. The semiprime $h$ exceeds $\sqrt n$ and
both of its prime factors are smaller than $\sqrt n$. The cofactor $r$ is prime or semiprime.
The original anchor has $p,q$ prime. Enlarge the sample by admitting
certain composite $q$ with no small prime divisor, keeping the signs
on $p$ and the equality $pq=hr\pm2$. Let $D_h$ be the original
signed difference of the two cofactor contributions and $C_h$ the
corresponding difference on the added composite quotients.

For the cutoffs in Section 2 and the explicitly defined reference
$N_h$ below, the comparison is
$$
 \boxed{\sum_h |D_h+C_h-M N_h|
                         \le 0.000000054+o(1).}                 \tag{1}
$$
This is an estimate on the **enlarged** sample. In particular (1)
does not say that the original prime quotients follow the reference
distribution. The signed error on those quotients has to be matched
with opposite sign on the added composites. Section 5 proves a
separate lower bound of $1.88-o(1)$ on the common mass of four
nonnegative counts at the same $h$ on the added sample.

Put $C=\sum_h C_h$. In the notation of the
[three- and four-factor calculation](SHORT_PAIRS.md),
$$
 \left|Z_{\rm few}-Z_{\ge5}
       -M(1-\pi^2/12)+C\right|\le 0.000000054+o(1).            \tag{2}
$$
Thus the following would suffice for (10) on an unbounded sequence
$$
 \boxed{J-2H_0-16K-S+16(Z_{\ge5}-C)\le 1.33452899+o(1).}       \tag{3}
$$
The signs here matter. A **lower** bound is needed on $C$ relative
to the other terms. Lengths at least five remain in full. As before,
for the [earlier test (12)](LARGE_DIVISOR.md#6-the-signed-target-and-verification)
one must also keep $16\Pi_{\rm many}$ on the left of (3) unless
using the proposed extension in the preceding work. The results
here use ordinary distribution through level $1/2$ with a margin.

## 1. Exact populations

Use $L=\log X$, $\mathfrak S=2C_2$, $T_X=\mathfrak S X/L^2$.
Sum both shifts with $m,n$ odd in $(X/L^{20},X]$. Work with
squarefree $n$ and write $h=ab$ for primes $a<b$. The two
conditions $b^2<n<h^2$ are exactly
$$
                       b<ar,\qquad r<h.
$$
Thus for fixed $h$ the interval for $r$ is the same in both columns.
Also $(h,r)=1$. Set $w(j)=\log l\log l'/L^2$ for a semiprime
$j=ll'$ and $w(j)=0$ otherwise. Use the column weights
$$
        F_3(h,r)=2w(h)\mathbf1_{r\ {\rm prime}},\qquad
        F_4(h,r)=2w(r)\mathbf1_{\Omega(r)=2}.
$$
Each eligible three- or four-factor $n$ has three choices of $h$.
The sum of $F_3-F_4$ over these choices is exactly its
[sharp projection](SHORT_PAIRS.md#1-which-factors-cancel).
Both $F_j$ are nonnegative.

Write $v=\log p/L$ for an odd prime dividing $m$, $q=m/p$, and put
$$
 \beta=1000/3501,\qquad
 I_+=(\beta,0.495],\qquad I_-=(L^{-0.7},0.2].
$$
The same letter with a subscript on a sum denotes this restriction
on $v$. Always use the actual weight
$W(p,q)=\log p\log q/L^2$. Eventually $p^2<m$ throughout these
ranges, so $p<q$. Denote by $P_{h,j,\pm}$ the sum of $W(p,q)F_j(h,r)$
with $v\in I_\pm$ and $q$ prime, normalized by $2T_X$. The two
anchor signs are independent of the two orientations of the gap.
For $B_{h,j,\pm}$ require instead that $q$ be composite with
$$
                P^-(q)>X^{(1/2-v)/s_\pm}.                    \tag{4}
$$
Use $s_+=12$ and $40<s_-<70$ as below. Every prime $q$ in the
original count passes (4). A composite $m$ may occur for several
different $p$ in $B$. Each prime divisor is used once, and $p$
need not be the least factor there.

For an array $Y$ put
$$
 {\cal D}_h(Y)=Y_{h,3,+}-Y_{h,3,-}-Y_{h,4,+}+Y_{h,4,-},
 \qquad D_h={\cal D}_h(P),\quad C_h={\cal D}_h(B).
$$
Define the reference from the same $h,r$ and endpoints, **without**
a factorization test on $m$,
$$
       N_{h,j}=\frac{L}{2X}\sum_{r,\ \mathrm{shifts}}F_j(h,r),
       \qquad N_h=N_{h,3}-N_{h,4}.
$$
This discrete definition avoids a singular approximation near $h=X$.
By the [long-divisor integrals](SHORT_PAIRS.md#7-a-reference-value-for-the-cancellation),
$$
 \sum_h N_{h,3}\longrightarrow 1/2,\qquad
 \sum_h N_{h,4}\longrightarrow \pi^2/12-1/2.                  \tag{5}
$$
The [boundary estimates](SHORT_PAIRS.md#4-the-cutoff-and-small-prime-factors)
give $Z_{\rm few}=Z_{\ge5}+\sum_h D_h+o(1)$ with the original
marking and short cutoff restored.

## 2. Choose the two sieve cutoffs

Use Buchstab's function $\omega$ and Dickman's function $\rho$,
with $\rho(u)=1$ on $[0,1]$. Define
$$
 A_+=\int_\beta^{0.495}\frac{1-v}{1/2-v}\,dv,\qquad
 A_-=\int_0^{0.2}\frac{1-v}{1/2-v}\,dv,\qquad
 M=0.295-\beta.
$$
The constants are about $2.088494$, $0.455413$ and $0.00936732$,
respectively. Let
$$
 H_\pm=A_\pm s_\pm\omega(s_\pm),\qquad
 E_\pm=A_\pm\rho(s_\pm-1).
$$
These $H_\pm$ are local constants, distinct from the divisor
sums in LARGE_DIVISOR.md. Choose $s_-$ by
$$
                        H_+-H_-=M.                            \tag{6}
$$
This choice ensures that enlarging the two signs preserves the
signed main term. It uses no observed counts. The separate masses
are much larger than their difference.

For $s\ge2$ one has $1/2\le\omega(s)\le0.6$. On $[2,3]$ use
$s\omega(s)=1+\log(s-1)$ and the tangent bound on the logarithm
at $5/3$. Propagate the bounds using $(s\omega(s))'=\omega(s-1)$.
Also $\omega(s)\ge0.548$ for $s\ge3$, first by integrating the
lower bound $1/2$ from 3 to 4 and using $\log 2>0.692$, then
by induction. As $2.08<A_+<2.1$ and $0.45<A_-<0.46$, (6)
has a unique solution in $(40,70)$ by strict monotonicity of
$s\omega(s)$. From $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$ and
monotonicity, $\rho(11)\le1/11!$. Consequently
$$
                  E_++E_-\le 2.56/39916800.                   \tag{7}
$$

The cutoffs make every factor of $q$ in the added positive row
larger than $X^{1/2400}$ and every factor in the negative row
larger than $X^{3/700}$. These bounds are weak but fixed powers.

## 3. Comparison uniformly over subsets of the long divisors

The important uniformity is the freedom to choose **any subset**
$\mathcal H$ of the possible $h$, depending even on $X$. For each
column and sign put $Y=P+B$. The estimates are
$$
 \begin{aligned}
 \left|\sum_{h\in\mathcal H}(Y_{h,j,\pm}-H_\pm N_{h,j})\right|
    &\le E_\pm\sum_{h\in\mathcal H} N_{h,j}+o(1),\\
 \sum_{h\in\mathcal H} P_{h,j,\pm}
    &\le 2A_\pm\sum_{h\in\mathcal H} N_{h,j}+o(1).             \tag{8}
 \end{aligned}
$$
In particular this is a comparison on the original congruence
$pq=hr\pm2$. It does not involve replacing the fixed shift by an
average. Here is the proof.

### Distribution in the anchor modulus

First restrict every prime in $n$ and the distinguished prime $p$
to be above $X^\delta$ for a fixed sufficiently small $\delta>0$.
Take a fixed small interval of $v$ and a fixed power loss $\epsilon$
in the total level. For odd $l$ consider the error on $hr$ in the
unit class $\mp2\bmod l$ with the weight
$\mathbf1_{\mathcal H}(h)F_j(h,r)$, and with principal weight
$\mathbf1_{(hr,l)=1}/\varphi(l)$. Summed in absolute value through
$l\le X^{1/2-\epsilon}$ the error is $O_{\epsilon,\delta,A}(X/L^A)$
for every fixed $A$, uniformly in $\mathcal H$.

For clarity, split $h,r$ dyadically. The coefficient on $h$ can
be arbitrary bounded since $a<b$ is uniquely determined by $h$.
The coefficient on $r$ is a prime or an ordered two-prime product
weight. It satisfies Siegel–Walfisz on this interior range. For
the product, fix the smaller prime and use Siegel–Walfisz on the
other, with the log weight by partial summation. The exclusions
from any additional modulus $\le X$ in the unit conditions cost
at most $O(L)$ prime values in the free slot. Both slots have
length at least $X^\delta$ up to constants. One can initially
allow primes shared between $h$ and $r$, and equal primes within
$r$. These exceptions have a squared prime above $X^\delta$ in
$n$, and summing over divisors of $n\pm2$ costs $X^{o(1)}$.
The principal contribution there is also negligible.

Apply the [bilinear large-sieve calculation](LARGE_DIVISOR.md#3-evaluation-through-the-square-root)
with the Siegel–Walfisz slot on $r$. For lengths $U,V$, primitive
conductor of order $R$ and modulus equal to conductor times $k$, the
bound up to log powers is
$$
 \left(X/R+X/\sqrt{\min(U,V)}+R\sqrt X\right)/\varphi(k).
$$
Use this for $R>L^b$ with $b$ large, and the short-conductor
estimate on $r$ below that. Both lengths exceed a fixed power.
To separate $b/a<r<h$ and the interval on $hr$ here, where $a,b$
are the factors of $h$, one may use boxes of relative width
$L^{-B}$ for $r$. Impose the corresponding full-box restrictions
on $h$. The partial end boxes for each $h$ cost
$O(X/(hL^B)+1)$ possible integers $r$ before divisor multiplicities.
Since $h\le X^{1-\delta}$, summing gives $O(XL^{1-B}+X^{1-\delta})$.
For their progression errors use Cauchy–Schwarz and the second
divisor moment on $n\pm2$, since $n$ has only boundedly many
representations. The large-sieve saving can be increased after
fixing $B$. The same argument permits larger fixed divisor powers
on the moduli by truncation, or by Hölder with divisor moments.
No condition of regularity on the selected set of $h$ enters.

### Sieve the specified quotient

For each prime $p$ in the chosen interval first impose $p\mid m$.
Then sieve $q=m/p$ by odd primes up to the cut in (4), excluding
$p$ itself. This makes the moduli $l=pd$ squarefree. The terms
with $p^2\mid m$ discarded in doing so cost $o(1)$ as $p>X^\delta$.
The number of possible distinguished $p$ for each $l$ is bounded
in terms of $\delta$. Hence the preceding estimate controls all
sieve remainders. In the principal term the unit condition costs
$o(1)$ to remove, since the at most four primes of $n$ each exceed
$X^\delta$. For each such prime $\ell$ the sum of the reciprocal
modulus weights with $\ell\mid l$ gains $1/(\ell-1)$ up to log
powers.

The principal density is $1/(p-1)$ times sieve densities
$1/(\ell-1)$ at odd primes $\ell\ne p$. The product through $X^z$
is $(1+o(1))\mathfrak S e^{-\gamma}/(zL)$. At total level tending
to $1/2$, the residual level has exponent $1/2-v$.
Use the [one-dimensional linear sieve](https://arxiv.org/pdf/2608.27323#page=3)
with $z=(1/2-v)/s_\pm$. With its standard initial values the
differential equations give
$$
 s e^{-\gamma} F(s)=s\omega(s)+\rho(s-1),\qquad
 s e^{-\gamma} f(s)=s\omega(s)-\rho(s-1).
$$
Indeed on $1\le s\le2$ the two right sides are 2 and 0,
respectively. On subsequent intervals the half-sum and
half-difference solve the Buchstab and shifted Dickman equations.
For example $(\rho(s-1))'=-\rho(s-2)/(s-1)$ for $s>2$.

Use the extrema of $v$ on each small interval to bracket the
sieving threshold and the residual level from the correct sides.
Send the mesh and power loss to zero. Since $W(p,q)=v(1-v)+o(1)$
and the measure from $1/(p-1)$ is $dv/v$, the factor multiplying
$N_{h,j}$ is bounded between
$$
      (s_\pm\omega(s_\pm)\pm\rho(s_\pm-1))
              \int_{I_\pm}\frac{1-v}{1/2-v}\,dv,
$$
where the outer plus and minus denote the two endpoints. This
gives the first line of (8). For prime $q$ use the same upper
sieve with parameter tending to 2, which gives the second line.
The factors of $\mathfrak S$, $L$ and the two orientations are
accounted for in $N_{h,j}$.

### Removing the interior restriction

Here it matters that (8) concerns the enlarged anchor row. In
[the two-form argument](SHORT_PAIRS.md#4-the-cutoff-and-small-prime-factors)
write $n=g l$, fixing all but the largest prime $l$. Thus
$X/g\ge X^{1/4}$. On the positive anchor range $m$ is free of
primes through $X^{1/2400}$ and there are at most three choices
of $p$. Sieve $l,gl\pm2$ through $X^{1/3000}$. On the negative
range prescribe $p\le X^{1/5}$ and sieve $l,(gl\pm2)/p$ through
the same limit on that progression, of length parameter at least
$X^{1/20}$. The elementary two-dimensional upper sieve gives
$\ll X/(gpL^2)$ in the latter case, with bounded local loss from
primes dividing $2gp$. Summing with weight at most $\log p/L$
gives $\ll X/(gL^2)$ in either case. In the negative row the part
$p\le X^\delta$ gains a factor $O(\delta)$, first on a fixed
interior region of the neighbor coordinates.

For $F_3$ and $F_4$ there is no cancellation needed in removing
small neighbor primes. The sum over $h$ of the nonnegative weights
on a triple or quartet is the absolute local projection in
[the table of shapes](SHORT_PAIRS.md#1-which-factors-cancel).
Thus the small-coordinate estimates there apply verbatim with the
bound just proved. In particular a small factor in a star costs
its log exponent, and in a triangle or triple it constrains another
factor to an interval of that width. Take the small anchor exponent
to zero first and then remove the neighbor restrictions. All these
majorants are independent of $\mathcal H$. This proves (8).

## 4. Take absolute values separately at each divisor

In the first line of (8) choose the subsets on which
$Y_{h,j,\pm}-H_\pm N_{h,j}$ is positive and negative in turn.
These two disjoint estimates give
$$
 \sum_h |Y_{h,j,\pm}-H_\pm N_{h,j}|
                     \le E_\pm\sum_h N_{h,j}+o(1).
$$
Apply the triangle inequality at each $h$, first to the two signs
and then to the two cofactor types. By (5)–(7) the resulting error
in (1) is at most
$$
             (E_++E_-)\pi^2/12+o(1)
      \le \frac{2.56}{11!}\frac56+o(1)<0.000000054+o(1).
$$
Consequently the comparison holds even if one selects the $h$
where the discrepancy on the prime quotients is most adverse.
It does not assert a small relative error at every individual $h$.

Taking the signed sum proves (2). Here $M(1-\pi^2/12)$ is
$0.001663008751\ldots$ by the reference calculation. The
constant in (3) follows from
$1.33452899+16(0.001663009+0.000000054)<1.361138$.
The closeness in (1) comes from choosing the two sieve cutoffs.
One could decrease this error further by increasing both sieve
parameters and recalibrating. That would change $C$, so this
operation by itself gives no improvement on (10).

### A version with equal reference mass in the two columns

There is also a natural centering depending on $h$ alone.
Put $x=\log a/L$, $y=\log b/L$, $z=1-x-y$. For the prime
column replace $2w(h)$ by $z^2$ and keep $2w(r)$ in the
semiprime column. In the interior, the prime number theorem
gives both new reference columns equal to $(z+o(1))/h$.
Indeed $r$ runs essentially up to $X/h$, of exponent $z$.
For prime $r$ its count is asymptotic to $X/(hzL)$.
For semiprime $r$ the total weight $2w(r)$ is asymptotic to
$zX/(hL)$ by summing first over the larger prime.
The interior means $x,y,z$ bounded away from zero and $x,y$
bounded away from $1/2$. We can additionally stay away from
$z=1/2$. The tails of the new prime weight are integrable since
the balanced triple measure has finite mass. For a small least
factor the middle factor lies in an interval of its width,
as in Section 3.

Thus for **each** anchor sign, even without the calibration (6),
the prime and semiprime $r$ columns with this replacement have
total absolute difference over $h$ at most
$2E_\pm(\pi^2/12-1/2)+o(1)$ on the enlarged sample.
To see the change back to the original weights, use
$\log r/L=z+O(\log L/L)$ on the retained range.
For a triple of log coordinates $a',b',c'$ normalized by $\log n$,
the sum over its three choices of $h$ of the removed prime
coefficients is, up to $o(1)$,
$$
 \left(\frac{\log n}{L}\right)^2
 \big(1-2((a')^2+(b')^2+(c')^2)\big).
$$
The parenthesis is between 0 and $1/3$, using that the coordinates
sum to one and each is at most $1/2$. Simply treating the two
cofactors as equally weighted would miss this term.

## 5. A positive overlap with the same divisor

For the **composite** quotient entries define
$$
 {\cal O}_B=\sum_h\min(B_{h,3,+}, B_{h,3,-}, B_{h,4,+}, B_{h,4,-}).
$$
All four weights compared in one minimum have exactly the same
$h$. This compares masses, without asserting a bijection of
integer pairs. I obtain
$$
                          {\cal O}_B\ge1.88-o(1).              \tag{9}
$$
In fact, by subtracting the second line of (8) from the lower
bound in its first line, each entry has the lower bound
$(H_\pm-E_\pm-2A_\pm)N_{h,j}$ with **summable negative errors**.
This follows by taking the subset of $h$ violating each proposed
lower bound. Both coefficients exceed $9.518$. For the positive
sign use $(12\cdot0.548-2-1/11!)2.08$. For the negative sign
use (6) to get the lower bound
$12\cdot0.548\cdot2.08-M-(2+1/11!)0.46$.

It remains to compare the two reference columns **inside** the
minimum. On interior boxes in
$\mathcal D=\{0<x,y<1/2,\ x+y>1/2\}$, their main terms at each
$h$ are $2xy/(hz)$ and $z/h$ by the preceding prime number
theorem argument. Restrict to these boxes first, then exhaust
the domain. Summing $1/h$ over the semiprimes counts unordered
pairs of primes, giving the factor $1/2$ against $dx\,dy/(xy)$.
Consequently
$$
 \liminf\sum_h\min(N_{h,3},N_{h,4})
 \ge \int_{\mathcal D}\min\left(\frac1z,\frac{z}{2xy}\right)dx\,dy
 > 0.19756 .
$$
For the last inequality put $y=1/2-x+xu$. Integrate
$\min(x/z,z/(2y))$ over $0<x<1/2$, $0<u<1$. On a grid with
$N=2048$ cells per axis, the two lower bounds at cell $(i,j)$
starting with index zero are
$$
 \frac{iN}{N^2-ij},\qquad
 \frac{N^2-(i+1)(j+1)}{2(N^2-i(N-j-1))}.
$$
These use a lower numerator and upper denominator for each
ratio separately. The integer sum after rounding each one down
at scale $10^9$ gives more than $0.1975614$. Multiplying by
$9.518$ proves (9).

### Why this does not yet bound the signed excess

At fixed $h$ the common minimum contributes twice positively and
twice negatively to $C_h$. It cancels exactly. In particular
one cannot subtract $1.88$ again from (3). A large value of
$B_{h,4,+}+B_{h,3,-}$ relative to $B_{h,3,+}+B_{h,4,-}$
would make $C_h$ negative. Equations (1) and (9) allow this
redistribution and the opposite one on the prime quotients.
The estimate needed after the cancellation is
$$
 C-Z_{\ge5}\ \ge\
 \frac{J-2H_0-16K-S-1.33452899}{16}-o(1)
$$
along some unbounded sequence. All entries of $C$ have
$q$ composite with the power restriction (4).
For example, writing $q=kl$ with $k=P^-(q)$ leaves
$pkl-hr=\pm2$, $k\le l$, $P^-(l)\ge k$ and $k$ above that
restriction. This is a more specific comparison than an estimate
for the absolute number of composite quotients. No lower bound
of the required strength on the signed excess is proved here.

The [least-factor calculation](LEAST_QUOTIENT.md) uses this
factorization to prove $C\ge P_{3,-}+P_{4,+}-0.63614-o(1)$.
It also bounds the two parts separated by $pk^5=\sqrt X$ with
opposite signs. The comparison required in (3) remains open.

## 6. Verification

### Direct check of (1)

The quantity bounded in (1) is the sum of absolute errors **after**
subtracting $MN_h$ separately at every $h$. The option
`--reference` in [the check](checks/long_cofactor.py) uses the lower
endpoint $X/L^{20}$, both orientations and every prescribed $p\mid m$
with $q>1$. It imposes no extra $p<q$ restriction at these finite $X$.
It computes $N_{h,j}$ without an anchor test and uses
[$C_2$ rounded to 0.6601618158468696](https://mathworld.wolfram.com/TwinPrimesConstant.html).
For $X\le10^8$ the sifting thresholds on odd $q$ are below 3.
Write $\Delta_h=D_h+C_h-MN_h$.

| $X$ | $\sum N_{h,3}$ | $\sum N_{h,4}$ | $M\sum N_h$ | $\sum\Delta_h$ | $\sum\lvert\Delta_h\rvert$ |
|---:|---:|---:|---:|---:|---:|
| $10^6$ | 0.27179667 | 0.05957367 | 0.00198796 | 0.18381753 | 0.19112691 |
| $10^7$ | 0.31072178 | 0.08272355 | 0.00213573 | 0.18919022 | 0.20925556 |
| $10^8$ | 0.33917354 | 0.10371953 | 0.00220557 | 0.19624167 | 0.22944670 |

These errors are much larger than $0.000000054$. The $o(1)$ in (1)
has no effective size here. These data check the normalization and the
two independent ways of accumulating the signed sum. They give no
numerical support for a small finite error. The analytic estimate
remains an argument on paper.

### Other checks

[LongCofactor.lean](BitstringSieve/LongCofactor.lean) checks the
long-divisor interval, the split of the quotient indicator, the
prime centering, the signed and absolute comparisons, the bound
on the numerical sieve error and the implication for (10).
The distribution estimates, sieve arguments, asymptotics and
the integral bounds are outside Lean.

[The bounds check](checks/long_cofactor_bound.py) uses rational
bounds for the logarithms and the Machin formula for $\pi$.
It also verifies the common-mass lower integral with integer
rectangles and the constants in (2), (3) and (9).

[The direct check](checks/long_cofactor.py) groups both orientations
by the unordered prime pair forming $h$. It compares the signed
counts against the original divisor convolution and checks both
column weights on every retained neighbor. For comparison with
the preceding finite experiments use the lower endpoint
$\max(\sqrt X,\lfloor X^\beta\rfloor^3)$, the actual two prime
ranges including the small cutoff on $p$, $q>p$, and the finite
singular series. At these $X$ all the thresholds in (4) are below
3. The last column also excludes prime factors through 7 from
the composite quotients, solely to test the filtering.

| $X$ | $\sum D_h$ | $\sum C_h$ | $\mathcal O_P$ | $\mathcal O_B$ | $\mathcal O_B$ with extra cut |
|---:|---:|---:|---:|---:|---:|
| $10^6$ | 0.02873651 | 0.12774286 | 0.00206112 | 0.00852641 | 0.00281109 |
| $10^7$ | 0.02667903 | 0.13398383 | 0.00532646 | 0.02923205 | 0.00996275 |
| $10^8$ | 0.02550455 | 0.14263061 | 0.00756949 | 0.05426083 | 0.01778283 |

Here $\mathcal O_P$ uses the same four-way minimum on prime
quotients. The values for the composite row are very far from
the asymptotic lower bound. The finite computations test the
identities only. The additional $o(1)$ in (1) has no explicit rate at these cutoffs.

~~~sh
python checks/long_cofactor_bound.py
python checks/long_cofactor.py --reference 1000000 10000000 100000000
python checks/long_cofactor.py 1000000 10000000 100000000
python checks/long_cofactor.py --extra 7 1000000 10000000 100000000
~~~
