# Active primes on one side and two or three primes on the other

The signed sum in [equation (15) of the joint count](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites)
has a new unconditional upper bound
$$
                 \limsup_X\mathcal E_X(D)<1.24622.              \tag{1}
$$
This improves $1.24799$ by a second application of Buchstab's
identity in [Section 6](#6-a-numerical-improvement). It is
independent of the following reductions of the signed sum.

* After changing the weight we can retain both signs and make
  every term with at most **three active primes** nonpositive.
  The change in the normalized sum is at most $0.00017+o(1)$
  in the direction that gives an upper bound.
* A prime of the exact two- or three-prime neighbor can increase
  the range of the extra divisors used in that change. In one
  example the cost of a marked pair can be positive only with
  **five more active primes**.
* Further one-sided changes force the product of the active primes
  to exceed $X^{0.447}$ at every positive term. Even above that
  threshold there are exclusions depending on the factors of the
  other member. These further changes have no small two-sided
  error estimate.

The desired bound $0.5705$ remains open. The signed sums after
these changes still have contributions of both signs. For the [eight-factor interval](#an-unconditional-estimate-on-the-whole-eight-factor-interval)
in Section 5 the entire positive contribution is below
$4.2\cdot10^{-7}$ in the limit. The [four-factor region](#four-active-primes-outside-the-placement-range)
above product $X^{0.5825}$ contributes less than $0.000053$
even counting only positive weights.

The [adaptive budget calculation](ADAPTIVE_BUDGET.md) removes
the remaining positive four-factor terms from the upper test.
It bounds the signed cost of changing budgets and the absolute
tail from 49 factors on. An extension of the integral below
improves (1) to $1.23375$.

## 1. The starting sum

Use $n=de$, $m=n+2$, $L=\log X$, $S=2C_2$, $\lambda(v)=\log(v)/L$,
$z=1/221$ and $Z=X^z$. Use the same sample and normalization as
[the smoothed calculation](MOBIUS_TAIL.md#6-removing-the-small-prime-factors).
Thus $m\in\mathcal H_6$ is squarefree in $[\sqrt X,X]$ with
exactly two or three prime factors, all above $X^{1/6}$.
Write $U$ for the list of their exponents. Put
$$
 [G]=\frac{L^2}{SX}\sum_{\substack{m\in\mathcal H_6\\
                    n=m-2\ {\rm composite}\\P^-(n)>Z}}G(n,m).
$$
Let $A$ be the set of distinct prime divisors of $n$ through
$X^{6/25}$. Identify the primes with their exponents in formulas
for weights, retaining separate indices even at a limiting tie.
For $T\subseteq A$ write $s(T)=\sum_{a\in T}a$. Define
$$
 f(t)=20(6/25-t)_+-19(1/5-t)_+,\qquad
 w(A)=-\sum_{T\subseteq A}(-1)^{|T|}f(s(T)).
$$
The earlier calculation gives
$$
 Q_X=[w(A)],\qquad \limsup_X|\mathcal E_X(D)-Q_X|<10^{-6}.      \tag{2}
$$
Here $D=X^t$ for any fixed $0<t<1/2$. We will bound $Q_X$
from above by signed sums on this same composite sample.
Small prime factors of $n$ through $Z$ have already been excluded
in (2). There are at most 220 active factors. Every sum below is
over a fixed finite number of types as $X$ tends to infinity.

## 2. A charge covering two and three active factors

For an unordered pair $a,b$ put $g=f(a+b)$ and $s=f(a)+f(b)$.
Use the nonnegative coefficient
$$
 c(a,b)=
 \begin{cases}
 0 & a+b\le1/5,\\
 \max(0,s-1-g,s/2-1/3-2g/3)&a+b>1/5 .
 \end{cases}                                                   \tag{3}
$$
Then $c\le1$, and $c>0$ implies $1/5<a+b<67/150$.
Indeed $s>2/3$ and $f(a)\le20(6/25-a)$ on the active interval.
We have
$$
 w(A)\le\sum_{\{a,b\}\subseteq A}c(a,b)
                      \qquad(|A|\le3).                        \tag{4}
$$
For zero or one factor $w\le0$. For two, the first nonzero branch
of the maximum suffices, using linearity if $a+b\le1/5$.

For three factors write $t=s(A)$ and $l(v)=v\mathbf1_{v\le1/5}$.
By (3),
$$
 6c(a,b)\ge 3(f(a)+f(b))-2-4f(a+b)-l(a+b).
$$
Summing the three inequalities suffices if
$\sum_{\{a,b\}}(2f(a+b)-l(a+b))\ge 6f(t)$.
For $t\ge6/25$ this holds term by term. Otherwise
$f(a+b)-f(t)\ge t-a-b$ because the slope is at most $-1$
up to $6/25$. Sum and use $\sum l(a+b)\le 2t$.
This proves (4) with **all three overlapping pairs**.

## 3. Paying for a charge on the actual sample

Subtracting (3) alone would change the desired mean. We pay
for it by counting two *other* prime factors of $n$, keeping
the prescribed factors of $m$ in the progression estimate.

### Which additional products fit?

For a marked set $T\subseteq A$, $|T|\ge2$, and a positive
budget $B\le0.24$, use either test below.

1. The direct test is $s(T)+B+0.041\le0.499$.
2. Partition $T$ into three labelled groups with exponent sums
   $x,y,v$, allowing empty groups. For some $u\in U$ require
   $$
   \begin{aligned}
    x+0.001&\le u,\\
    2u+y+2(v+B+0.041)&\le0.999,\\
    2u+5y+2(v+B+0.041)&\le1.999 .
   \end{aligned}                                               \tag{5}
   $$
   Section 4 explains the role of the prime of exponent $u$.

For the pair correction take $a<b$ and use only $(x,y,v)=(b,a,0)$
in (5). Choose the **largest** passing budget from
$$
 1000B\in\{11,14,18,24,30,40,60,73,85,106,140,170,190,220,240\}.
$$
For $c>0$ the first budget always passes the direct test by
$67/150+0.011+0.041<0.499$. At each choice of $B$ we use
the direct test if possible, otherwise the first passing witness
in a fixed order. The choice depends on $T,U$ alone.

### The compensating count

Let $J_B(T,A)$ count **ordered** pairs of distinct primes
$r,s$ in $A\setminus T$ with $\lambda(rs)\le B$, writing
$r,s$ for primes here. Put
$$
 \Phi(B)=\int_{\substack{l,h>z\\l+h\le B}}\frac{dl\,dh}{lh},
 \qquad K(T,A,U)=1-(1+5\cdot10^{-8})\frac{J_B(T,A)}{\Phi(B)}.
                                                               \tag{6}
$$
The upper cutoff on the active primes is automatic for $r,s$
since $B\le0.24$. All budgets used have $\Phi(B)>0$.
In particular $K=1$ whenever $|A\setminus T|\le1$.
Define
$$
 w_3(A,U)= w(A)-\sum_{\{a,b\}\subseteq A}
                       c(a,b)K(\{a,b\},A,U),                   \tag{7}
$$
omitting all zero coefficients. By (4) we have $w_3\le0$
on $|A|\le3$. The comparison proved below is
$$
        \boxed{\quad -o(1)\le [w_3]-Q_X\le0.00017+o(1).\quad}   \tag{8}
$$
In particular the sufficient test $\limsup [w_3]\le0.570499$
retains the earlier threshold. The small error on the right
of (8) measures how much stronger the new test might be.

### Effect of the neighbor

If there are $k$ further primes through $X^{B-z}$ then
$J_B\le k(k-1)$. The following lower bounds on the **number
of additional primes** are necessary for the individual
correction $-cK$ to be positive.

| Minimum budget | Necessary $k$ |
|---:|---:|
| 0.011 | 2 |
| 0.030 | 3 |
| 0.073 | 4 |
| 0.190 | 5 |

For example take $a=0.14,b=0.15$. The direct test alone
gives $B=0.14$ on our list. With $0.18\le u\le0.19$ in
the neighbor we can take at least $B=0.19$. Both
$U=(0.18,0.82)$ and $U=(0.18,0.32,0.50)$ work, with room
to vary the factors. The extra count then needs at least
five more primes to make $-cK$ positive. A single such
pair does not impose this conclusion on the other summands
in (7).

For the table, put $l=zL_1,h=zL_2$ in (6). A lower sum on
the mesh $1/1000$ in $(L_1,L_2)$ uses cells with upper
endpoints $1+i/1000,1+j/1000$ whose sum is at most $221B$.
Their contributions are at least $1/((1000+i)(1000+j))$.
The [integer check](checks/test_active_pairs.py) verifies
$\Phi(B)>(1+5\cdot10^{-8})k_0(k_0-1)$ for $k_0$ one below
each entry.

## 4. Conditional first and second counts

Use any fixed mark size $j\ge2$ and a bounded nonnegative
coefficient $C(T,U)$ for sets of that size. The coefficient,
budget and assignment to the direct test or to a partition
in (5) may depend on the exponents in $T,U$. We require
piecewise continuity on finitely many polytopes with boundary
of measure zero in the limiting variables. This includes all
the rules below. A vanishing coefficient needs no assignment.
Write
$$
 P=\left[\sum_T C(T,U)\right],\qquad
 R=\left[\sum_T C(T,U)\frac{J_B(T,A)}{\Phi(B)}\right].
$$
The second quantity counts two further distinct primes.
The estimates are joint over the marked primes. In particular
there is no assertion of an asymptotic for each fixed product.

Let $d\nu(U)$ be the sum of the size-ordered product
measures for the two possible lengths $i=2,3$ on $u_1<\cdots<u_i$,
$u_1>1/6,\ \sum u_k=1$. The density in the first $i-1$
coordinates is $1/\prod u_k$. Its total mass is
$H=h_2(6)+h_3(6)$ by the
[product density calculation](ROUGH_CHANGES.md#3-which-products-must-be-subtracted).
Put
$$
 M=\frac{e^{-\gamma}}{z}\int d\nu(U)
      \int_{z<t_1<\cdots<t_j\le6/25}
              C(T,U)\prod_{\ell=1}^j\frac{dt_\ell}{t_\ell}.
$$
With $\epsilon=2\cdot10^{-8}$ we claim
$$
      (1-\epsilon)M-o(1)\le P,R\le(1+\epsilon)M+o(1).           \tag{9}
$$

### Distribution on the marked products

Before sieving, the condition on $m$ is exactly
$$
 m\equiv2\pmod{d\,\prod_{p\in T}p}
 \quad\text{or}\quad
 m\equiv2\pmod{d\,rs\,\prod_{p\in T}p},                         \tag{10}
$$
where $d$ is an odd sieve divisor through $X^{0.041}$ with
prime factors at most $Z$. Here products use the actual primes.
A marked prime forces $n$ composite since it is smaller than
$\sqrt X-2$ for large $X$. We impose the exact two or three
prime factors on $m$ throughout. Even sieve divisors are
unnecessary since $m$ is odd.

For the direct test use
[the product estimate (8)](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products).
At each modulus the multiplicity is bounded in terms of $j$,
since the prime factors above $Z$ give the marks in at most
$(j+2)!$ orders, with $d$ then determined.

For (5), take the prime of exponent $u$ as the first variable
of [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20),
and the product of all remaining prime slots of $m$ as the
second. The three modulus groups are the first two groups of
$T$ and the third one multiplied by $d$ and, for $R$, by $rs$.
Thus $\log_X Q_1,\log_X Q_2,\log_X Q_3$ are bounded by
$x,y,v+B+0.041$, respectively, up to the box widths. The first
variable has exponent $u$. The inequalities in (5) give
(4.15) of that paper with room for a fixed positive margin.
The prime factor satisfies the required Siegel–Walfisz condition
as in [the short factor argument](HIT_SPLITS.md#2-why-the-short-factor-matters).
The remaining product has bounded multiplicity. There is no
free prime test on the quotient of $n$.

For clarity, the following limiting procedure separates the
coefficients.

* First discard $m<X/L^{20}$, at cost $o(1)$ in the original
  sifted counts since the number of marked primes is bounded.
  Partition the exponent slots of $T$, the slots of $U$, and
  the two extra primes when present into boxes of a fixed
  small mesh. Bound the nonnegative coefficients from above
  and below inside each box. The condition $l+h\le B$ is
  included in the box partition for $R$. On a boundary box
  keep the prescribed assignment of one point of the region
  for an upper bound on that region, using the full box.
  The fixed margins allow this. Use only interior boxes
  for the lower bound. Boundary boxes contribute vanishing
  model mass as the mesh tends to zero.
* Inside these boxes use multiplicative intervals of ratio
  $1+\eta$ for the slots of $m$, with inner and outer boxes
  at the product endpoints. The extra limiting mass is
  $O(\eta)$ for fixed mesh. Subdivide the first variable,
  remaining product and modulus groups further into dyadic
  ranges. The scale of the convolution has logarithm
  $L+O(\log L)$. The weights of each modulus group are
  bounded after collecting equal products, since $d$ can
  be recovered from the small factors and the other slots
  have bounded multiplicity. This works also for an empty
  group of product one. The number of subboxes is
  polylogarithmic. Apply the signed distribution bound
  with fixed residue $2$ on each box.
* Repetitions across marked slots can be discarded. In (10)
  with the **product** modulus they require a square of
  a prime above $Z$ dividing $n$. Similarly repeated slots
  of $m$ require a square above $X^{1/6}$ in prime base.
  The resulting errors even with the sieve divisor sums
  are $O(X^{1-z+o(1)})$ before normalization by the divisor
  bound. In the model they cost a reciprocal square sum
  times logarithmic factors. A common prime of the modulus
  and $m$ can likewise be discarded in the principal term.
  For each $m$ the summed reciprocal totient over such
  moduli is $O(L^{O(1)}\sum_{p\mid m}1/(p-1))$.
  There is no such prime in an actual reduced class.

These steps justify the distribution estimate for the odd
linear sieve weights of either sign. Take $X$ to infinity
first, then let $\eta$ and the exponent mesh tend to zero.
In particular the dependence of the choice of $B$ on $U$
does not require a separate arbitrary coefficient for every
modulus and every neighbor.

### Main terms and the sign of the error

Apply the dimension-one linear sieve through $Z$ at level
$X^{9z}<X^{0.041}$, with density $1/(p-1)$ at odd primes.
The product of the sieve densities is asymptotic to
$S e^{-\gamma}/(zL)$. For the marked slots the reciprocal
totients have the same limits as the reciprocal prime sums.
This gives the integral defining $M$. The two further slots
are ordered and supply exactly $\Phi(B)$ before division.
Thus both estimates in (9) have the same main term, with
lower and upper factors $f_{\rm lin}(9),F_{\rm lin}(9)$.

By the [linear sieve equations](JOINT_COUNTS.md#small-primes-and-the-main-terms)
these factors bracket one and have difference
$2e^\gamma\rho(8)/9$, where $\rho$ is Dickman's function.
The identity $y\rho(y)=\int_{y-1}^y\rho(v)\,dv$ and decreasing
$\rho$ give an upper sum. On a mesh of width $1/N$ start with
ones through index $N$ and at $i>N$ use the sum of the previous
$N$ entries divided by $i$, rounding upward. At $N=1000$
this gives $4\rho(8)/9<2\cdot10^{-8}$, proving (9) since
$e^\gamma<2$.

Consequently
$$
 -o(1)\le (1+5\cdot10^{-8})R-P
                 \le 91\cdot10^{-9}M+o(1).                    \tag{11}
$$
For $C=c$ the larger marked exponent is above $0.1$,
so $M\le221H\log(2.4)\log(0.24\cdot221)$.
Use $H<2.2932$, $\log(2.4)<0.88$ and $\log(0.24\cdot221)<4$.
This proves (8). No cancellation between independent samples
or assertion of independence of the two integers is involved.

## 5. Iteration and a restriction involving both factorizations

A set $T$ of size at least four is eligible if the direct test
or (5) works for $B=0.011$, now allowing **any** partition
of $T$. Choose its largest available budget on the same list,
and break ties as before. Let $\mathcal D(U)$ be the family
of eligible sets. Starting from (7), for $4\le j\le220$ put
$$
 w_j(A,U)= w_{j-1}(A,U)-
   \sum_{\substack{T\subseteq A,\ |T|=j\\ T\in\mathcal D(U)}}
     (w_{j-1}(T,U))_+ K(T,A,U).                                 \tag{12}
$$
The coefficient is evaluated on $T$ alone with the actual $U$.
This is a finite function of those exponents even if $T$ cannot
itself be the complete active list of an integer on the sample.
At each stage it is bounded and piecewise continuous on a finite
partition by linear inequalities. In fact (3) is piecewise affine,
and after fixing the count and budget in (6) the update uses
only sums, constant factors and positive parts. Hence (11)
proves, one stage at a time,
$$
 Q_X\le [w_3]+o(1)\le [w_{220}]+o(1).                           \tag{13}
$$
The upper errors in (11) involve different masses at each step.
We do not sum them to claim the $0.00017$ precision for (13).

A set of size $j$ has just one subset of that size, itself.
If eligible it therefore changes to $\min(w_{j-1},0)$ since
$J_B(T,T)=0$. Later updates never change a smaller set. It follows
that a positive term of $w_{220}$ requires
$$
 |A|\ge4,\qquad s(A)>0.447,\qquad
 \text{every partition of }A\text{ fails (5) at }B=0.011
                 \text{ for every }u\in U.                     \tag{14}
$$
For instance, if $s(A)\le0.54$, there cannot be **disjoint**
subsets of sums $x,y$ with
$$
 0.001\le u-x\le0.01,\qquad 0.21\le y\le0.25
$$
for any prime exponent $u$ of $m$. To see this use the
remaining sum $v=s(A)-x-y$ in (5). The last two left sides
are bounded by $2(0.54+0.052+0.01)-y$ and
$2(0.54+0.052+0.01)+3y$. This goes beyond a restriction on
the factors of $n$ alone.

As a check on the need for the iteration, four active exponents
near $0.055$ give $w_3$ near $0.38$ since every pair charge
vanishes. A remaining factor near $0.78$ is consistent with the
size condition. The fourth step removes this positive weight.
This is an example of exponent geometry, without an assertion
about the frequency of such starts at gap two.

### Why the choice of budget matters

There are exponent regions passing (14) with either sign.
Take $U=(0.49,0.51)$. No partition can pass (5) since
$2u+2\cdot0.052>0.999$. With four active exponents $0.13$
and one inactive exponent $0.48$, (7) gives
$2.48-6\cdot0.74=-1.96$ and (12) leaves this unchanged.

Now take **eight** active exponents $0.06$ and one inactive
exponent $0.52$. Interpret equal exponents as limits of
distinct slots. The original pair charges all vanish. On
subsets of sizes $4,5,6,7,8$ the initial values are
$$
                 0.76,\quad3.10,\quad7.84,\quad15.8,\quad27.8 .
$$
Each four-element subset uses $B=0.19$. Write
$F=\Phi(0.19)/(1+5\cdot10^{-8})$, so $12<F<16$ by the
table and the upper bound $\log^2(221\cdot0.19)$.
Every further pair has sum $0.12$. Therefore after step four
the value on a set of size $k$ is
$$
 w(A_k)-0.76\binom{k}{4}\left(1-\frac{(k-4)(k-5)}F\right).
$$
This is negative at five and six. At seven it is
$t=15.8-26.6(1-6/F)$. The seven-element sets are eligible
and the eight-element set is not. Hence the final value at
eight is
$$
            27.8-53.2(1-12/F)-8\max(0,t)>7.8 .
$$
For $t>0$ this equals $61-638.4/F$. Otherwise use $F<16$.

There is an alternative version of (12) that reverses this
sign. For four-element marks with all exponents in
$(0.059,0.061)$ and both neighbor exponents above $0.48$,
take $B=0.106$ instead. This always passes the direct test.
No further pair of the displayed type now contributes to
$J_B$. The five-, six- and seven-element values after step
four are negative, and the final eight-element value becomes
$27.8-53.2=-25.4$. Both conclusions persist under small
perturbations of the exponents with the size constraints.
The comparison (13) still holds by (11), since the choice
uses only the four marks and $U$. It would be invalid to
choose the better sign **after seeing the other four primes**.
The smaller budget raises the coefficient of much smaller
extra pairs. Neither calculation controls how often those
pairs occur in conjunction with all the other factors.

### An unconditional estimate on the whole eight-factor interval

For the **largest-budget rule** in (12), let $\mathcal L$ require
exactly eight active primes with all their exponents in
$[0.05,0.067]$. Allow every neighbor in $\mathcal H_6$.
Even the positive part in this interval satisfies
$$
      \limsup_X [\mathbf1_{\mathcal L}(w_{220})_+]
                           <4.2\cdot10^{-7}.
$$
Thus the preceding obstruction in exponent space has a small
absolute budget in this entire interval.

Indeed (3) vanishes on all pairs here. For a mark of size
four, five or six, the direct test always allows respectively
$B=0.19,0.106,0.04$. There are at most four, three or two
remaining primes, respectively. Hence (6) is nonnegative by
the table. For larger marks the count is zero. Every update
therefore decreases the weight or leaves it unchanged. Since
products of five active factors are above the support of $f$,
$$
 w_{220}\le w(A)\le-1+8(0.95)-28(0.866)+56(0.85)<30.
$$
This upper bound is for the original rule, before trying
the alternative smaller budget in the example.

Now switch to factoring $n$ first. Repeated primes cost
$o(1)$ and we can discard $n<X/L^{20}$. The eight active
slots leave an exponent $d=1-s(A)\in[0.464,0.6]$ in the limit.
The remaining factor is a prime or two primes above $X^{0.24}$.
The product measure of these possibilities at fixed $d$ is
$$
 \frac{1+\max(0,\log(d/0.24-1))}{d}\le\frac52.
$$
This follows by integrating the smaller exponent from $0.24$
to $d/2$ when the interval is nonempty, and using
$\log t\le t-1$ and $d\le0.6$. The density of the whole
family in units $X/L$ is at most
$(5/2)\log^8(67/50)/8!$ by the same prime product integral.

Sieve $n+2$ on this product sequence through $X^{1/6}$ at
level $X^{1/2-\delta}$. This only enlarges the sample.
The [product distribution proof](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
works verbatim with nine or ten fixed slots, all prime
intervals bounded below by $X^{0.05}$. Both convolution
groups have power length, and the loss from repetitions is
$O(X^{0.95+o(1)})$ in the summed divisor estimate. The
fixed reduced residue is now $-2$. The upper linear sieve
parameter approaches three from below, giving the factor
$2/(1/2)=4$ in the pair normalization. We obtain the claimed
bound from $30\cdot4\cdot(5/2)(0.293)^8/8!<4.2\cdot10^{-7}$.
This argument uses the entire factorization of $n$ to control
the cost of this region. It does not charge it again in (13).

### Four active primes outside the placement range

There is a second estimate using all factorizations of the
neighbor. Let $\mathcal F$ require $|A|=4$, $s(A)>0.48$
and failure of (5) for every partition of $A$ even with
$B=0$. This includes **every** four-prime active set with
$s(A)>0.5825$. Indeed adding three times the second
inequality of (5) to the third gives
$u+y+v+0.041\le0.6245$ at $B=0$ and $x\le u-0.001$.

For this region we obtain
$$
          \limsup_X [\mathbf1_{\mathcal F}(w_{220})_+]
                              <0.000053 .
$$
No pair correction can use both remaining primes in $J_B$.
If it could, their sum would be at most $B$, and including
them in the third group would give a placement with $B=0$,
or the direct bound $s(A)\le0.458$. Thus every $K$ in (7)
equals one, and (12) leaves the value unchanged.

Write $S_1=\sum_{a\in A}f(a)$ and $G=\sum_{\{a,b\}} f(a+b)$.
Every triple sum exceeds $0.24$, giving $w(A)=S_1-1-G$.
We may discard repetitions and $n<X/L^{20}$ as before.
At least one inactive prime must be present since the four
active ones multiply to at most $X^{0.96}$. Thus $s(A)<0.76$,
and some $a\le0.2$.

* If two exponents $a,b$ are at most $0.2$, apply the
  two-factor bound to their pair and the affine bound in
  Section 2 to the four pairs joining them to the other two
  exponents. The affine bounds together contribute at least
  $S_1-4/3-(2/3)\sum_{\rm cross} f(a_i+a_j)-4(0.2)/6$.
  The sum of the five charges exceeds $w(A)$ since
  $f(a)+f(b)\ge1.6>4/3+4(0.2)/6$.
* Otherwise let $a$ be the only exponent through $0.2$ and
  write $b,c,d$ for the other three. Put
  $D_1=f(b)+f(c)+f(d)=14.4-20(b+c+d)$.
  All pairs have sum above $0.2$. Use the affine bound
  first on the three pairs containing $a$, then separately
  on all six pairs. Subtracting these lower bounds from $w(A)$
  and dropping the remaining nonpositive multiples of the
  pair values gives
  $$
     w_{220}\le\min\left(\frac{D_1-1+a}{2},
                          \frac{1+a-D_1}{2}\right)
              =\frac{a-|D_1-1|}{2}.
  $$
  Positivity requires $|D_1-1|<a$. As $b+c+d<0.76-a$,
  this implies $20a-0.8<1+a$, or $a<1.8/19<0.095$.

For example, the active exponents $(0.08,0.223,0.223,0.223)$
and the inactive exponent $0.251$ give limiting weight
$0.03$ in this region. The three equal slots may be perturbed.

In the last case there is just one inactive prime, since the
three large active primes already use more than $0.6$. With
$b,c$ fixed, the integral of $(a-|D_1-1|)_+/2$ over the whole
$d$-line is $a^2/40$. Bound $1/d\le5$ and the reciprocal
inactive exponent by $1/0.24$. Apply the same reversed
upper sieve as for eight factors, now with five prime slots,
using exponent boxes for the weight. The smallest exponent
is bounded below by $z$ and the three large active slots
can be permuted in $3!$ ways. The resulting upper constant is
$$
 \frac{4}{6}\frac{5}{0.24}\log^2(1.2)
       \int_0^{0.095}\frac{a^2}{40}\frac{da}{a}
          <0.000053 .
$$
This leaves the four-factor portion of (14) with
$0.447<s(A)\le0.48$, or with a placement at $B=0$
that disappears at $B=0.011$. It also leaves higher
factor counts outside the preceding eight-factor estimate.

## 6. A numerical improvement

Here we return to the **original** sum. The previous
[upper integral (7)](JOINT_COUNTS.md#upper-bound-from-the-three-largest-factors)
bounded $N_6$ by first sieving $m$ with $m-2$ prime up to
$X^{2/15}$ and then subtracting the first losses through
$X^{1/6}$. In this section $p,q$ are divisors of $m$ in the
sieve, distinct from the marks on $n$ in Sections 2–5.
The letters $a,b$ now denote $\lambda(p),\lambda(q)$.

### Apply Buchstab's identity a second time

Use
$$
 \frac2{15}\le a\le\frac16,\quad
 \ell=\min\left(\frac{3a+8}{14},\frac{7-6a}{10}\right),
 \quad b_0=\frac{5/8-a}{4},\quad b_0\le b\le a .
$$
Let $S_p(y)$ count $p\mid m$ with no prime below $X^y$
dividing $m$, normalized by $SX/L^2$, keeping $m-2$ prime.
Use $S_{pq}(b)$ for the analogous count with $pq\mid m$.
The exact subtraction at the least factor gives
$$
    S_p(a)=S_p(b_0)-\sum_{X^{b_0}\le q<p} S_{pq}(b).
$$
Use the lower sieve at the old total level $\ell$ on the first
term. It uses a subset of the same allowable prime range as in
[the original distribution proof](JOINT_COUNTS.md#3-checking-the-distribution-input).
On the second term we can use an upper sieve at the larger
total level
$$
 \begin{aligned}
 \theta(t)&=\min((1+t)/2,(2-3t)/2),\\
 r(a,b)&=\max\left(\ell,\theta(a+b),
         \min\left(\frac{3a+8}{14},\frac{5+3(b-a)}8\right)\right).
 \end{aligned}                                                 \tag{15}
$$
This takes advantage of knowing the **second** exponent $b$.

### Check the placements

In the upper sieve with $p,q$ prescribed, every decreasing
list with at least one further large prime of exponent $c$
has $a+b+3c\le r$ by the first upper test on the remaining
slots. The list starting with $p,q$ belongs to the upper
support since $3a<r$ and the parity of the tests is unchanged.
Lists of length two, with the separate small factor, are
below the square-root level. The option $\ell$ follows
from the old placement argument. The option $\theta(a+b)$,
when it improves $\ell$, is case (i) with $a+b$ in
[Pascadi's proof of Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).

For the last option of (15) take $r\ge\ell$ equal to that
option. Write $u=(2-2r)/3$, $v=2r-1$. We have
$$
 2v-u\le a,\qquad b\ge a+v-u,\qquad
 2a+u\le r<3u-a,\qquad a<v,\qquad 2b<1-r.
$$
The second inequality uses the new dependence on $b$.
The others follow from $3/5\le r\le(3a+8)/14$ and the
interval for $a$. The four placement cases now suffice.

* If $c\le u-v$, use (iv).
* Otherwise $a+c\ge v$. If $a+b\le u$, use (i) with $a+b$.
* If $a+c\le u$ and $a+b>u$, use (ii) with $a+c$ since
  $a+2b+c\le u+2a\le r$.
* Otherwise $b+c>b+u-a\ge v$. If $b+c>u$ then
  $a+b+3c>3u-a>r$, impossible. Use (iii) with $b+c$
  since $2a+b+c\le 2a+u\le r$.

As in the original proof, these are limiting levels. Use a
fine fixed mesh in $a,b$, approach each level from below,
and keep a separate small-prime factor inside the margin.
One may omit a small interval next to $a=1/6$ in the lower
estimate on $S_p(a)$ and then take its length to zero. This
avoids equality in $2a+u\le r$. The signed prime distribution
argument and removal of the small factor are exactly
[the ones for the labelled list](JOINT_COUNTS.md#from-placement-to-a-signed-prime-estimate),
now with two prescribed leading primes. There are boundedly
many possible ordered choices of these primes per integer
since both exponents are bounded away from zero. The upper
weight at residual level $r-a-b$ uses primes below $q$.
The lower weight at level $\ell-a$ uses primes below
$X^{b_0}$, so its support after prefixing $p$ satisfies
the previous tests. Approximate the moving cutoffs from
both sides by the endpoints of the mesh cells.

### Integral and certified gain

The lower sieve parameter $(\ell-a)/b_0$ lies in $[2,4]$,
and both upper parameters $(\ell-a-b)/b,(r-a-b)/b$ lie
in $[1,3]$. Thus the lower integrand per $da/a$ is
$$
 \frac{2}{\ell-a}\log\left(\frac{\ell-a}{b_0}-1\right)
     -\int_{b_0}^a\frac{2}{r-a-b}\frac{db}{b}.
$$
With $r=\ell$, integration gives
$2\log(\ell/a-2)/(\ell-a)$, the old integrand.
Consequently the amount we may **subtract** from the
old upper bound is
$$
 G=\int_{2/15}^{1/6}\int_{b_0}^a
      \frac{2(r-\ell)}{(\ell-a-b)(r-a-b)}
          \frac{db\,da}{ab}>0.00177.                          \tag{16}
$$
The check uses complete mesh squares of side $1/30000$
inside the domain. For a lower sum take an upper bound
on $\ell$ and lower bounds on both new options in (15).
Skip the square if neither improves that upper bound.
This is valid because the difference of the reciprocal
denominators increases with $r$ and decreases with $\ell$.
Then use the lower corner for $a+b$ in both denominators
and the upper corner for $ab$. The outward sum exceeds
$0.0017798$.

Use [the earlier enclosures](MOBIUS_TAIL.md#7-numerical-status-and-verification)
$3.5411$ for the old upper integral and $H>2.29311$.
As $B_6\le N_6$ and $\mathcal E_X(D)=B_6-H+o(1)$,
$$
 \limsup_X B_6<3.53933,\qquad
 \limsup_X\mathcal E_X(D)<3.5411-0.00177-2.29311=1.24622 .
$$
This proves (1). The gain (16) is a distribution improvement
on the sieve of $m$ with $n$ prime. It does not estimate
the signs in (12).

## 7. Remaining estimate and verification

One sufficient condition from (2) and (13) is
$$
                      \limsup_X [w_{220}]\le0.570499 .         \tag{17}
$$
Alternatively the two regional estimates allow the test
$$
       \limsup_X [\mathbf1_{(\mathcal F\cup\mathcal L)^c} w_{220}]
                                      \le0.570445 .
$$
Indeed $0.570445+0.000053+0.00000042+0.000001<0.5705$.
This uses the largest-budget rule. All positive terms in
either test satisfy (14). The negative
terms, including those outside (14), may be kept. The
identity of the neighbor's prime factors enters both the
weight and the exclusion test. The next issue is whether
the remaining configurations with no acceptable partition
have enough negative weight to offset the positive terms.
Their bound does not follow from (9), which was used only
with coefficients depending on the marked subset and $U$.

[ActivePairs.lean](BitstringSieve/ActivePairs.lean) checks
23 finite results. These include the three-factor inequality,
the sign and cost of the moment comparison, the induction on
eligible subsets, the extra placement cases and the final
arithmetic. The [checks](checks/test_active_pairs.py) include
outward sums for the Dickman bound, the extra-prime budgets
and (16). The previous numerical inputs are checked in
[test_mobius_tail.py](checks/test_mobius_tail.py).
The progression estimates, limiting sieve arguments and
numerical integration are outside Lean.
