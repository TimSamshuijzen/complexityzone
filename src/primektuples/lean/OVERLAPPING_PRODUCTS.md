# Several compensating products on the same integer

For the [signed sum on composite neighbors](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites)
I get
$$
 \boxed{\limsup_X B_6<3.51162,\qquad
        \limsup_X\mathcal E_X(D)<1.21851.}                     \tag{1}
$$
This improves $1.23375$ by a [third Buchstab subtraction](#6-a-third-buchstab-subtraction).
The target $0.5705$ remains open.

A [test using only two or three factors on each side](#7-a-test-on-two-short-factorizations-with-unit-weights)
would suffice. The normalized count exceeds $4.0065$ in the
limit and needs to reach $5.9252$ for this test.

The calculation with several compensating products has three
separate conclusions.

* For the original direct rule, in a specified family **between
  39.64% and 39.92%** of repayment weight occurs with at least
  two different products from the same family on one integer.
  Five or more choices account for less than **0.69% of this
  repeated weight**. We use both factorizations to count the
  unions of up to five products.
* There is a different rule for which the **entire absolute
  contribution** of starts with multiple repayments is below
  $10^{-28}$ in the limit. The bound can be made arbitrarily
  small. Every positive weight requires a repayment. This uses
  a new pointwise inequality for any number of active primes.
* Even knowing the incidence constraints on **all** the subsets
  of both factor lists, together with the linear sieve bounds
  on marked unions, leaves a parity ambiguity. We exhibit a
  measure on the two lists with a signed score above $0.92559$
  that passes these tests. This is a limitation on the information
  used in the argument. It gives no counterexample for integers
  with difference two.

## 1. Counting replacements of one prime

Keep the [notation and rounding](ADAPTIVE_BUDGET.md#1-sample-and-weights).
Write $n=m-2$, $L=\log X$, $S=2C_2$, $z=1/221$, $Z=X^z$ and
$\lambda(p)=\log p/L$. Brackets denote sums multiplied by $L^2/(SX)$
over composite $n$ with least prime above $Z$ and $m$ a squarefree
product of **exactly two or three primes** above $X^{1/6}$ in
$[\sqrt X,X]$. We may take $n$ squarefree and $m\ge X/L^{20}$
up to $o(1)$ for each fixed choice of the weights below.
The active set $A$ consists of the prime factors of $n$ in
$(Z,X^{0.24}]$. Use $s$ for the sum of exponents and $\bar s$ for
the sum after rounding each exponent up in steps of $10^{-7}$.
The first bin ends at $h=0.0045249$.

Start with **all** [direct extensions](ADAPTIVE_BUDGET.md#4-normalization-and-cost-of-the-new-weights).
For a marked pair $T$ of exponents $a<b$ take
$$
 0.13<a<b\le0.178,\quad b>0.165.
$$
The smallest exponent of $m$ must be in $[0.18,0.20)$ and, for
triples, the second in $[0.20,0.39)$. Every pair in this region
has charge at least $0.644$ and uses reserve $d_H=0.0474$.
Every direct repayment uses $r=3$ or 4 additional primes with
$$
      0.4516-h<\bar s(T\cup R)\le0.4516 .
$$

### A family with a common part

Let $J=(z,0.0075]$. Prescribe $r-1$ of the extra primes outside
$J$ as follows.

* For $r=3$ take one exponent in $(0.0075,0.043]$.
* For $r=4$ take two in $(0.0075,0.0285]$ as an unordered pair.
* In both cases choose the last exponent outside $J$ to make
  the common part $K$ (the pair and all $r-1$ primes) satisfy
  $0.4425502<\bar s(K)\le0.4441$.

The last exponent is the unique largest one among the extras.
Its rounded value exceeds $0.043$ or $0.0285$, respectively, and
is below $0.142$. The available interval has length above $0.00154$.
Any prime on $n$ with exponent in $J$ completes this $K$ to a
direct repayment, since $0.4425502+2h=0.4516$.
A labelled repayment in this family determines its common part
by deleting its unique extra slot in $J$.

Let $Y$ count **all** prime divisors of $n$ in $J$. For each $K$
there are $Y$ different completing products. Write $P$ for the
sum of these repayments, $R_2$ for the part with $Y\ge2$ and $R_5$
for the part with $Y\ge5$. Each uses the original weight
$\alpha_H C(T)/\Psi_{\rm dir}(T)$ per product. The denominator
includes **every** direct extension of the mark. An integer can
have several different $K$'s. The following proportions refer to
repayments with their own common part.

### The union fits even for five choices

The simultaneous divisor condition for $j$ distinct choices is
divisibility by $K$ times those $j$ primes, with $K$ occurring
once. This union is too long for the direct estimate as soon
as there are two choices. But for $1\le j\le5$ its rounded
exponent $s'$ is at most $0.4441+5(0.0075)=0.4816$.
In [the neighboring placement (4)](ADAPTIVE_BUDGET.md#testing-a-list-of-factors)
use $x=\bar b,\ y=\bar a,\ v=s'-x-y$. Then
$$
 \begin{aligned}
 x+0.001&\le0.179<0.18,\\
 2u_++y+2(v+d_H)&\le0.40+2(0.4816+0.0474)-0.13-2(0.165)=0.998,\\
 2u_++5y+2(v+d_H)&\le0.40+2(0.4816+0.0474)+3(0.178)-2(0.165)
                     <1.999 .
 \end{aligned}
$$
Thus the same prime of the actual $m$ supplies the distribution
estimate for the entire union. There is no assumption of
independence between different repayments on $n$.

Let $M$ be the model mass of the common parts, including the
weight per product and the factor $e^{-\gamma}/z$. In other words,
integrate over the prescribed profiles of $m$ with the ordered
product measure $d\nu$, and over the slots of $K$ with measures
$dt/t$, dividing by two for the unordered pair when present.
Put $\mu=\log(0.0075/z)$, $\epsilon=8\cdot10^{-11}$.
Write $P_j$ for the weighted count with $Y$ replaced by
$(Y)_j=Y(Y-1)\cdots(Y-j+1)$. Applying
[the marked product estimate](ADAPTIVE_BUDGET.md#comparing-the-two-terms-for-each-reserve)
to these **ordered** choices gives
$$
       (1-\epsilon)M\mu^j-o(1)\le P_j
          \le(1+\epsilon)M\mu^j+o(1),\qquad 1\le j\le5.         \tag{2}
$$
Here $P=P_1$. No sieve condition on any other prime above $Z$
is needed.

For $U(y)=(y)_2-(y)_3/2+(y)_4/6$, inclusion and exclusion
after designating one choice gives
$$
  U(y)-(y)_5/24\le y\mathbf1_{y\ge2}\le U(y),\qquad
  y\mathbf1_{y\ge5}\le (y)_5/24.
$$
Use $0.50531<\mu<0.50532$ in (2). In units of $M$ the
respective intervals for $P,R_2$ are inside
$(0.50530,0.50533)$ and $(0.200315,0.20171)$, and $R_5/M$
is below $0.001374$, with strict limiting margins. Consequently
$$
 \boxed{\quad 0.3964<\liminf R_2/P\le\limsup R_2/P<0.3992,
        \qquad \limsup R_5/R_2<0.0069 .\quad}                  \tag{3}
$$

### Lower bound for the repeated mass

The profile measure exceeds $0.125+27(0.02)(0.19)$ by integrating
the semiprime density $1/(u(1-u))$ and using the lower bound 27
for the triple density. The triple rectangle is ordered because
the third exponent exceeds $0.41$ in the interior. With
$e^{-\gamma}>1/2$ the pair and profile mass before dividing by
$\Psi_{\rm dir}$ exceeds
$$
 \frac{221}{2}\big(0.125+27(0.02)(0.19)\big)0.644
       \big(0.238(0.075)+0.075^2/2\big)>0.3346 .
$$
Here the two logarithms are $\log(0.165/0.13)$ and
$\log(0.178/0.165)$.

For any allowed direct $R$, $0.091<s(R)\le0.1566$ including
the possible rounding loss. Insert $1=\sum_{i\in R}t_i/s(R)$ in
the integral for $\Psi_{\rm dir}$. The indicated slot has its
reciprocal cancelled and its interval has length at most $h$.
Each other slot has mass below $\log(0.1566/z)<3.55$. Hence
$$
 \Psi_{\rm dir}\le\frac{0.004525}{0.091}
       \left(\frac{3.55^2}2+\frac{3.55^3}6\right)<0.685 .
$$
Integrating the remaining slots of $K$ gives
$$
 M>\frac{0.3346}{0.685}\frac{0.00154}{0.142}
      \left(1.74+\frac{1.33^2}2\right),
 \qquad \boxed{\liminf R_2>0.00278.}                           \tag{4}
$$
The two logs here are $\log(0.043/0.0075)$ and
$\log(0.0285/0.0075)$. This proves an actual overlap for the old
rule. It would be incorrect to subtract (4) from the signed sum.
Every choice figured in the normalization of the original charge.

## 2. A nonnegative deficit for every number of prime factors

We next construct weights for which the cost of multiple repayments
can be made arbitrarily small. We need a pointwise inequality
independent of how the repayments are chosen. Recall
$$
 f(t)=20(0.24-t)_+-19(0.2-t)_+,\qquad
 w(A)=-\sum_{B\subseteq A}(-1)^{|B|} f(s(B)).
$$
For $a\le b$ use [the pair charge](ACTIVE_PAIRS.md#2-a-charge-covering-two-and-three-active-factors)
$c(a,b)$ with the following increment,
$$
 C(\{a,b\})=c(a,b)+\frac a4\mathbf1_{a\le0.2<b}.
$$
For triples, singletons and the empty set put $C=0$.
For **each** set $T$ of size at least four, take its own two
smallest exponents $a,b$, put $j=|T|-2,\ t=s(T)-a-b$, and define
$$
 \begin{aligned}
 D_{a,b}(t)&=f(t)-f(a+t)-f(b+t)+f(a+b+t),\\
 C(T)&=\big(-(-1)^jD_{a,b}(t)\big)_+ .
 \end{aligned}                                                 \tag{5}
$$
There is no recursion in these charges. Every $C$ lies in $[0,1]$.
For pairs this follows as in the [four-factor calculation](ADAPTIVE_BUDGET.md#2-four-factors-and-the-extra-pair-charge)
since on the extra branch $c\le0.8$. For other marks the two
first differences being subtracted both lie in $[0,1]$.

A charged pair still has $0.2<s(T)<67/150$. Every other
charged set satisfies the stronger restriction
$$
                  0.2<s(T)<0.4.                              \tag{6}
$$
The lower bound follows from linearity. For $j=2$ a positive
charge needs $D_{a,b}(t)<0$, impossible when $t\ge0.2$ by
convexity of $f$ on that half-line. Thus $s(T)\le2t<0.4$.
For $j\ge3$ we need $t<0.24$, and $a+b\le2t/3$.

Write $P(A)=\sum_{T\subseteq A} C(T)$, reusing $P$ only from
here on. At full size we have
$$
                    G(A)=P(A)-w(A)\ge0.                       \tag{7}
$$

### Two small factors

Let the two smallest slots of the whole set be $a\le b\le0.2$.
Group the alternating sum by the inclusion of these two primes,
$$
 w(A)=-\sum_{B\subseteq A\setminus\{a,b\}}
                   (-1)^{|B|}D_{a,b}(s(B)).
$$
The empty term is at most $c(a,b)$. Every term on two or more
other slots is bounded by the charge on those slots with $a,b$
adjoined. For a singleton $t\ge b$ we have
$$
             D_{a,b}(t)\le c(a,t)+c(b,t).
$$
Indeed, if $a+b+t\le0.24$, then $a+b\le0.16$. Both $w(a,b)$
and $c(a,b)$ vanish, so use the three-factor inequality. Otherwise
$f(a+b+t)=0$. Add the two affine bounds
$c(x,t)\ge (f(x)+f(t))/2-1/3-2f(x+t)/3-0.2/6$
for $x=a,b$ and use $f(a),f(b)\ge0.8$. The indicated charges
are all distinct, proving (7).

### At most one small factor

At sizes zero to three use the original inequalities, including
$w(\varnothing)=-1$. At size four all triple values vanish
when the second exponent exceeds $0.2$. At least one exponent
is through $0.2$, since four active primes multiply to at most
$X^{0.96}$, leaving an inactive prime above $X^{0.24}$.
The [one-small-factor argument](ADAPTIVE_BUDGET.md#when-all-triple-values-vanish)
applies with room to spare.

At size five there must be exactly one $a\le0.2$, and no
larger size is possible with at most one such slot. Put
$D_1=\sum_{t\ne a} f(t)$ and $V=\sum_{t\ne a}f(a+t)$.
Then $w=D_1-a-V$. Summing the affine bound for the four
pairs containing $a$ and including $a/4$ on each gives
$P-w\ge 2/3-D_1/2+V/3$. Summing over all ten gives
$P-w\ge D_1-4/3+V/3$. One of these bounds is nonnegative.
The change from $a/6$ matters. At $(0.108,0.223,0.223,0.223,0.223)$
the old pair charges fall short while the new ones suffice.
The example persists under small perturbations maintaining
the total.

## 3. Separating different repayments

Use the [extension construction](ADAPTIVE_BUDGET.md#existence-of-short-extensions)
with either placement rule and charges (5) and the new pair fees.
The support (6) guarantees eligibility of all the non-pair marks.
Use $d_L=0.0383$ only for pairs above $0.437$ and $d_H$ otherwise.
The rules give at least three extra primes for pairs and at least
one for the other marks. There are at most four extras per mark.
Use the same $\alpha_d=1+1.1\epsilon_d$ with
$\epsilon_L=10^{-7}$, $\epsilon_H=8\cdot10^{-11}$.

We refine the **selection** of extensions, keeping the original
rounding for the placement tests. Fix $\eta=10^{-100}$. All
partitions are fixed before taking $X$ to infinity.

1. Refine the original bins into intervals of mass at most $\eta$
   for $dt/t$. A type consists of a neighbor profile and the
   multiset of refined bins of the marked set $T$. The rules
   and reserve are fixed by these data.
2. For each type with possible positive charge, choose one
   allowed extension list of original bins. For each extra
   slot of this list reserve a nonempty subinterval of its
   bin, of positive mass. Make all reserved intervals pairwise
   disjoint across types and slots, with their union $E$ of
   mass at most $\eta$. This is possible since the number of
   types and slots is finite and each original bin has
   positive length.
3. Accept exactly one prime in each slot **of the extension
   being selected**. Other primes of $n$ are unrestricted.
   Thus two actual primes in one interval give two possible
   choices when all the other slots are filled. Put $\Psi$
   equal to the product of the interval masses for the type.
   The unordered integral equals this product since the
   disjoint intervals specify the assignment.

Let $N$ count the selected pairs $(T,R)$ with $C(T)>0$ on $n$,
including all different choices of $T$, and set
$$
       B=\sum_{(T,R)}\frac{\alpha_d C(T)}{\Psi(T,U)},
           \qquad W=B-G .                                    \tag{8}
$$
This notation for $B$ denotes the repayment on one integer.
A positive $W$ requires $N\ge1$, hence at least five active
primes and a terminal list. By the marked product estimate,
with $M_L,M_H$ the two model masses of the new charges as in
[the normalization proof](ADAPTIVE_BUDGET.md#comparing-the-two-terms-for-each-reserve),
$$
 \begin{aligned}
 M_*&=M_L+M_H=\frac{H e^{-\gamma}}z
      \sum_{j=2}^{220}\frac1{j!}\int_{(z,0.24]^j}
                        C(T)\prod_{i=1}^j\frac{dt_i}{t_i},\\
 \limsup |[P]-M_*|&\le0.00000434,\\
 -o(1)\le [W]-[w]&\le0.0000096+o(1).                         \tag{9}
 \end{aligned}
$$
Here $H=h_2(6)+h_3(6)$. Indeed $M_L<21$ as before and
$M_H\le221H e^4<28000$ since all charges are at most one.
The errors are bounded by $\sum_d\epsilon_d M_d$ and $2.2$
times that quantity respectively. The same proof applies with
the additional finite subdivisions. For each type the integrals
over the extra primes cancel $\Psi$ exactly. There is no limit
interchange with a partition depending on $X$.

### What two payments force

Fix a labelled payment $(T,R)$ and suppose a different payment
$(V,W')$ occurs on the same integer. At least one of the following
events must occur.

* A prime of $T$ lies in $E$.
* A prime outside $T\cup R$ lies in $E$.
* A prime outside $T\cup R$ lies in a refined bin of $T$.

Indeed if the first two fail, $W'\subseteq R$. Taking just one
prime of $W'$ identifies the type by disjointness. Thus the
two extensions have the same size, so $W'=R$. The marks then
have the same multiset of bins. As they differ and $V$ avoids
$R$, a new prime in a bin of $T$ is necessary. This argument
also handles two different decompositions of the very same
product.

### A bound after normalizing the weights

Use the [reverse sieve on the factors of $n$](ADAPTIVE_BUDGET.md#reverse-the-sieve),
with factor four and fewer than 2000 possible profiles. We need
the full density $F_z(D)$ of products of primes above $Z$ on
a simplex of total exponent $D>0$, with unordered factorials.
It vanishes for $D<z$. For $D>z$ it satisfies
$$
        D F_z(D)=1+\int_z^{D-z} F_z(v)\,dv,\qquad
                   F_z(D)\le1/z=221,                          \tag{10}
$$
taking an empty integral as zero. Insert $D=\sum t_i$ and
eliminate the indicated slot. The term 1 represents a single
prime. Induction on intervals of length $z$ proves the bound.
Endpoint values in integrals do not matter.

After removing $T\cup R$ the remaining exponent exceeds $0.4$
by the [placement limit](ADAPTIVE_BUDGET.md#testing-a-list-of-factors).
It still exceeds $0.16$ upon removing one additional active
prime. Thus each of the three events can be bounded by (10).
For $j=|T|$ the first event costs at most
$j\eta\,4^{j-1}/j!$ in the mark integral. The other two cost
at most $(1+j)\eta\,4^j/j!$ by designating one more prime in
the residual product. The reciprocal cost for that prime is
integrated over $E$ or the bins of $T$. Using the whole
extension integral in each bound cancels $\Psi$ **before**
summing over the marks. Therefore
$$
 \begin{aligned}
 \limsup [B\mathbf1_{N\ge2}]
    &\le4\cdot2000\cdot1.000001\cdot221\cdot6e^4\eta<10^{-90},\\
 \limsup [G\mathbf1_{N\ge1}]
    &\le4\cdot221\cdot2^{221}\eta<10^{-29}.
 \end{aligned}                                                 \tag{11}
$$
For the second inequality we need only one prime anywhere in
$E$ and $G\le2^{|A|+1}\le2^{221}$. There is no profile
dependence in $G$ or $E$. In particular
$$
        \boxed{\limsup [\,|W|\mathbf1_{N\ge2}]<10^{-28}.}       \tag{12}
$$
A count of starts alone would not have justified (12).
The individual payments in (8) can be very large. The first
line of (11) controls their total with full normalization.
Equations (3) and (12) concern different rules. Neither
estimate can be used to delete a term in the other rule.

## 4. A lower bound that would suffice

Write $G_0=[G\mathbf1_{N=0}]$. We have isolated **all** the
positive terms except for (12) on starts with a single payment.
Their total payment is already known to the precision of (9).
The amount of negative weight available elsewhere is the issue.
Specifically
$$
    [P]-G_0-10^{-29}-o(1)\le [w]\le [P]-G_0 .
$$
Combining this with (9) and the [smoothed comparison](ADAPTIVE_BUDGET.md#1-sample-and-weights)
gives the following two bounds,
$$
 \begin{aligned}
   \liminf G_0&\ge M_*-1.218516 &&\text{by (1)},\\
   \liminf G_0&\ge M_*-0.570494 &&\text{would suffice}.         \tag{13}
 \end{aligned}
$$
The second line would give
$\limsup\mathcal E_X(D)\le0.570494+0.00000434+0.000001<0.5705$.
This uses the original charge sum $[P]$ directly, so the error
from increasing the repayments is unnecessary. The first line
does not establish the second one.

## 5. A limitation of estimates for unions of marked products

Here is a test of what could follow even from many more versions
of (2). The [earlier comparison with labels](JOINT_COUNTS.md#5-how-far-can-divisor-counts-alone-go)
kept only the factorization of $m$. Now keep the complete
factor lists on both sides, in the space of limiting exponents.

For $y>0$ let $\sigma_y$ be the measure on unordered lists
$V$ with entries $>y$ summing to one. For each length $k$
use the weight $1/k!$ times $1/\prod v_i$ in the first
$k-1$ coordinates with the last fixed by the sum. The
one-entry list has mass one. Write $\chi(V)=(-1)^{|V|}$.
Take the positive measure
$$
       (1-\chi(V)\chi(U))\,d\sigma_z(V)\,d\sigma_{1/6}(U).     \tag{14}
$$
Here $V$ represents $n$ and $U$ represents $m$. Restrict to
$|U|=2,3$ for the problem at hand, and exclude $|V|=1$ for
brackets over composites. In particular a prime on the left
has mass $2h_2(6)$ with the restricted neighbor, and the two
one-entry lists have joint mass zero.

### Every incidence pattern uses just one union

One can prescribe arbitrary labelled subsets of $V$ including
their intersections. Break ties by using distinct slot labels.
For terms depending only on those slots and the full $U$, first
collect their union $T$. The remaining slots have total
$D=1-s(T)$. Factoring the measure leaves $\prod_{i\in T}dt_i/t_i$
with the usual symmetry factors. There is no penalty for shared
primes beyond taking the union. For a fixed $U$ and fixed mark
length, the density for the unmarked slots is twice either
the odd or the even sum of simplex densities. When $D/z>1$
these are, respectively,
$$
     \frac{e^{-\gamma}}z F_{\rm lin}(D/z),\qquad
     \frac{e^{-\gamma}}z f_{\rm lin}(D/z).                     \tag{15}
$$
This follows by scaling the remaining slots by $z$ in
[the simplex definitions (6) and (7) of the linear sieve](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
For any sieve reserve $d\le D$ with $d/z>1$, both values lie in
the linear sieve interval at $d/z$ by monotonicity. Thus (14)
passes the marked upper and lower bounds even with either
neighbor length separate and arbitrary nonnegative tests on
accessible unions. The empty mark here includes prime starts.
Every nonempty accessible active mark leaves at least one
further factor.

It also passes the reverse upper bound used in (10)–(12).
For fixed $V$ the mass of the restricted $U$ is either
$2h_2(6)$ or $2h_3(6)$, both below four. It respects the
pointwise incidence restrictions because each outcome is
a single pair of complete lists. These statements concern
limiting inequalities for exponent statistics. They impose
neither exact integer addition nor a formula for the
discrepancy of a long progression at the shift two.

### The signed score in this measure

On the sample **including** the prime starts, let $V_0=-w$,
so prime starts have value one. Let $I$ be its integral against
(14) with the restricted $U$. Then $|I-H|<2\cdot10^{-6}$.
To see this without an assumption about the behavior of the
model, compare with the actual sum of $V_0$ including prime
starts. That sum is $B_6-[w]+o(1)$ and differs from $H$ by
at most $10^{-6}+o(1)$ by [the signed identity](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites)
and the smoothed comparison.

Expand $V_0$ in marks, including the empty mark. All their sums
are at most $0.24$. For the actual sum use the direct progression
estimate with reserve $0.2$, giving total exponent at most
$0.44$. For (14) use (15). Both bounds for each nonnegative
term have the same main mass and the same sieve interval at
$0.2/z=44.2$. The gap is at most $4/43!$ by
$F_{\rm lin}(s)-f_{\rm lin}(s)=2e^\gamma\rho(s-1)/s$
and $\rho(v)\le1/\lfloor v\rfloor!$ from its integral recursion.
The sum of absolute main masses is at most $221H e^4$. Thus the
possible difference is far below $10^{-6}$, proving the claimed
bound for $I$.

Removing prime starts now gives the model's composite score
$$
                 2h_2(6)-I>0.92559,                           \tag{16}
$$
since $h_2(6)>1.6094$ and $H<2.2932$. By (9) its $G_0$ is
at most $M_*+0.00000434-0.92559$. Thus even eliminating
simultaneous payments to arbitrary precision cannot by itself
give the second line of (13) from these tests. A promising
additional statistic would distinguish the **parity of the
number of unmarked prime factors** for the actual shift of
two, conditional on the marked union and on the two different
lengths of $U$. The extreme correlation in (14) keeps that
parity completely determined even when the sieve intervals
in (15) are extremely narrow.

## 6. A third Buchstab subtraction

This section proves (1) independently of the redistribution.
Here the prescribed primes divide $m$ and $m-2$ is prime.
Return to [the second subtraction](ADAPTIVE_BUDGET.md#7-widening-the-second-buchstab-integral)
with
$$
 \begin{aligned}
 &1/10\le a\le1/6,\qquad (5/8-a)/6\le b\le a,\\
 &\theta(x)=\min((1+x)/2,(2-3x)/2),\\
 &\ell=\max(3/5,\min((3a+8)/14,(7-6a)/10)),\\
 &r=\max(\ell,\theta(a+b),\min((3a+8)/14,(5+3(b-a))/8)).
 \end{aligned}
$$
In the upper bound for $N_6$ the count $S_{pq}(b)$ has a
**positive** sign. Instead of bounding it in one step, use
$c_0=(5/8-a-b)/5\le b$ and write
$$
 S_{pq}(b)=S_{pq}(c_0)-
       \sum_{X^{c_0}\le l<q} S_{pql}(c),\qquad c=\lambda(l).
$$
Here $l$ runs over primes and the argument of $S$ excludes
prime factors of $m$ strictly below the indicated power of $X$.
Equality conventions at a fixed boundary cost $o(1)$.
The identity assigns each lost start to its **least** prime.

### A larger level for the lower term

Use the old upper level $r$ at $c_0$. For the subtraction take
$$
         u=\max(r,\theta(a+c),\theta(b+c)).
$$
The new choices pair the third prime with either of the
other two. Put $t=a+b$ and let
$$
  L(v,c)=
   \begin{cases}
     0 & v\le t+3c,\\
     \displaystyle\frac{2\log((v-t)/c-2)}{v-t-c}
                  & v>t+3c .
   \end{cases}
$$
When positive this is the lower linear sieve at residual
level $v-t-c$ per $da\,db\,dc/(abc)$. Its parameter is in
$(2,4]$ since $v\le5/8$ and $c\ge c_0$. Use zero otherwise.

To verify the level, suppose $v>t+3c$. Prefixing three
decreasing primes $p,q,l$ to a lower Rosser list gives
an upper list at total level $v$. The first two odd tests
are $3a<v$ and $a+b+3c<v$ and the remaining tests change
parity as required. In particular the list is in the
well-factorable support. At $v=r$ the
[previous placement argument](ACTIVE_PAIRS.md#check-the-placements)
applies. For an improvement use $v=u>r\ge3/5$. If the
winning exponent sum is $x=a+c$ or $b+c$, then
$$
       2u-1\le x\le(2-2u)/3,\qquad
       x+2b\le x+2a\le(2-2u)/3+1/3<u .
$$
These are precisely the placement tests (ii) and (iii),
respectively, in [Pascadi, proof of Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).
Also $a\le1/6<(2-2u)/3$ since $u\le5/8$.
The estimates apply to the sum of the signed errors over
the prescribed primes. Use the same
[separation into boxes and small-prime estimate](JOINT_COUNTS.md#from-placement-to-a-signed-prime-estimate)
with three labelled slots. Their exponents are bounded away
from zero, so the number of ordered triples per integer is
bounded. The lower weight is taken on primes below $l$.
On a compact interior cell take a slightly smaller total level,
retaining $t+3c<v$ when using a positive lower bound. Omit
boundary strips for the lower sum, then send their widths to
zero. This also handles equality at the maximum of two options.

### Recovering the previous estimate before taking the gain

Let $F_*=F_{\rm lin}/(2e^\gamma)$, $f_*=f_{\rm lin}/(2e^\gamma)$.
On $c_0\le c\le b$ we have $1<(r-t)/c\le5$. The
[linear sieve equations](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)
give
$$
 \frac{d}{dc}\left(\frac{2}{c}F_*\left(\frac{r-t}{c}\right)\right)
       =-\frac{2}{c^2}f_*\left(\frac{r-t-c}{c}\right)
       =-\frac{L(r,c)}{c}.
$$
Thus the starting upper estimate at $c_0$ minus the lower
estimate with level $r$ gives exactly the previous upper
integrand at $b$. We may subtract the **additional** amount
$$
 G_3=\int_{1/10}^{1/6}\int_{(5/8-a)/6}^a\int_{c_0}^b
        \big(L(u,c)-L(r,c)\big)\frac{dc\,db\,da}{abc}.          \tag{17}
$$

### Outward lower sum

For $v\ge t+3c$ put $x=(v-t)/c-2$ and $D(x)=1+1/x-\log x$.
Then $1\le x\le3$, $D$ is positive and decreasing and
$$
                 \partial_v L(v,c)=\frac{2D(x)}{(v-t-c)^2}
$$
with a right derivative at the lower endpoint. This proves
nonnegativity of the integrand, including on omitted cells.

Use complete cubes with lower corner $(i,j,k)/n$, $n=3600$,
in the domain of (17). On each take an upper bound on
$\max(r,t+3c)$ and a lower bound on
$\max(\theta(a+c),\theta(b+c))$, using the unfavorable
endpoint in each affine expression. The upper endpoint for
$t+3c$ is $(i+j+3k+5)/n$. Discard any nonpositive level
interval. For each of four equal subintervals of the remaining
level range, evaluate $D$ at the right level endpoint and
the **lower** cube corner, which maximizes $x$. Round $x$ up
to a mesh of width $1/4000$ and use the upper logarithm in
the subtraction. Integrate the reciprocal square exactly
using the same lower cube corner. For $1/(abc)$ use the upper
corner. All the rounding in the sum is downward.

The [integer calculation](checks/test_overlapping_products.py)
uses 2,881,509 contributing cubes, giving $G_3>0.01524$.
Subtract once from the previous upper estimate for $N_6$.
Using $B_6\le N_6$, $H>2.29311$ and
$\mathcal E_X(D)=B_6-H+o(1)$ gives
$$
  \limsup B_6<3.52686-0.01524=3.51162,\qquad
  \limsup\mathcal E_X(D)<3.51162-2.29311=1.21851 .
$$

## 7. A test on two short factorizations with unit weights

The parity obstruction suggests retaining the complete
factorization of the unmarked cofactor. Here is a sufficient
test which only needs **two or three primes on each side**.
The primes involved are much larger than $Z$.

Let $C_{ij}$ count starts with $n$ squarefree with exactly $i$
prime factors above $X^{3/20}$ and no others, and $m=n+2$
squarefree with exactly $j$ prime factors above $X^{1/6}$ and
no others. Keep the same size restriction and normalization
$L^2/(SX)$. Write
$$
     C_*=C_{22}+C_{23}+C_{32}+C_{33}.
$$
Then
$$
 \boxed{\quad
   \liminf C_*>4.0065,\qquad
   \liminf C_*\ge5.9252\ \Longrightarrow\
             \limsup\mathcal E_X(D)<0.5705 .\quad}              \tag{18}
$$
This criterion avoids any weight depending on the number of
marked products. The value in the product measure **without**
the parity factor in (14) is
$H(h_2(20/3)+h_3(20/3))>5.9654$. This is a benchmark only.
A lower bound of this size for actual integers remains open.

### Sieve the other way

Keep $m\in\mathcal H_6$ and impose only the exclusion of primes
through $X^{3/20}$ from $n=m-2$. Denote this total by $T$,
including prime $n$. Then
$$
     T=B_6+C_*+\sum_{i=4}^6(C_{i2}+C_{i3})+o(1).
$$
There cannot be seven factors and repeated primes cost $o(1)$.
Split $m$ according to its smallest exponent $u$. Its mass
on $u\le1/3$ is $H-\log 2$, since $u>1/3$ can occur only
for a semiprime and has measure $du/(u(1-u))$ through $1/2$.

For $u\le1/3$ take the smallest prime of $m$ as the convolution
variable of length $N=X^{u+o(1)}$. We may apply the placements
from the sieve on prime starts directly to this convolution,
now at residue **$2$**. In detail the smallest slot is a
prime sequence with the rough support and Siegel–Walfisz
property in [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20).
The other one or two primes have bounded product multiplicity.
Separate ordered slots, product cutoffs and the Rosser support
as in the [marked box argument](ACTIVE_PAIRS.md#distribution-on-the-marked-products)
and [the labelled list proof](JOINT_COUNTS.md#from-placement-to-a-signed-prime-estimate).
All placements there work throughout $X^{2\delta}\le N\le
X^{1/3+\delta}$ for a sufficiently small fixed margin $\delta$.
There is no need to decompose a prime indicator on the
other side. Small primes are separated before the placements
as in [the main-term argument](JOINT_COUNTS.md#small-primes-and-the-main-terms).
Here all primes in $m$ even exceed the sieve cutoff, so
coprimality with the sieve moduli is automatic.

For $1/3<u<1/2$ use total level
$$
                v(u)=\min((2+3u)/5,1-u).
$$
Indeed, shrink the level by $100\delta$ on sufficiently fine
cells and put the factors of a well-factorable list greedily
in two groups of exponent capacities $u-2\delta$ and
$v-u-60\delta$. If the next prime fits neither, the product
already placed times its square exceeds the level, violating
the well-factorable support. With the third group empty the
limiting inequalities of (4.15) of the same proposition reduce
to $u+v\le1$ and $5v-3u\le2$. The margins absorb the small
factor in the first group. This argument uses (4.15) directly
for $u>1/3$. Work on compact subintervals, using the ordinary
level approaching $1/2$ for a strip at the endpoint and then
letting the strip shrink. The two-group argument also covers
lower weights with cutoff exponent $3/20$, since the initial
square test holds. In these estimates take the minimum level
on a cell up to the stated margin, then send the mesh and
margin to zero.

### Upper count and sufficient constant

For $1/2\le v\le5/8$ put
$$
 A(v)=\frac{2}{v}\left(1+\int_0^{(20/3)v-3}
                        \frac{\log(1+x)}{2+x}\,dx\right).
$$
This is the upper sieve constant through $X^{3/20}$. For
$u\le1/3$ begin at level $3/5$. Retain the gain $0.00615$
from the [second subtraction](ADAPTIVE_BUDGET.md#outward-rounding)
on $1/10\le a\le2/15$ and the gain $0.00551$ from (17)
restricted to $a\le3/20$. Those two changes are successive.
On $2/15<a\le3/20$ we also use the level $r$ in forming
the baseline for (17), discarding its nonnegative gain over
$3/5$ in the numerical bound. The differential identities
in the two computations recover the constant-level upper
sieve with endpoint $3/20$ before the gains. The prescribed
primes in these subtractions now divide $n$.

The outward sums give
$$
 \begin{aligned}
 A(3/5)&<3.824102,\qquad H-\log 2<1.600053,\\
 \int_{1/3}^{1/2} A(v(u))\frac{du}{u(1-u)}&<2.688595,\\
 \limsup T &\le (H-\log 2)(A(3/5)-0.00615-0.00551)
               +\int_{1/3}^{1/2} A(v(u))\frac{du}{u(1-u)}
                 <8.7888 .
 \end{aligned}
$$
Use a right sum for the increasing logarithmic integrand on a
mesh of width $1/12000$, rounding the upper limit up. In the
outer integral use the smaller endpoint level ($A$ decreases
by the upper sieve equation) and the left endpoint for the
reciprocal density. Now $\mathcal E_X(D)=B_6-H+o(1)$ and
$8.7888-5.9252-2.29311<0.5705$ give the implication in (18).

### Unconditional lower count

For $u\le1/3$ start at $X^{1/8}$ and take the ordinary lower
sieve at level approaching $1/2$, giving $4\log 3$ per unit
profile mass. Subtract the least-prime losses on
$1/8\le a\le3/20$ with the upper level $(1+a)/2$ from
[the first-prime placement](JOINT_COUNTS.md#the-two-ranges-of-the-largest-factor).
That placement still works down to $1/8$ by the same
well-factorable square tests and $\theta(a)=(1+a)/2$.
The upper integrand is $4/(a(1-a))$ multiplied by
$$
    1+\int_0^{((1-a)/(2a)-3)_+}\frac{\log(1+x)}{2+x}\,dx .
$$
The extra integral is supported through $1/7$. Its upper
limit on $[1/8,1/7]$ is convex, hence bounded by the line
from $1/2$ to zero. The integral is at most the square of
that line divided by four. Since $4/(a(1-a))\le256/7$ there,
the extra cost is at most $(256/7)/(16\cdot3\cdot56)$.
The constant part of the loss is $4\log(21/17)$.
Thus a lower constant on this profile range is
$$
            L_0=4\log(17/7)-\frac{256}{7\cdot16\cdot3\cdot56}.
$$
For $1/3<u\le2/5$ take level $3/5$ in the two-group
placement, giving $L_1=(10/3)\log 3$. For $2/5<u\le1/2$
the ordinary level approaching $1/2$ gives $L_2=4\log(7/3)$.

The remaining lists of length four to six on $n$ cost at most
$4\sum_{i=4}^6 h_i(20/3)+o(1)$ by the reverse sieve at the
sixth root, factoring $n$ and relaxing $m$ to a rough number.
The sum of densities is below $0.14159$ by the
[ordered density recurrence](ROUGH_CHANGES.md#3-which-products-must-be-subtracted)
at mesh $1/60000$. Applying (1) now gives
$$
 \liminf C_*\ge (H-\log 2)L_0+\log(4/3)L_1+\log(3/2)L_2
                  -3.51162-4(0.14159)>4.0065 .
$$

### Why equal parities must be represented

For $C_{23}$ fix the three-prime $m$ and use the upper bound
$A(3/5)$ on $n$. For $C_{32}$ fix the three-prime $n$ and
use the sixth-root upper sieve constant $3.546$ on $m$ at
the same level. In both cases the smallest convolution slot
is available through $1/3$. In the second direction a slot
of $n$ can be below the sieve cutoff. As in the
[marked product argument](ACTIVE_PAIRS.md#distribution-on-the-marked-products)
the omitted coprimality terms in the main sum cost $o(1)$
since every such slot exceeds $X^{3/20}$. Consequently
$$
 \limsup(C_{23}+C_{32})
       \le 3.825 h_3(6)+3.546 h_3(20/3)<5.69 .
$$
Here $h_3(6)<0.6838$ and $h_3(20/3)<0.8669$. To reach
$5.9252$ by this route one therefore needs at least $0.2352$
in $\liminf(C_{22}+C_{33})$. This is a necessary part of
the **sufficient test**, and is not sufficient by itself.
The comparison (14) gives exactly zero to both of these
counts. A first step toward (18) would be a positive lower
bound at gap two for pairs of semiprimes together with pairs
of three-prime products, retaining the two specified cutoffs.

The [same-parity calculation](SAME_PARITY.md) improves (18)'s
unconditional lower bound to $4.1375$ and the mixed upper bound
to $5.6512$. It also gives a positive count with one unique
prime marked and a criterion for the three-prime pairs involving
only the signs of individual primes in a specified interval.

## 8. Verification

[OverlappingProducts.lean](BitstringSieve/OverlappingProducts.lean)
checks 28 finite lemmas. They include the expansion over a
power set, the support and bounds for the second differences,
the five-factor case, the incidence restriction on two
payments, the five-choice placement and multiplicity bounds,
the parity interval, third-prime placement and threshold
arithmetic. The [checks](checks/test_overlapping_products.py)
cover the moment inequalities, marked volume, numerical
margins, sample lists, the integral in (17) and the bounds in (18). The distribution
theorems, limiting estimates, comparison measure and quadrature
are outside Lean.
