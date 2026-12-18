# Adapting the divisor budget to the neighboring primes

The target $\limsup\mathcal E_X(D)\le0.5705$ in
[the joint count, equation (15)](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites)
remains open. We get the following unconditional estimates.

* The [numerical upper bound](#7-widening-the-second-buchstab-integral)
  decreases from $1.24622$ to **$1.23375$**. This uses a wider
  second Buchstab integral and the changing upper sieve function.
* In the signed calculation on two composite neighbors, a single
  correction makes **all terms with at most four active primes
  nonpositive** at full size. It also excludes larger sets if
  another prime fits in a divisor estimate using the neighbor.
* A compensating term is now placed only on a set that cannot
  receive another correction. This breaks the chain of repeated
  charges in [the previous iteration](ACTIVE_PAIRS.md#5-iteration-and-a-restriction-involving-both-factorizations).
  We bound the change in the signed sum on **five or more**
  active primes between any two allowed budget rules by
  $0.000045+o(1)$. The rules include the direct one and the one
  using both factorizations. In [one explicit region](#a-disjoint-transfer-of-more-than-one-normalized-unit)
  the rules place over $1.04$ units each on disjoint marked
  products, while the two totals differ by less than
  $2\cdot10^{-9}$ in the limit.
* The **absolute** contribution of at least 49 active primes
  is below $10^{-6}$ in the limit. The remaining test in
  [Section 8](#8-what-remains) needs cancellation between
  counts with 5 through 48 active primes and the nonpositive
  terms on smaller sets.

The comparison between budgets is a bound on a difference.
It does not bound the signed sum on all sets with five or
more active primes by $0.000045$. Section 5 gives the precise
accounting of what was transferred to them.

The [follow-up on overlapping products](OVERLAPPING_PRODUCTS.md)
counts up to five replacements for a common set of prime factors.
It also gives an alternative rule with arbitrarily small
multiple-payment cost and lowers the numerical upper bound to
$1.21851$ by a third Buchstab subtraction.

## 1. Sample and weights

Use $n=de$, $m=n+2$, $L=\log X$, $S=2C_2$, $\lambda(p)=\log(p)/L$,
$z=1/221$ and $Z=X^z$. Keep the **exact** factorization of $m$
as a squarefree product of two or three primes above $X^{1/6}$,
with $\sqrt X\le m\le X$. Let $U$ record their exponents in
increasing order. As in [the active prime calculation](ACTIVE_PAIRS.md#1-the-starting-sum),
put
$$
 [G]=\frac{L^2}{SX}\sum_{\substack{m\in\mathcal H_6,\ n=m-2\\
                      n\ {\rm composite},\ P^-(n)>Z}}G(n,m).
$$
The active set $A$ consists of the distinct primes of $n$
with exponents in $(z,0.24]$. We also write $A$ for the list
of their exponents, retaining distinct slots. Put
$$
 \begin{aligned}
 s(T)&=\sum_{a\in T}a,\qquad
 f(t)=20(0.24-t)_+-19(0.2-t)_+,\\
 w(A)&=-\sum_{T\subseteq A}(-1)^{|T|}f(s(T)),\qquad Q_X=[w].
 \end{aligned}
$$
[The smoothed comparison](MOBIUS_TAIL.md#6-removing-the-small-prime-factors)
gives, for any fixed $0<t<1/2$ and $D=X^t$,
$$
             \limsup|\mathcal E_X(D)-Q_X|<10^{-6}.             \tag{1}
$$
All new weights below are bounded by absolute constants, possibly
large. We can work throughout on $m\ge X/L^{20}$ with squarefree
$n$. The discarded terms cost $o(1)$ since any repeated prime of
$n$ exceeds $Z$. There are at most 220 active factors.

## 2. Four factors and the extra pair charge

Use the [previous pair coefficient](ACTIVE_PAIRS.md#2-a-charge-covering-two-and-three-active-factors)
$c(a,b)$. Explicitly, with $p=f(a)+f(b)$ and $g=f(a+b)$,
$$
 c(a,b)=\mathbf1_{a+b>0.2}\max(0,p-1-g,p/2-1/3-2g/3).
$$
For $a\le b$ increase it slightly across the first knot,
$$
     C(\{a,b\})=c(a,b)+\frac{a}{6}\mathbf1_{a\le0.2<b}.         \tag{2}
$$
It is at most one. On the extra branch $p\le1.8$ and
$c\le0.8$. Its support still requires $0.2<a+b<67/150$.
All the earlier inequalities for two and three factors remain
true. We claim in addition that
$$
   w(A)\le\sum_{\{a,b\}\subseteq A} C(\{a,b\})
     \quad\text{if } |A|=4,\quad 0.447\le s(A)\le0.76.         \tag{3}
$$
The upper size condition is automatic here. Four active factors
alone would multiply to at most $X^{0.96}$. The inactive prime
left over has exponent above $0.24$.

### When a triple is in the support of the ramp

Write $a\le b\le c_0\le d$ for the four exponents, using $c_0$
to distinguish the third slot from the charge. Suppose
$a+b+c_0\le0.24$. Then $a+2b\le0.24$, $a\le0.08$ and $d>0.2$.
We have $c(b,d)\ge a$. Indeed if $b+d\le0.24$ the first
affine expression $p-1-g$ gives $19b$. Otherwise the second
gives at least $1/6-b/2\ge a$.

Use the three-factor inequality on $a,b,c_0$. In the terms
that involve $d$, the values at $a+b+d,a+c_0+d$ are bounded
above by those at $b+d,c_0+d$ respectively. The values at
$b+c_0+d$ and at the full sum vanish. The increase in $w$
is at most $f(d)-f(a+d)\le c(a,d)+a$. The preceding lower
bound for $c(b,d)$ pays the last $a$. This proves (3).

### When all triple values vanish

Write $P=\sum f(a_i)$ and $G=\sum_{i<j}f(a_i+a_j)$, so
$w=P-1-G$. If two factors have exponents through $0.2$, the
[five-pair argument](ACTIVE_PAIRS.md#four-active-primes-outside-the-placement-range)
applies. It uses only the vanishing of the triple values.
In detail, for the pair of those two factors use $p-1-g$,
and for their four cross pairs use
$c\ge p/2-1/3-2g/3-l(a_i+a_j)/6$,
where $l(v)=v\mathbf1_{v\le0.2}$. The sum suffices since
$1.6>4/3+4(0.2)/6$.

Otherwise exactly one exponent $a$ is through $0.2$ by the
upper bound on the total. Write $D_1=P-f(a)$. Applying the
second affine bound to the three pairs containing $a$ gives
$w-\sum c\le (D_1-1+a)/2$. Applying it to all six gives
$w-\sum c\le(1+a-D_1)/2$. In both cases the remaining
multiples of pair values are nonpositive. Taking the minimum
gives at most $a/2$, exactly the increase in (2) over three
pairs. This proves (3) without a remaining four-factor
exception. For example, $(0.08,0.223,0.223,0.223)$ now
gives $-0.01$ after the pair charges, compared with $0.03$
before the increase.

## 3. Where the compensating terms go

We use a finite partition so that a possible extension has
positive volume, uniformly for a fixed choice of the partition.
The partition is for the proof. The number of cells can be large.

### Testing a list of factors

Round each active exponent **up** to the next multiple of
$\Delta=10^{-7}$, keeping an exact multiple unchanged. The
first bin has upper endpoint $h=0.0045249$. Write $\bar s$ for
the sum of the rounded exponents. For the neighbor use the
profile $P_U=(\lfloor100u\rfloor:u\in U)$, including its length.
A slot of this profile gives lower and upper endpoints
$u_-,u_+$ of width $0.01$. The two reserves for the small-prime
sieve are
$$
                 d_L=0.0383,\qquad d_H=0.0474 .
$$
A list $T$ **fits** at reserve $d$ if either
$\bar s(T)+d\le0.499$, or there is a partition into three
groups of rounded sums $x,y,v$ and a neighbor slot with
$$
       x+0.001\le u_-,\qquad
       2u_++y+2(v+d)\le0.999,\qquad
       2u_++5y+2(v+d)\le1.999.                                 \tag{4}
$$
For the direct rule use just the first test. The adaptive rule
allows (4) for any slot. One can also fix a subset of the slots
for each profile. Keep the same rule for all lists with that
profile. In particular removing entries preserves a fit.
In (4), three times the middle inequality plus the last gives
$\bar s(T)+d\le0.6235$ using the first inequality.

Call a list **eligible** if it fits with one additional
first-bin slot at $d_H$. Otherwise call it **terminal**.
Supersets of a terminal set are terminal. Every list of size
at most 220 with $s(T)\le0.447$ is eligible by
$$
       0.447+220\Delta+h+d_H<0.499 .
$$
One example of the dependence on $m$ is the pair of exponents
$0.14,0.15$. With the direct test only, 35 extra first-bin
slots fit at $d_H$. A neighbor slot $[0.18,0.19)$ allows
60 such slots. Put $0.14$ in the first group and $0.15$ in
the second, and distribute the extra slots as $(8,22,30)$.
Both a semiprime and a three-prime neighbor can supply this
interval. The balanced profile $(49,50)$ gives only the direct
test. The tests use the factors of the same $m$ throughout.

### Which sets are charged?

For a pair use (2), and for all sizes other than two start
with zero. In order of increasing size $4\le j\le220$ set
$$
    C(T)=\mathbf1_{T\ {\rm eligible}}
        \left(w(T)-\sum_{B\subsetneq T} C(B)\right)_+,
              \qquad |T|=j .                                  \tag{5}
$$
The dependence on $P_U$ is suppressed. No compensation appears
in (5). To justify that omission, for each $T$ with $C(T)>0$
we will allow repayments only when the list containing it
is terminal. Every subset of an eligible list is eligible.

Use reserve $d_L$ only for pairs of exponent sum above $0.437$.
All other charges use $d_H$. Every charged set has $s(T)>0.2$,
since the alternating sum of a linear function is zero on two
or more factors when the whole sum is through $0.2$.

### Existence of short extensions

For a pair at its assigned reserve, three additional first-bin
slots always fit by the direct test. The two inequalities are
$$
  67/150+2\Delta+3h+d_L<0.499,\qquad
  0.437+2\Delta+3h+d_H<0.499.
$$
For an eligible set of size at least four, one extra slot fits
by definition. Add as many first-bin slots as possible at the
assigned reserve, allowing all placements again each time.
The resulting list is terminal since its reserve is at most
$d_H$. In a successful placement the added exponent sum is
at most $0.6235-0.0383-0.2=0.3852$.

Merge the extra slots within each of the three groups in blocks
of at most 53, taking blocks of 53 first. For the direct test
one group suffices. A block of 53 has exponent $53h<0.24$
and two such blocks would exceed $0.3852$. Thus at most four
blocks result. Split a block again if necessary to retain at
least three blocks for a pair. This merging cannot restore
eligibility. Any placement of the merged list with one more
first-bin slot could be expanded into one for the original
list with that extra slot. Each merged label is a bin upper
endpoint, and each bin has positive length inside $(z,0.24]$.

Consequently there is at least one family of extensions $R$
such that
$$
 \begin{gathered}
   3\le |R|\le4\quad (|T|=2),\qquad
   1\le |R|\le4\quad (|T|\ge4),\\
   T\cup R\text{ fits at the assigned reserve and is terminal}.
 \end{gathered}                                                \tag{6}
$$
The example above with 60 extra slots can use three groups of
respective extra exponents $8h,22h,30h$. For the profile $(18,81)$ the second slot
cannot serve in (4).
For the first slot $x$ is one of $0,0.14,0.15$ plus a multiple
of $h$ and is at most $0.179$, hence at most $0.15+6h$.
Then $\bar s+d_H\le0.6245-(0.19-x)$ rules out 61. This is a
capacity calculation, without an assertion of an asymptotic
for particular primes.

## 4. Normalization and cost of the new weights

Take all the extensions in (6). More generally one may use
any nonempty selection of their bin lists depending only on
the bins of $T$, the reserve and $P_U$. Use unordered sets of
extra primes and let
$$
 \begin{aligned}
 \Psi(T,U)&=\sum_{r=1}^4\frac1{r!}
       \int_{(z,0.24]^r}\mathbf1_{R\ {\rm selected}}
                        \prod_{i=1}^r\frac{db_i}{b_i},\\
 J(T,A,U)&=\#\{R\subseteq A\setminus T:R\ {\rm selected}\}.
 \end{aligned}
$$
In the integral the slots are labelled and the test is
symmetric. By (6), $\Psi$ is positive. Its reciprocal has a
uniform bound because the grid, profiles and lengths are
finite. The proof of the tail estimate below avoids paying
that potentially large bound.

Put $\epsilon_L=10^{-7}$, $\epsilon_H=8\cdot10^{-11}$ and
$\alpha_d=1+1.1\epsilon_d$ with the matching reserve. Define
$$
 \begin{aligned}
 W(A,U)= w(A)&-\sum_{T\subseteq A} C(T)\\
       &+\sum_{T\subseteq A} C(T)\alpha_d\,
                                  \frac{J(T,A,U)}{\Psi(T,U)} .
 \end{aligned}                                                 \tag{7}
$$
All sums omit zero coefficients. No prime may be used twice
in a marked set and its extension.

The last line vanishes on eligible sets, since containing a
terminal subset forces the entire set to be terminal. Thus
(5) makes the result nonpositive on all eligible sets of
size at least four. That line also vanishes for $|A|\le4$
by the minimum lengths in (6). Use the two- and three-prime
inequalities and (3) for the other sets of these sizes.
In particular
$$
     W(A,U)>0\quad\Longrightarrow\quad
     |A|\ge5,\quad s(A)>0.447,\quad A\text{ is terminal}.       \tag{8}
$$
As throughout, the full-size restriction is understood.

### Comparing the two terms for each reserve

For fixed reserve $d$ let $P_d=[\sum C(T)]$ and
$R_d=[\sum C(T)J/\Psi]$ over that reserve only. Let $d\nu(U)$
be the size-ordered two- and three-prime measures from
[the marked product calculation](ACTIVE_PAIRS.md#4-conditional-first-and-second-counts),
of total mass $H<2.2932$. The common model mass is
$$
 M_d=\frac{e^{-\gamma}}z
      \int d\nu(U)\sum_{j=2}^{220}\frac{1}{j!}
          \int_{(z,0.24]^j}\!\mathbf1_{\text{reserve }d}
                      C(T)\prod_{i=1}^j\frac{da_i}{a_i}.
$$
With $s_d=221d$ and $f_{\rm lin},F_{\rm lin}$ the lower
and upper linear sieve functions we have
$$
 f_{\rm lin}(s_d) M_d-o(1)\le P_d,R_d
                      \le F_{\rm lin}(s_d) M_d+o(1).           \tag{9}
$$

Here is how the earlier distribution argument extends.

* For $P_d$ the marked product fits by deletion from a
  successful extension. For $R_d$ impose the divisibility
  by the full product of $T\cup R$. In both estimates work
  on the factored $m$ sequence and sieve $n=m-2$ at the
  primes through $Z$, with odd sieve divisors $b\le X^d$.
  The class is $m\equiv2$ modulo the marked product times
  $b$. The marked primes are all above $Z$.
* For the direct test, the modulus is at most $X^{0.499}$.
  Use [the prime product distribution estimate](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products).
  For (4), put the prime in the chosen slot of $U$ first in
  the convolution, and put $b$ with the third group of the
  marked factors. This gives (4.15) of
  [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20),
  with a fixed margin. For each nonempty bin region choose
  one placement, resolving ties by the slot order. Multiple
  placements do not multiply the weight.
* Apply the [box argument for the signed errors](ACTIVE_PAIRS.md#distribution-on-the-marked-products)
  inside each cell. The new coefficients are bounded,
  piecewise continuous functions of the exponents on a finite
  partition. The finescale boxes are needed for $C$ even
  though the fit tests are constant on the original bins.
  One may take labelled slots throughout and divide by $j!$
  and $r!$ respectively. After forming the groups the number
  of representations is bounded in terms of these lengths.
  If a prime slot repeats, the product modulus forces a square
  on $n$, costing $O(X^{1-z+o(1)})$ in the unnormalized
  divisor sums. Equalities of two limiting variables have
  measure zero. Distinct primes in the same bin are allowed.
* Finally the marked factors have reciprocal totient
  densities. The extra slots contribute exactly $\Psi(T,U)$
  by integration, cancelling its divisor in (7). The common
  local product for the primes through $Z$ is asymptotic to
  $S e^{-\gamma}/(zL)$. This proves (9) using the same limiting
  order as for the earlier conditional moments.

### A uniform numerical error

The [linear sieve equations](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)
give $f_{\rm lin}\le1\le F_{\rm lin}$ and
$F_{\rm lin}(s)-f_{\rm lin}(s)=2e^\gamma\rho(s-1)/s$ for
$s\ge2$ with Dickman's $\rho$. The upper mesh recursion for
$y\rho(y)=\int_{y-1}^y\rho(v)\,dv$ at spacing $1/10000$
gives a gap at most $\epsilon_d$ at both $8.4643$ and
$10.4754$ with their respective epsilons. Thus
$|P_d-R_d|\le\epsilon_d M_d+o(1)$ and
$(1-\epsilon_d)M_d-o(1)\le R_d\le(1+\epsilon_d)M_d+o(1)$.
Consequently
$$
    -o(1)\le\alpha_d R_d-P_d
                 \le 2.2\epsilon_d M_d+o(1).                   \tag{10}
$$

At the low reserve both pair exponents exceed $0.197$ since
their sum exceeds $0.437$. Even using the bound two on (2)
gives $M_L\le221H\log^2(0.24/0.197)<21$.

For the other reserve we use cancellation inside each
alternating sum **before** bounding its magnitude. For
$j=|T|\ge2$,
$$
    |w(T)|\le b_j=\binom{j-1}{\lfloor(j-1)/2\rfloor}.
$$
Indeed $f$ is decreasing from one to zero, so it is an
average of cutoff indicators. For one cutoff pair the
subsets with and without a smallest factor $a$. The only
survivors among the remaining $j-1$ factors lie in a
half-open interval of subset sums of width $a$. None
contains another since adding a factor increases the sum
by at least $a$. Their number is at most $b_j$ by counting
maximal chains. A random permutation has at most one such
initial set, and a particular set of size $i$ has probability
$1/\binom{j-1}{i}$ of being initial.

By (5), $C(T)\le w(T)_+$ for $j\ge4$. For pairs use
$C\le1=b_2$. With $\log(0.24/z)<4$ we conclude
$$
    M_H\le221H\sum_{j=2}^{220} b_j\frac{4^j}{j!}
          <221H\cdot442<226000 .
$$
This bound works precisely because incoming repayments are
absent from (5). Summing (10) gives
$$
       \boxed{\quad -o(1)\le [W]-Q_X
                       \le 0.000045+o(1).\quad}                \tag{11}
$$

## 5. Compensation on five or more factors

Write $[\,\cdot\,]_{\le4}$ and $[\,\cdot\,]_{\ge5}$ for
restrictions by $|A|$. The actual amount moved from the small
sets is
$$
             D_X=\left[\sum_{T\subseteq A}C(T)\right]_{\le4}.
$$
It is the same under every allowed budget rule. Indeed (2)
does not depend on the rule. For a quartet of sum through
$0.447$ the direct test works. For a larger quartet the
coefficient in (5) is zero even if a placement works, by
(3). Thus $W$ agrees pointwise on all smaller sets. As (6)
prevents repayments on them,
$$
 \begin{aligned}
  [W]_{\le4}&=[w]_{\le4}-D_X,\\
  D_X-o(1)&\le [W-w]_{\ge5}\le D_X+0.000045+o(1),\\
  \left|[W_{\rm adaptive}-W_{\rm direct}]_{\ge5}\right|
       &\le0.000045+o(1).
 \end{aligned}                                                 \tag{12}
$$
For the last line both changes lie in the same interval.
In particular there is no factor two in this comparison.
The original debit $D_X$ need not be small. Keeping the
negative terms on small sets in the final estimate is
important. Estimates (11) and (12) compare signed sums
and allow the individual corrections at larger sizes to
be substantial.

### A disjoint transfer of more than one normalized unit

The small net change in (12) allows a substantial change in
**which products** receive the weight. Here is a quantitative
example on the actual arithmetic sample. Use the rule taking
all allowed extensions, first with just the direct test and
then allowing all slots in (4).

Take a pair with $0.11<a<b\le0.178$, $b>0.16$. Require the
smallest exponent of $m$ in $[0.18,0.21)$ and, for triples,
the second in $[0.21,0.39)$. In the last line of (7) keep
only contributions of these marked pairs with these neighbors,
summing over **all** starts that contain them. Call the resulting
normalized sums $R_{\rm dir}^*$ and $R_{\rm ad}^*$, including
the multiplier $\alpha_H$. Then
$$
 \liminf R_{\rm dir}^*>1.04,\qquad
 \liminf R_{\rm ad}^*>1.04,\qquad
 \limsup |R_{\rm dir}^*-R_{\rm ad}^*|<2\cdot10^{-9}.
$$
The two sets of labelled terms $(n,m,T,R)$ are disjoint.

To see disjointness, the direct rule requires
$\bar s(T\cup R)\le0.499-0.0474=0.4516$. Every such extension
is still eligible for the adaptive rule. Use $x=\bar b$,
$y=\bar a$ and put the rest, including another first-bin slot,
in the third group. Here $x+0.001\le0.179\le u_-$.
The other left sides of (4) are bounded by
$$
 \begin{aligned}
  0.42+2(0.4516+h+0.0474)-0.11-2(0.16)&<0.999,\\
  0.42+2(0.4516+h+0.0474)+3(0.178)-2(0.16)&<1.999 .
 \end{aligned}
$$
Therefore **every** adaptive repayment for these marks has
$\bar s(T\cup R)>0.4516$. An integer can contain several
extensions on either side of the separation, so disjointness
is asserted for labelled terms only.

For the size, use (9) on this region. The neighbor mass exceeds
$0.18+27(0.03)(0.18)$. The semiprime integrand is at least
$1/(0.21\cdot0.79)$ over length $0.03$. The triple integrand is
at least 27 by the arithmetic-geometric mean inequality. The
whole rectangle is inside the ordered region since the last
exponent exceeds $0.40$ in its interior. Also $C(T)\ge0.644$
since $a+b>0.27$ and $a+b\le0.356$. The mark measure is
$$
  \log(0.16/0.11)\log(0.178/0.16)
         +\tfrac12\log^2(0.178/0.16).
$$
The two logs are in $(0.374,0.375)$ and $(0.106,0.107)$
respectively. With $1/2<e^{-\gamma}<1$ the common model mass
is between $1.049$ and 24. Both repayments have the same
multiplier and the same reserve. Their difference in the limit
is bounded in absolute value by $\alpha_H\epsilon_H\cdot24$,
as claimed. The positive repayment estimate in Section 6
also shows that each rule moves more than $1.04$ units
already on starts with 5 through 48 active primes. This is
a transfer inside the signed calculation. Its two sides
cancel to the displayed precision.

## 6. An absolute bound for the large counts

Despite the possibly large values of $1/\Psi$, we can bound
the whole tail, uniformly for the rules described above,
$$
  \boxed{\quad
     \limsup [\,|W|\,]_{\ge49}<10^{-6},\qquad
     \limsup [W_+]_{\ge49}<5\cdot10^{-7}.\quad}                \tag{13}
$$

### Reverse the sieve

As in the [eight-factor bound](ACTIVE_PAIRS.md#an-unconditional-estimate-on-the-whole-eight-factor-interval),
factor $n$ first. Fix the profile of $m$ in the coefficients
and then relax its arithmetic test to absence of primes
through $X^{1/6}$ in $n+2$. For a nonnegative function of
the factor exponents of $n$, the upper bound is four times
its ordinary product integral in the limit. The linear sieve
at level approaching $1/2$ gives this constant. The same
product progression estimate applies with any fixed number
of slots, each bounded below in exponent by $z$, with the
fixed residue $-2$. Use separate labelled slots for marks,
extensions and all other factors. The product integral with
$k$ active slots and $i$ inactive slots has the factorial
divisors for each unordered group and density $1/\prod t_l$
on the simplex $\sum t_l=1$, in all but one coordinate.
Piecewise continuous tests can be enclosed by exponent boxes
as in Section 4. In particular all breakpoints involving
marked and extension slots occur with a positive residual
exponent as shown below.

We pay explicitly for the profiles in this relaxation.
For $m\ge X/L^{20}$ the sum of its exponents is in $(0.99,1]$
eventually. With three slots the first bin index runs from
16 through 33, the second from 16 through 41, and the sum of
indices is 97, 98 or 99. With two slots the first runs from
16 through 49 and the sum is 98 or 99. For the upper endpoints
use that the primes are distinct. The sum of the indices
cannot be 100 since that would require all prime exponents
to be exact multiples of $0.01$ and sum to one. In that case
two distinct primes would have equal positive powers.
Thus fewer than $18\cdot26\cdot3+34\cdot2+1<2000$ profiles
suffice.

### Integrate the remaining slots

Use $j=|T|$, $r=|R|\le4$ and let $\ell$ be the number of
remaining active slots. Take $r=0$ for the subtractions in
(7) and $j=r=0$ for $w$. We may bound $|w|$ on the whole
list by $2^k$ when needed, but for the unmarked term in
the tail we must account for its dependence on $k$.
We do this separately below.

For either marked term we have $j+\ell\ge45$ and
$D'=1-s(T)-s(R)>0.4$ by (4) or the direct test. Insert
$$
     1\le e^{20}\exp\left(-20\left(s(T)+
                        \sum_{\text{remaining active}} t_i\right)\right)
$$
on the simplex. Each free active slot with the exponential
weight has mass
$$
       \int_z^{0.24}e^{-20t}\frac{dt}{t}<2.
$$
This follows by substituting $v=221t$ and taking a left
sum from 1 to 54 at step $1/200$, bounding the exponential
above by the reciprocal of the degree-five Taylor polynomial
of $\exp(20v/221)$.

If there are $1\le i\le4$ inactive slots, eliminate one of
them at reciprocal cost at most $1/0.24$. The other inactive
slots have measure at most $\log(1/0.24)<1.5$ each.
Summing $(1/0.24)1.5^{i-1}/i!$ gives a bound of 12.
With no inactive slots, $\ell\ge1$. Insert
$1=\sum t_i/D'$ over the $\ell$ remaining slots and
eliminate the indicated slot in each term. Its reciprocal
is cancelled and its exponential is at most one. This costs
at most $3\ell\,2^{\ell-1}/\ell!$. The combined residual
bound after taking out $e^{20}$ is therefore
$$
                  (12+2\ell)\,2^\ell/\ell! .
$$

For the mark use $C(T)\le2^j$ and integrate to get
$4^j/j!$. For a repayment, all dependence on the extra slots
can now be bounded by integrating the selection indicator
over its full domain. **The sum over $r$ cancels $\Psi$**
for each marked set and each profile. There is no penalty
for a small cell or for the number of choices of $r$.
We used $j+\ell\ge45$ to make the residual bound independent
of $r$. The unordered factorials are correct since choosing
the disjoint sets of slots from a list of $k$ active primes
changes $1/k!$ to $1/(j!\,r!\,\ell!)$.

Thus for each profile the bound before the sieve factor and
the multiplier $\alpha_d$ is at most
$$
  e^{20}\sum_{v\ge45}(12+2v)\frac{6^v}{v!},
  \qquad v=j+\ell .
$$
For the unmarked term set $\ell=k$ and pay $2^k$ for
$|w|$. This gives the smaller series with $4^v$ starting
at 49 and needs no profile split. Bound it by the same
displayed series. Since the ratios from 45 on are below
$1/6$, we may use the first term times $6/5$.
For the absolute sum multiply by
$4(1+2000+2000\cdot1.000001)$. For the positive part omit
the second summand, which corresponds to nonpositive
subtractions. With $e^{20}<5\cdot10^8$ this gives (13).

## 7. Widening the second Buchstab integral

Here we bound the original signed sum independently of the
choice of $W$. Return to
[the second Buchstab subtraction](ACTIVE_PAIRS.md#6-a-numerical-improvement).
Only in this section $a,b$ are exponents of prescribed primes
dividing $m$ with $m-2$ prime. Write
$$
 \begin{aligned}
 \ell(a)&=\max(3/5,\min((3a+8)/14,(7-6a)/10)),\\
 r(a,b)&=\max\left(\ell(a), \min((1+a+b)/2,(2-3a-3b)/2),
        \min((3a+8)/14,(5+3(b-a))/8)\right).
 \end{aligned}
$$
Start the second prime at $b_*=(5/8-a)/6$ instead of
$(5/8-a)/4$. Also enlarge the first-prime range from
$[2/15,1/6]$ to $[1/10,1/6]$. On the added range
$\ell=3/5$. The inequality $b_*\le a$ holds throughout.

The lower estimate for $S_p(b_*)$ uses the same level $\ell$
and fewer sieving primes. For $b_*\le b\le a$ the upper
estimate for $S_{pq}(b)$ uses $r$. We give the checks for
extending the range, since this is the source of the gain.

* On the added outer range the direct upper sieve starts
  at $X^{1/10}$ with level approaching $X^{3/5}$, by
  [Pascadi, Theorem 1.3(ii) and Proposition 5.2](https://arxiv.org/pdf/2505.00653#page=24).
  The lower weight after prefixing $p$ belongs to the same
  upper support, since $3a<3/5$ and prefixing one prime
  changes the parity of the remaining tests. The last
  option in $r$ cannot improve $3/5$ here.
* The placement at level $\ell$ applies to the whole upper
  support after prefixing the two primes. The first test
  $3a\le\ell$ holds, and prefixing two slots preserves the
  parity of all subsequent tests.
* When the middle option improves the level, the first two
  primes have combined exponent in $[2r-1,(2-2r)/3]$.
  This is the same case (i) of
  [Pascadi, Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).
* When the last option improves the level, the
  [three-slot verification](ACTIVE_PAIRS.md#check-the-placements)
  uses $b\le a$, $b\ge a+2r-1-(2-2r)/3$ and
  $a+b+3c\le r$ for the third exponent $c$. The second
  condition follows from the value of the last option.
  No lower bound from the former cutoff is needed.
  With just two large slots use the square-root level.
  The primes being prescribed are still bounded below by
  a fixed power of $X$. Hence the margin, separation and
  small-prime arguments for these levels are unchanged.

### Keep the actual upper sieve function

Let $F_*(s)=F_{\rm lin}(s)/(2e^\gamma)$ and
$f_*(s)=f_{\rm lin}(s)/(2e^\gamma)$. The upper parameters
$(\ell-a-b)/b$ and $(r-a-b)/b$ lie in $[1,5]$. The lower
parameter $(\ell-a)/b_*$ is at most 6. For fixed $a$ the
lower integrand per $da/a$ is
$$
    \frac{2}{b_*} f_*\left(\frac{\ell-a}{b_*}\right)
      -\int_{b_*}^a \frac{2}{b} F_*\left(\frac{r-a-b}{b}\right)
                                  \frac{db}{b}.
$$
With $r=\ell$ this recovers the original integrand exactly.
Indeed the derivative of $2 f_*((\ell-a)/b)/b$ with respect
to $b$ equals $-2F_*((\ell-a-b)/b)/b^2$ by the linear
sieve equations.

For the added outer interval we must also account for the
change in the *starting* upper estimate. On this interval
the derivative of $2F_*((3/5)/a)/a$ with respect to $a$ is
$-2f_*(((3/5)-a)/a)/a^2$. Thus the upper sieve at the tenth
root minus the baseline first losses on $[1/10,2/15]$
recovers exactly the old starting upper estimate at $X^{2/15}$.
There is no cost for moving this starting point in the limiting
integral. We replace the earlier gain by
$$
 G_*=\int_{1/10}^{1/6}\int_{b_*}^a
     \frac{2}{b}\left(F_*\left(\frac{\ell-a-b}{b}\right)
                  -F_*\left(\frac{r-a-b}{b}\right)\right)
                                   \frac{db\,da}{ab}.          \tag{14}
$$

For $1\le s\le3$, $F_*(s)=1/s$. For $3\le s\le5$ let
$$
  J(s)=\frac{\log(s-2)}{s-1},\qquad
  D(s)=1+\int_3^s J(t)\,dt-sJ(s).
$$
The equations give $-s^2F_*'(s)=D(s)$ here. Extend $D=1$
down to 1. It is decreasing on $[3,5]$ since
$D'(s)=-sJ'(s)$ and $(s-1)/(s-2)\ge4/3>\log3$.
The lower sum gives $D(5)>0$. The inner difference with
the factor $2/b$ in (14) therefore equals
$$
     2\int_{\ell}^{r}
            \frac{D((t-a-b)/b)}{(t-a-b)^2}\,dt .
$$

### Outward rounding

Use complete squares of side $1/30000$ in the $a,b$ domain.
Take the upper enclosure of $\ell$ and lower enclosures of
the other two options for $r$. Skip any range without a
certified gain. In the remaining level interval use the
lower corner of the square for $a,b$ in the last display
and the upper corner in $1/(ab)$. The lower corner makes
the argument of the decreasing $D$ larger and increases
the denominator. Split the level interval into eight equal
pieces. On each use the right endpoint for $D$ and integrate
the reciprocal square exactly. For $D$ round the argument
up to a mesh of width $1/4000$, with a left sum for $J$
and an upper logarithm in the subtraction. On $[2/15,1/6]$
this gives a gain above $0.00809$, hence an intermediate
upper bound of $1.23990$ for the signed sum. On $[1/10,2/15]$
it gives an additional gain above $0.00615$. Together
$$
        G_*>0.01424 .
$$
It replaces the earlier $0.00177$ subtraction, so we apply
it to the [original bound](MOBIUS_TAIL.md#7-numerical-status-and-verification)
only once. We have $B_6\le N_6$ and
$\mathcal E_X(D)=B_6-H+o(1)$, with $H>2.29311$. Hence
$$
 \boxed{\quad \limsup B_6<3.52686,\qquad
   \limsup\mathcal E_X(D)<3.5411-0.01424-2.29311=1.23375 .\quad} \tag{15}
$$

## 8. What remains

The following estimate suffices for the requested upper bound,
using (1), (11) and the positive half of (13),
$$
        \limsup_X\left([W]_{5\le |A|\le48}
                         -\big[-W\big]_{|A|\le4}\right)
                                      \le0.5704985 .           \tag{16}
$$
In (16) the second bracket is nonnegative. Every positive term
of the first bracket must pass (8). In particular all its
active primes together have product above $X^{0.447}$.
The error allowance is
$0.5704985+0.0000005+0.000001=0.5705$. The transfer (11)
is one-sided in the required direction, so the $0.000045$
is not added to this budget.

An immediate limitation follows from (12). Optimizing
the choice of bins for the repayments alone can move
the whole higher-count signed mean by at most $0.000045$
in the limit. The potential gain lies in estimating how the
terminal extensions coexist on one integer. In particular,
(9) controls the sum for a fixed mark with coefficients
depending on that mark and the neighbor profile. Selecting
only those completions with a large total positive weight
would condition on the **other** factors of $n$ as well.
Such a selection is outside (9). The balance in (16)
remains unproved.

[AdaptiveBudget.lean](BitstringSieve/AdaptiveBudget.lean)
contains 25 finite lemmas, including the four-factor
inequality for ordered exponents, the propagation of the
terminal condition, the budget comparison, the intermediate
upper bound and the threshold arithmetic for (16). The [independent checks](checks/test_adaptive_budget.py)
include the interval and Taylor bounds, two types of
neighbor profiles, the merging construction on sample
lists, the tail and the outward integral in (14).
The distribution estimates, limiting sieve arguments
and numerical enclosures are outside Lean.
