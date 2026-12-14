# Using composite factors on both sides of the gap

The [ordered correction](ORDERED_CORRECTION.md) can be extended to
both orientations at once. The two factors of the modulus can now
be **three arbitrary factors**, and the witness dividing the other
member can be **any divisor** in the stated range. The prime being
removed need not be the largest. A single correction handles all
overlaps, including several witnesses, several groupings of the
same product, and interventions on alternating sides of the gap.

For instance, take three-prime members with exponents close to
$$
          (0.25,0.36,0.39),\qquad (0.28,0.351,0.369).
$$
The first two primes of the first member give a modulus of
exponent $0.61$. The other member supplies a factor of exponent
$0.369$. Either order of the two members can be removed from the
signed sum. In [Section 6](#6-size-and-limits-of-the-removal)
there is also a case requiring a composite witness and a composite
modulus factor simultaneously.

This is a transfer of the full fixed-gap conjecture to a signed
sum on a more restricted set. **The asymptotic for the remaining
sum is open.** The new weight is rational. Its compensating
terms can change sign.

## 1. Statement

Fix a positive even gap $h$. Work on $X<n\le2X$ and write
$L=\log X$, $\lambda(v)=\log v/L$, $Y=\exp(\sqrt L)$,
$W=\sqrt X\,Y^{2\lfloor L^{1/4}\rfloor}$ and
$T=X^\delta$ with $0<\delta<0.1$ fixed. A star means that
$n(n+h)$ is squarefree with no prime through $Y$.
Write $\simeq$ for errors $O_A(X/L^A)$ for every fixed $A$,
with dependence on fixed parameters allowed.

Start with the product of the two integer weights
$J=I-2F$ of [the three-prime comparison](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight),
using $0.001$ in its region. To distinguish that parameter from
the one used here, take **any fixed** $0<g\le0.001$ and put $D=X^g$.
Use $v,w$ for the two members in either order. The following
test excludes a start from the new weighted sum.

* Write $v=k r$ with $r$ prime, $r\le W$. The primes of $k$ are
  at most $W$, $k>1$ and $k/P^+(k)>T$, where $P^+$ is largest
  prime factor.
* Write $k=b_1 b_2 b_3$ and $w=a m$. The groups $b_i$ can be
  one. Set $(x,y,z,u)=(\lambda(b_1),\lambda(b_2),\lambda(b_3),\lambda(a))$.
  One of the following tests must hold.

In **either orientation** use
$$
 \begin{aligned}
    x+g &\le u,\\
    2u+y+2z &\le 1-3g,\\
    2u+5y+2z &\le 2-3g.                                         \tag{P}
 \end{aligned}
$$
In the orientation $v=n$, $w=n+h$ also allow
$$
 \begin{aligned}
    \max(x,y,z)&\le0.4,\qquad x+g\le u,\\
    2u+y+2z&\le1-3g,\\
    2u+x+4y+3z&\le2-4g,\\
    u+x+5y+2z&\le2-3g.                                         \tag{M}
 \end{aligned}
$$
In particular the previous ordered rule is included by using
$(b_1,b_2,b_3)=(q,t,1)$ in (M). Its selected prime $r$
already satisfies the first bullet.

We construct a weight $\mathcal K(n,n+h)$ such that
$$
       \boxed{\quad\sum_{X<n\le2X}^{*}\mathcal K(n,n+h)
              \simeq \sum_{X<n\le2X}P(n)P(n+h).\quad}            \tag{1}
$$
It is zero if **any** of the above prime choices works.
The earlier conditions also persist. At a nonzero summand
both members have all primes at most $W$, and each member
still exceeds $T$ after deleting any two primes. Neither
member can be a previously deleted three-prime configuration.
Apart from a negligible exceptional set explicitly discarded
below, a change at a start with no successful singleton in the
construction requires **at least four primes** in one member.

A [signed test on the balanced triples](SHIFTED_OBSTRUCTION.md)
explains a limitation of divisor approximations on the fixed
arithmetic sample. There is also an [exact finite construction](DIVISOR_OBSTRUCTION.md)
in which the shifts hold modulo a growing primorial.

The inputs for (P) and (M) are respectively
[Pascadi, Proposition 4.4, (4.15)](https://arxiv.org/pdf/2505.00653#page=20)
and [Maynard II, Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19).
The former explicitly allows any fixed nonzero signed residue.
We use the latter only with residue $+h$. The analytic arguments
here and in the preceding comparisons are outside Lean.

## 2. A bounded list of factorizations

To make the coefficient separation precise we work with a finite
list of choices. It detects every successful test of Section 1
with a little extra room. This avoids assigning a weight inversely
proportional to an unbounded number of arbitrary divisor splittings.

Set $\eta=g/1000$ and $Z_0=X^{1/(\log\log X)^3}$.
Give a start weight zero if the product of primes through $Z_0$
in either member exceeds $X^\eta$. On the squarefree sample this
costs a negligible error for any fixed divisor power. Indeed
the count is at most a constant times
$$
 X\sum_{\substack{d>X^\eta,\ P^+(d)\le Z_0\\ d\ {\rm squarefree}}}
                   \frac1d
 \le X e^{-\eta(\log\log X)^3}
           \prod_{p\le Z_0}(1+p^{-1+1/\log Z_0})
 \ll X e^{-\eta(\log\log X)^3} L^{O(1)} .
$$
Use Cauchy with [divisor moments](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
We will first prove the estimate for the correction without
this exception and then discard these starts.

Represent a member by a list of factors, initially its primes.
An entry of the list is called an atom. Later a product of
several atoms may replace them by a single atom of that value.
All products and order comparisons use the actual values.
Different atoms are coprime. A block means a nonempty subset of
a single list. We use $r$ also for the product of a block.

For a proposed block, apply the first bullet of Section 1
to its complement $k$, using the atoms of $k$ in place of its
primes, and requiring $r\le W$ without a primality test.
Use the following choices on $k$ and $w$.

1. For $k$, allocate each atom larger than $X^\eta$ freely to
   one of three groups. Sort all smaller atoms in increasing order.
   For two ordered thresholds $0\le j_1\eta\le j_2\eta\le 2$
   with integer $j_i$, take the longest prefixes whose log sizes
   are at most the thresholds. Assign the first prefix, the
   difference, and the remaining suffix to groups one, two, three.
2. On $w$ allocate atoms above $X^\eta$ freely to $a$ or $m$.
   Atoms through $Z_0$ all go to $m$. In the intermediate range
   $(Z_0,X^\eta]$ use one prefix as in step 1 for $a$, sending
   the rest to $m$.
3. For each such choice allow either applicable test (P) or (M)
   with $g$ in $x+g$ replaced by $0.9g$, and $3g,4g$ on the
   right by $2.9g,3.9g$. Raise the cap $0.4$ in (M) to
   $0.4+4\eta$. These are the **working tests**. A choice
   satisfying both is counted once. Repeated choices of thresholds
   yielding the same grouping may be counted with multiplicity
   throughout.

The list length for each block is bounded in terms of $g$ alone.
There are fewer than $2/\eta$ large atoms per member. To see the
coverage, copy the allocation of large atoms from a given witness
in Section 1. Round down the two desired cumulative sizes of the
small groups to the grid. The prefix for each misses by at most
$2\eta$, since every increment is at most $\eta$. These are
one-sided errors, so the difference also has error at most $2\eta$.
On $w$ the discarded tiny part has exponent at most $\eta$, hence
the total error on $u$ is at most $3\eta$. Even $4\eta$ in each
coordinate fits the working tests. This proves coverage on the
initial lists. We make no assumption that a particular choice
continues to work after merging other blocks.

Write $s=x+y+z$. The working tests imply
$$
     s<5/8-2g,\qquad s+u<1-3g,\qquad u\ge0.9g .                 \tag{2}
$$
For (P) add three times the second inequality to the last and
use $x\le u-0.9g$. For (M) add the second and third inequalities
on the displayed lines, giving the stronger $s<3/5-2g$.
The bound for $s+u$ follows from the common inequality on
$2u+y+2z$. In particular **every selected block exceeds $X^{3/8}$**.
There are at most two singleton blocks of this size per list.

## 3. Simultaneous cancellation

A state $S$ consists of the two lists. A proposal $e$ specifies
an orientation, a block and one successful choice from Section 2.
Let $S_e$ be the state after replacing that block with a single
atom of the same product. The lists are regarded as unordered.
For a singleton $S_e=S$. Denote the number of singleton proposals
at $S$ by $c(S)$. It is bounded by a fixed constant and
$c(S_e)\ge1$ for every proposal. Indeed the new atom gives the
same choice with the same complement and opposite list.

Define
$$
 U(e)=\sum_{\substack{A\ \mathrm{subset\ of\ the\ block}\\
                        \prod_{p\in A}p\le D}}(-1)^{|A|},
       \qquad d(e)=\frac{U(e)}{c(S_e)} .                         \tag{3}
$$
The empty subset is included. In an initial state $U(e)$ is
$\sum_{d\mid r,\ d\le D}\mu(d)$. For singleton proposals it
is always one. In subsequent states the subset formula refers
to the **current atoms**. For the base function $F_0(S)$ use the
product of the two $J$ weights, with each atom treated as a prime.
In their divisors use subsets of the list, with $\mu$ and
$\mu*\mu$ given by $(-1)^{|A|}$ and $(-2)^{|A|}$. In particular
on the original sample $F_0=J(n)J(n+h)$.

Define recursively
$$
  V_0(S)=F_0(S),\qquad
  V_{j+1}(S)=F_0(S)-
       \sum_{\substack{e\ {\rm proposal}\\
                        \text{block has at least two atoms}}}
                                      d(e)V_j(S_e).             \tag{4}
$$
To bound the depth, let $B(S)$ be the sum of the exponents
of all atoms larger than $X^{3/8}$ in both lists. A nonsingleton
merge with $U(e)\ne0$ increases $B$ by **more than $g$**.
Two large atoms cannot be in the same block since $r\le W$.
If none occurs the gain exceeds $3/8$. If one occurs, it is
above $D$ and cannot enter a subset in (3). The other atoms
have product above $D$, since otherwise the full alternating
sum of subsets of a nonempty set is zero. This proves the gain.
As $B(S)<3$, the integer rank $\lfloor(3-B(S))/g\rfloor$
strictly decreases on each such step. With $j=\lceil 3/g\rceil$
one has $V_{j+1}=V_j$ everywhere by induction on rank.
Write $V=V_j$. These fixed depths, list choices and divisor
expansions give bounds by fixed powers of $\tau(n(n+h))$
throughout, including after taking absolute values termwise.

On the initial state, before the exceptional deletion, put
$$
           \mathcal K=F_0(S)-
                      \sum_{e\ {\rm proposal}} d(e)V(S_e).      \tag{5}
$$
This time sum over **all** blocks, with no test of their number
of atoms. The nonsingleton part leaves $V(S)$ by (4).
If $c(S)>0$ the singleton part subtracts precisely
$c(S)V(S)/c(S)$. Thus
$$
                \mathcal K=\mathbf1_{c(S)=0}V(S).               \tag{6}
$$
In particular two successful orientations never double the
subtraction. [Lean](BitstringSieve/GroupedFactors.lean) checks
the finite stabilization and cancellation for an abstract
system of such moves.

Each proposal requires at least two atoms in its complement.
At the original state the selected member has every prime
at most $W$. Deleting two primes leaves a product greater
than $T$. If both are from the complement the block survives.
If both are from the block the complement survives. If one
is from each, use $k/P^+(k)>T$. Thus an unsupported original
member cannot be changed by a first merge on that side, and
its zero base weight persists through merges on the other side.
A three-prime member admits no nonsingleton merge at all.
This proves the support statements, using (4) and (6).

The point still requiring proof is arithmetic. Formula (6)
alone says nothing about the sum of the changed weights.
The next sections show that the full correction in (5) has
negligible sum **at the prescribed gap**.

## 4. Separating the weights for the first merge

Fix the orientation of the outer proposal in (5), so
$v=kr$, $k=b_1b_2b_3$, $w=am$ and $w-v=\pm h$.
In $S_e$ the whole block $r$ is one atom. Thus the
outer summand has the form
$$
      \left(\sum_{d\mid v/k,\ d\le D}\mu(d)\right)
         \frac{V(S_e)}{c(S_e)} .                                 \tag{7}
$$
This observation is essential. The second factor and the list
of outer choices use the prime factorizations of $k,w$ and the
**value** $v/k$. They never inspect the factorization of $v/k$.
The singleton restriction in (6) must not be used in (7).

We prove that up to negligible error in the sum, the coefficient
multiplying the short divisor sum can be separated into
$L^{O(1)}$ terms. Each has an interval restriction on $v$, and
separate divisor-bounded coefficients on
$$
                          b_1,\ b_2,\ b_3,\ a,\ m .             \tag{8}
$$
In each term the coefficient on $a$, after truncation and
normalization, satisfies the Siegel–Walfisz condition. The
constants in the number of terms and the powers of divisor
functions may be very large. Only independence of $X$ matters.

### 4.1. A fixed number of factor variables

Use the finite expansion (4). Wherever the denominator
$c(S')$ occurs it is positive, since the incoming choice
survives as a singleton. On $1,\ldots,C_g$ with $C_g$ the
fixed bound from Section 2, replace its reciprocal by a
polynomial in $c(S')$ using finite interpolation. Each power
counts a fixed number of independent singleton proposals at
that state. This step uses the bounded list. Interpolation
over all divisors of $w$ without the list would have unbounded
degree.

For each resulting sum the following procedure gives a
bounded number of factors, without putting any fixed bound
on the number of original prime factors.

* At each level assign the current atoms to parts according
  to every subset, group or marked factor being used.
  A previous merged atom is assigned as a whole. In the base
  function $J$ the tests and coefficients are exactly those
  of [its definition](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight).
  The marker pair in $F$ selects two single atoms.
  In $D_0,E_0$ and the short sums, membership in a divisor
  or a factor of an ordered decomposition is a finite choice
  for each atom.
* Include in the assignments the size categories through
  $Z_0$, from $Z_0$ through $X^\eta$, and above $X^\eta$.
  To check a prefix one needs the order of the parts, the
  product of the prefix and, unless it is final, the first
  atom of the suffix. The prefix product must fit and the
  product after adding that atom must exceed the threshold.
  The two ordered cuts are tested separately, allowing empty
  differences. Maxima and minima, also needed for $P^+(k)$,
  can be distinguished as single atoms. There are only
  boundedly many such marks. Comparisons among equal labels
  of the same atom are exact.
* Refine all these assignments simultaneously on the
  original primes of $k$ and $w$, keeping $r$ separate
  throughout. Primes receiving identical labels form a
  single factor. For example, two subset choices in one
  list give at most four factors before distinguishing
  any extrema. An extremum in a part can be taken from
  one of the refined factors, using its own extremum.
  The number of factors is bounded solely in terms of the
  fixed expansion. Split according to which factors are one.
  Each nonunit factor on the original sample exceeds $Y$.
  Each factor belongs wholly to one of (8), by including
  the first grouping among the labels.

On squarefree inputs these assignments are just ordered
factorizations into pairwise coprime factors. Their sums have
multiplicity at most a fixed divisor power. Singletons, empty
parts, cardinalities and category restrictions are local
tests or sums of local counts. They can be imposed by recording
empty, single or multiple as needed. For example, to test for
one current atom count each previously merged block once.
The signs and powers in $J$ and (3) factor over the refined
parts, with a constant contribution per merged atom in a
selected subset. In particular there is no arbitrary function
of the residues of two factors. The remaining comparisons
involve products and order, including tests at thresholds
such as $v/W$ or $W$. They are addressed next.

### 4.2. Freezing the comparisons

Take relative intervals of width at most $\Delta=L^{-j_0}$
for the values of the refined factors, their required extrema,
and $v$. Freeze only in the comparisons, evaluating $r$ there
as $v/k$ from the frozen values. Keep all divisibility and
product equations exact. Extremal values within a factor
can be enforced locally by their interval restrictions.
Keep size categories of individual primes exact by local
restrictions too. There are $L^{O(1)}$ boxes. Terms like
$\mu(d)$ from the first short sum have not been opened at
this stage.

Here are two error bounds justifying this procedure. They
are taken **over all boxes together** on the original sample.
The assignments of any one start before or after freezing
have total absolute weight bounded by a fixed divisor power
independent of $j_0$. An integer belongs to only one cell
of a specified partition. One can first expand with all
assignments allowed and each test represented by its
indicator, then freeze these indicators. In particular a
failed test changing to a success is included in the bounds.

**Tests within one member.** All size comparisons there
are monomial inequalities in a bounded number of factors,
with fixed exponents and a threshold depending on $X$.
For this error bound only, use the actual value of $r$ as
another disjoint factor of $v$, substituting $v=rk$.
If extrema occur, further split off their primes. The same
can be done on $w$. Cancel repeated factors before testing
a comparison, so an identity with no variable is exact.
A changed test places a factor with nonzero exponent in an
interval of relative width $O(\Delta)$ when the other factors
are fixed. All variables are units treated exactly or exceed
$Y$. Count multiples of the product of the disjoint factors
by $O(X/\prod f_i)$, since it is at most $3X$. Summing
harmonically over the unrestricted factors and over the
one short interval gives
$$
                    O(X L^{O(1)}(\Delta+1/Y)).
$$
If an extremal prime is split off for this count, its
cofactor uses disjoint primes and may be one. The argument
also applies to pure order comparisons. All interval errors
in a product remain $O(\Delta)$ in relative size because
the number of factors is fixed.

**Tests between members.** The only such tests are the
working exponent inequalities for proposals, possibly
several merges later. For a test of a particular proposal
put $k'=b'_1 b'_2 b'_3$ and call the opposite witness $a'$.
These are still actual divisors of the two original members,
even if they use merged atoms. At a change of success, at
least one route is valid up to $O_g(\Delta/L)$. By (2),
$$
                 k'a'\le X^{1-2g},\qquad a'\ge X^{g/2}
$$
for large $X$. For fixed $b'_1,b'_2,b'_3$ any change in
an inequality involving $u'$ places $a'$ in a relative
$O_g(\Delta)$ interval. The moduli $k',a'$ are coprime,
so count simultaneous multiples at the two members by
$O(X/(k'a'))$. The harmonic sum over $a'$ in the interval
is $O_g(\Delta+X^{-g/2})$. The other three harmonic sums
cost log powers. The separate cap in (M) uses the one-member
argument. When a product of tests changes it suffices to
charge one changed test, keeping the inequalities of its
own route together. No simultaneous distribution assertion
for all the later proposals is needed.

Both estimates allow Cauchy with divisor moments and the
choice of $j_0$ sufficiently large. The frozen terms now
separate into (8) on the original sample. The original
prime assignments for each variable are summed locally,
with squarefree rough support there. At $a$ the least
prime factor is above $Z_0$. Restrict (8) to dyadic
blocks, including $(1/2,1]$ for units, keeping only
blocks consistent with the outer working test up to
$o(1)$ in the exponents. This is possible by the size
intervals. The interval for $v$ remains to be imposed
on $am\mp h$.

### 4.3. The Siegel–Walfisz condition for a composite witness

Write $a\sim N$, and let $\alpha(a)$ be one of the
coefficients just obtained, truncated at a fixed log
power and rescaled to modulus at most one. Further
interval restrictions on $a$ are allowed. Then
$N\ge X^{g/2}$, $P^-(a)>Z_0$ on its support, and
$\alpha$ satisfies [Pascadi, Definition 4.3](https://arxiv.org/pdf/2505.00653#page=20),
identical here to [Maynard, (4.1)](https://arxiv.org/pdf/2006.07088#page=6).

For a progression modulus $j\le L^C$ write $a=p f$ with
$p$ the unique largest prime. At fixed squarefree $f$,
the coefficient as a function of $p>P^+(f)$ on primes
is constant on $O(\tau(f)^{C_1})$ intervals. Indeed for
each labeling of $f$ and possible label of $p$, its
contribution has only boundedly many size and order
tests involving $p$. A truncation applied **after**
summing the assignments adds no breakpoints. The same
holds for $f=1$.

For a prescribed unit class, discard $f$ sharing a prime
with $j$ or with the additional coprimality integer $b$
in the definition. For all other $f$ the test on $p$ is
one unit class modulo $j$. Removing primes dividing $b$
from each prime count and its model costs at most
$O(\omega(b))$ per interval. Apply
[Siegel–Walfisz for primes](https://wrap.warwick.ac.uk/id/eprint/193926/1/WRAP_Theses_Szabo_2024.pdf#page=26)
at both endpoints with arbitrary log saving. Indeed
$p\asymp N/f$, and for each nonempty interval
$\log(N/f)\gg L/(\log L)^3$ since $p>Z_0$.
This permits any fixed power $L^C$ for the modulus by
increasing the fixed exponent in the prime theorem.
Sum the resulting errors using
$$
  \sum_{f\le 2N/Z_0}\tau(f)^{C_1}
     \left(\frac{N}{fL^{A'}}+\omega(b)\right)
         \ll_A \tau(b)^{O(1)} N/L^A
$$
for sufficiently large $A'$. For $j>L^C$ use the unit
bounds $O(N/j+1)$ and $O(N/\varphi(j))$ with $C$ large.
This verifies the required uniform condition. Merely
assuming that a general divisor-bounded coefficient is
Siegel–Walfisz would not justify this step.

## 5. The progression estimate and the zero main term

We now sum (7) for each of the separated terms.
Open its short divisor sum. Retain the restriction
$P^-(d)>Y$, true on the sample. Drop squarefreeness of
the product of the members, keeping the local coefficient
restrictions in (8). This changes the sum negligibly by
[the square and divisor moment bounds](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
For example, the same separated extension on a nonsquarefree
input can be used throughout, as its multiplicity and absolute
value are divisor bounded up to log powers. The condition $d\mid v/k$
is exactly $kd\mid v$, also when $d$ and $k$ share a prime.

The only remaining roughness condition is on $v$, since
$w=am$ is rough. As $v$ is coprime to $h$, apply the small
prime marker from the same bounds, with
$$
   l\mid v,\quad (l,h)=1,\quad P^+(l)\le Y,\qquad
   \omega(l)\le\lfloor L^{1/4}\rfloor ,
$$
including $l=1$ and coefficient $\mu(l)$. Then $l\le X^{o(1)}$.
Writing $h'=w-v$, the exact progression is
$$
          am\equiv h'\pmod{b_1\cdot b_2\cdot(b_3 d l)} .         \tag{9}
$$
This uses $(l,kd)=1$. Set $N,M,Q_1,Q_2,Q_3$ to the dyadic
scales of $a,m,b_1,b_2,b_3dl$ respectively, with $NM\asymp X$.
Combine the weights of $b_3,d,l$ by summing over factorizations
of the third modulus variable. **Unique recovery is unnecessary.**
The coefficient is bounded by a fixed divisor power, and
all three modulus variables are coprime to $h'$.

For the first route apply [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653#page=20).
The size conditions are
$$
 Q_1\le NX^{-\epsilon},\qquad
 N^2Q_2Q_3^2\le X^{1-15\epsilon},\qquad
 N^2Q_2^5Q_3^2\le X^{2-40\epsilon}.
$$
For the second, use [Maynard II, Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19)
with positive $h'$. There one needs
$$
 Q_1<NX^{-\epsilon},\quad N^2Q_2Q_3^2<X^{1-8\epsilon},\quad
 N^2Q_1Q_2^4Q_3^3<X^{2-15\epsilon},\quad
 NQ_1Q_2^5Q_3^2<X^{2-15\epsilon}.
$$
Choose one valid route per box, using (P) first. The added
exponent of $dl$ is at most $g+o(1)$. The working tests
give strict margins in these inequalities with $\epsilon$
sufficiently small compared with $g$, for example at most
$g/100$. They allow the $o(1)$ perturbation from freezing and
dyadic rounding. See [inputsP and inputs](BitstringSieve/GroupedFactors.lean).

To be precise about using the unit bounds in both theorems,
truncate each coefficient at $L^K$ before rescaling. The
discarded tail carries an extra $L^{-K}$ at cost a fixed
divisor power. For the actual sum use the divisor moments of
$vw$. In the model use positive divisor bounds separately
on $am$ and $kdl$ with reciprocal totient weight at the
modulus. On restoring the full coefficients the same tail
bounds apply in the model. Choose $K$ after the number of
boxes of Section 4 is fixed. Impose $am-h'$ in the interval
for $v$ by a still finer relative mesh on $a,m$, as in
[the five-prime calculation](FIVE_PRIMES.md#2-proof-of-the-distribution-estimate).
Omitted starts lie within the corresponding relative width
of the two endpoints. Cauchy with divisor moments bounds
these strips in the actual count and in the member variable
of the model. The number of original boxes and the harmonic
modulus sum cost fixed powers of $L$, absorbed by choosing
the finer mesh sufficiently narrow. Section 4.3 allows the
resulting $a$ intervals. Finally choose the saving in the
distribution theorem to absorb all fixed log costs.

The density in the model is
$\mathbf1_{(am,kdl)=1}/\varphi(kdl)$. No prime of $l$ divides
$am$. Dropping common primes of $am$ and $kd$ costs
$O(X L^{O(1)}\sum_{p>Y}p^{-2})$. Indeed extracting $p$
costs $1/p$ on each side by divisor and harmonic divisor
bounds, using $j/\varphi(j)\le\tau(j)$. On the rough part
replace $1/\varphi(kd)$ by $(1+O(L/Y))/(kd)$.
Now restore all dyadic pieces, including the convolution
in the third modulus variable. No remaining test cuts the
$d$ sum. The entire model contains the factor
$$
           \sum_{\substack{d\le X^g\\ P^-(d)>Y}}\frac{\mu(d)}d ,
$$
which [saves every log power](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation).
All remaining sums together are $O(X L^{O(1)})$.
This proves that the full correction in (5) has negligible
sum. The exceptional deletion in Section 2 is harmless by the
fixed divisor bounds. Apply the [transfer for $J$](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight)
to obtain (1).

## 6. Size and limits of the removal

### 6.1. Examples

Take $g=0.001$ and $\delta=0.099$. The opening example uses
$(x,y,z,u)=(0.36,0.25,0,0.369)$ in (P). The last two left
sides are $0.988,1.988$. Thus there is room on both sides
of the former $0.6$ boundary.

For an example using all three groups, consider members with
prime exponents close to
$$
 \begin{aligned}
 v &: (0.105,0.105,0.185,0.185,0.420),\\
 w &: (0.120,0.180,0.230,0.230,0.240).
 \end{aligned}
$$
Equal limiting exponents permit distinct primes. Remove the
$0.420$ prime using $x=0.105+0.185$, $y=0.185$, $z=0.105$
and $u=0.120+0.180$. The last two tests of (P) have left
sides $0.995,1.945$. The [enumeration](checks/test_grouped_factors.py)
gives four labeled choices, all with the same sizes and with
both $b_1$ and $a$ composite. The original weights are $2$
and $-6$. Indeed all factors exceed $T$, no marked pair
qualifies for $F$, and the small even divisors are the unit
and respectively six or ten pairs. Apply
[the integer formula](TWO_COMPOSITE_DIVISORS.md#83-weights-on-products-of-a-few-primes).
These are statements about shapes, without an assertion of
how often they occur together.

### 6.2. Two independent triples

For comparison with the [ordered rule](ORDERED_CORRECTION.md#4-how-much-of-the-three-prime-region-does-the-rule-cover),
use two independent copies of the measure
$dx\,dy/(xy(1-x-y))$ on
$0.099<x\le y\le1-x-y\le1/2$ after excluding the original
region of $F$. For these triples the witness must be a single
prime. Two primes have total exponent at least $1/2$ while
$2u\le1-3g$. The two complementary primes on the selected
side must occupy separate slots, since their sum is at least
$1/2$ and no single slot can reach $1/2$.
The [Sobol quadrature](checks/grouped_factors.py) tests all
assignments and both orientations, with the guaranteed
inequalities of Section 1. The forward column uses (P) or
(M) at $n$, the reverse direction uses (P) at $n+h$.

| Points | Earlier ordered rule | Forward | Both directions qualify | Either direction qualifies |
| ---: | ---: | ---: | ---: | ---: |
| $2^{16}$ | 20.50% | 28.92% | 2.30% | 55.45% |
| $2^{18}$ | 20.49% | 28.89% | 2.30% | 55.38% |
| $2^{20}$ | 20.49% | 28.91% | 2.30% | 55.41% |

These approximate fractions are geometric. They do not give
the frequency at the prescribed gap or a bound on the signed
remainder.

### 6.3. The barrier for this input

There is a direct limitation even with arbitrarily many
ways to group factors. With no margins and no short divisor
cost, the two nontrivial upper bounds for (P) imply
$$
       8(x+y+z)+8(u-x)\le5 .
$$
For (M) the corresponding necessary inequality is
$5(x+y+z)+4(u-x)\le3$. Since $u\ge x$, the cofactor must
have exponent at least $3/8$ for (P) or $2/5$ for (M).
A pair of triples with exponents close to $1/3$ cannot
be eliminated by these criteria. Both weights there are
still two, so (5) gives four. The compensation among
higher products also remains to be evaluated. Hardy–Littlewood
for the pair requires precisely
$$
             \sum_{X<n\le2X}^{*}\mathcal K(n,n+h)
                    \sim \mathfrak S_h\, X/L^2 ,
$$
where $\mathfrak S_h$ is the pair singular series. This
estimate is still missing, including at $h=2$.

## 7. Finite checks

[GroupedFactors.lean](BitstringSieve/GroupedFactors.lean)
checks both sets of margins and ceilings, inclusion of the
earlier size test, and the rank induction and singleton
cancellation. It also checks a simpler one-sided version.
When no active divisor can include the removed prime, a mask
on the usable divisors suffices. With $U$ the short sum,
$\mathbf e$ the convolution identity, $E$ the mask and $H$
the prescribed value, iterate
$C_0=0$, $C_{j+1}=E\cdot(H-C_j*(U-\mathbf e))$.
Here the dot is pointwise multiplication and the star is
Dirichlet convolution. Since $U-\mathbf e$ vanishes through
$D$, stabilization follows coefficientwise and $C_j*U=H$
on active inputs at sufficient depth. The general construction
(3)–(5) also handles later choices that use the removed prime
inside a different group.

The [tests](checks/test_grouped_factors.py) include a direct
comparison of the geometric calculation with labeled partitions
and a finite model of (4)–(6) using exact rational arithmetic.
The examples exercise overlapping and alternating proposals,
including zero and negative short sums. The model varies the
short cutoff to exercise signs on small lists. Neither the
tests nor the Lean file verify the distribution estimates.
