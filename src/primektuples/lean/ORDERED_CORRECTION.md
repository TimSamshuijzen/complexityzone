# Removing a pair of large primes when the next member supplies a factor

A prime factor of $n+h$ can be used to change the weight at $n$.
This extends the [three-prime removal](THREE_PRIME_REGION.md)
in two ways. It reaches larger products of the two smaller factors
at $n$, and the smallest of the three factors can be **any integer**.
The test for removing a start depends jointly on the members.

For example, write $n=tqr$ with $q,r$ prime and denote logarithms
to base $X$ by $\lambda$. All starts with
$$
 \begin{aligned}
    0.19&\le\lambda(t)\le0.21, &
    0.34&\le\lambda(q)\le0.35,\\
    0.351&\le\lambda(a)\le0.359
         &&\text{for some prime }a\mid n+h
 \end{aligned}
$$
can be removed from the signed comparison at every fixed positive
even gap $h$. In particular $0.44\le\lambda(r)\le0.47+o(1)$.
When $t$ is prime this range was beyond the preceding removal,
which required $\lambda(tq)<29/56$. When $t$ has several prime
factors the new rule has to account for overlapping corrections.
A finite Dirichlet inverse does this.

The [two-sided extension](GROUPED_FACTORS.md) allows
composite factors and a composite witness, including
overlaps of the two orientations. It uses a further
distribution estimate for products of up to three
modulus factors.

The estimate used below is [Maynard II, Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19).
The [five-prime calculation](FIVE_PRIMES.md) used it with a
specified factorization into three primes on the upper member.
Here the other factors of that member are unrestricted.
The proof of the analytic estimate below is outside Lean.

## 1. Statement

Use $L=\log X$, $Y=\exp(\sqrt L)$,
$W=\sqrt X\,Y^{2\lfloor L^{1/4}\rfloor}$,
$T=X^\delta$ with $0<\delta<0.1$, $g=0.001$,
$B=X^{g/10}$ and $D=X^{0.001}$. A star requires
$n(n+h)$ squarefree and free of primes through $Y$.
Write $\simeq$ for errors $O_A(X/L^A)$ for every fixed $A$,
with dependence on fixed parameters allowed.

Start with $J=I-2F$ of [the preceding comparison](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight),
including its prime-pair region (1), denoted by $\mathcal F$ below.
This $J$ is the integer weight on a whole member. For a cofactor put
$$
                U_C(v)=\sum_{d\mid v,\ d\le C}\mu(d).
$$
We will change $J(n)$ only, using the following rule. Take a
factorization $n=tqr$, with $q$ prime and $r\le W$. Put
$x=\lambda(t)$ and $y=\lambda(q)$. Require a prime $a\mid n+h$
whose exponent $u=\lambda(a)$ satisfies
$$
 \begin{aligned}
     x+0.001&\le y\le0.390,\qquad y+0.001\le u,\\
     2u+x&\le0.997,\\
     2u+y+4x&\le1.996,\\
     u+y+5x&\le1.997 .                                          \tag{1}
 \end{aligned}
$$
Call such a factorization eligible. A witness $a$ will only
be counted once, by using the smallest prime of $n+h$ with
$u\ge y+0.001$. If any prime works, this one works.

The new weight $K(n,n+h)$ defined in Section 2 satisfies
$$
  \boxed{\quad
     \sum_{X<n\le2X}^{*} K(n,n+h) J(n+h)
          \simeq \sum_{X<n\le2X}P(n)P(n+h).\quad}               \tag{2}
$$
Here $P$ denotes the prime indicator. The support has these properties.

* If any eligible factorization has **prime** $r$, then $K=0$.
* Otherwise a change from $J$ requires an eligible factorization
  with **composite** $r$, hence at least four primes at $n$.
* The original restrictions remain. Every prime on either member
  is at most $W$, and removing any two primes of either member
  leaves a product greater than $T$ at a nonzero summand.

These are simultaneous statements, including when $J(n)$ was
already zero. In particular the change cannot restore a removed
three-prime member. It can change weights on higher products
in either direction.

To see the size restrictions, $r\le W$ implies $x+y\ge0.499$
for large $X$. By (1),
$$
    0.1<x<0.285,\qquad 0.25\le y\le0.390,\qquad
    x+y\le0.5978,\qquad x+y+u<0.999 .                            \tag{3}
$$
For instance, add $x+2y\le0.995$ and $4x+3y\le1.994$.
In particular $r\ge X^{0.4022}$. The three groups $t,q,r$
are all above $T$ and at most $W$, which gives the third
support assertion by [the untouched group argument](BitstringSieve/ThreePrimeRegion.lean).

## 2. A finite correction for every overlap

For fixed $n,q$ define the following function of $b$ on divisors
of $n/q$ with $b<q$ and $b<X^{0.285}$. Elsewhere set it to zero.
Write $\mu_2=\mu*\mu$ for Dirichlet convolution.
$$
 \begin{aligned}
 H_{n,q}(b)={}&-
     \sum_{\substack{sij=b,\ s>T\\ qi\le W,\ n\le Wqsi}}\mu_2(s)\\
    &-2\sum_{\substack{p\mid b,\ p\ {\rm prime}\\
                 (\lambda(p),y)\in\mathcal F,\ n\le Wqp}} U_B(b/p).
 \end{aligned}                                                    \tag{4}
$$
It is zero if $qb<n/W$. No primality test on $n/(qb)$ occurs.
On an eligible factorization with $r$ prime,
$$
                        H_{n,q}(t)=J(n).                         \tag{5}
$$

Here is a direct proof. The two large primes $q,r$ are distinct,
$q r>W$, $t<n/W$ and $q,r\le W$. In $D_0(n)$ of the preceding
comparison, the divisors of $t$ sum to zero. A divisor using
both primes is excluded. Thus
$$
  D_0(n)=-\sum_{v\mid t}\mu(t/v)
               (\mathbf1_{qv>W}+\mathbf1_{rv>W}).
$$
In $E_0(n)$ the two primes must occur in different free factors
and neither divides $s\le T$. This gives
$\sum_{sij=t,\ s\le T}\mu_2(s)\mathbf1_{qi\le W}\mathbf1_{rj\le W}$.
Extend the sum to all $s\mid t$. Expanding both tests gives
$D_0(n)$, since the unrestricted term is zero,
$\sum_{s\mid k}\mu_2(s)=\mu(k)$, and $qi,rj$ cannot both
exceed $W$. Therefore $I(n)=E_0(n)-D_0(n)$ is the first line
of (4) at $b=t$, using $rj=n/(qsi)$.
In $F(n)$ neither marked prime can be $r$, by the upper bound
$0.34$ on the larger marked exponent. The marked pair cannot
lie inside $t$ since its product must be at least $n/W$.
The larger marked prime must therefore be $q$, and the other
one is a prime $p\mid t$. Since $r>B$ the inner cofactor
weight is $U_B(t/p)$. This proves (5).

Write $\mathbf e$ for the Dirichlet convolution identity. Put
$$
       U=U_D,\qquad V_0=\sum_{j=0}^{299}(\mathbf e-U)^{*j},
       \qquad A_{n,q}=H_{n,q}*V_0 .
$$
For integers up to $D$, $U=\mathbf e$. Thus the omitted 300th
power is supported on integers larger than $D^{300}=X^{0.300}$.
In particular
$$
          (A_{n,q}*U)(t)=H_{n,q}(t)\qquad(t<X^{0.285}).          \tag{6}
$$
All these coefficients are bounded by a fixed power of the
divisor function, since the number of convolutions is fixed.
Also $A_{n,q}(t)=0$ if $qt<n/W$.

Define
$$
 K(n,n+h)=J(n)-
       \sum_{\substack{tqr=n\\\text{eligible}}} A_{n,q}(t) U(r).
                                                                    \tag{7}
$$
To check the first support claim, fix an eligible
$n=t_0 q_0 r_0$ with $r_0$ prime. Every term of the correction
has $r_0\mid r$ by (3). It must have $q=q_0$ as well.
Indeed, otherwise $q\mid t_0$ so $q<q_0$, and $t<q$ forces
$q_0\mid r$. This would give $r\ge q_0 r_0>W$.
Thus every term uses $t\mid t_0$, $r=r_0(t_0/t)$, and
$U(r)=U(t_0/t)$ since $r_0>D$. Conversely, for $t\mid t_0$
all inequalities (1) persist with the same witness, and if
$r>W$ the coefficient $A_{n,q_0}(t)$ is zero. Consequently
the entire correction equals (6) at $t_0$, hence $J(n)$.
This establishes all support assertions.

For an illustration of why the inverse matters, if $t_0$ is
itself prime then the only contributing divisor can be $t_0$.
For composite $t_0$ there can be other contributing divisors.
Assigning (4) directly to every such divisor would give
$H_{n,q_0}*U$ in place of (6).

## 3. Why the correction has zero mean at the actual gap

It remains to show
$$
       \sum_{X<n\le 2X}^{*} J(n+h)
          \sum_{\substack{tqr=n\\\text{eligible}}}
                       A_{n,q}(t) U(r)\simeq 0 .                 \tag{8}
$$
This suffices by [the transfer for $J$](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight).
In this step $r$ runs over integers. Requiring it to be prime
would invalidate the argument.

### 3.1. Separation into individual coefficients

Expand $n+h=am$, using the least prime witness as specified
after (1). We first justify the following reduction. Up to
negligible error the sum can be treated on a number of boxes
bounded by a fixed power of $L$, with separate coefficients on
$a,m,q,t$. The $a$ coefficient is just a prime interval
indicator. Coefficients on $m,t$ may be divisor bounded, and
$q$ has a prime interval indicator. The box for $n$ gives an
interval restriction on $am-h$. In particular no arbitrary
coefficient on pairs of modulus factors is needed.

Use dyadic blocks and relative intervals of mesh at most
$\Delta=L^{-j}$ for $n,q,a$, with $j$ sufficiently large.
The bounds (3) and (1) allow the redundant coarse restrictions
$$
  X^{0.1}<t<X^{0.285},\quad
  X^{0.24}<q<X^{0.40},\quad X^{0.24}<a<X^{0.46}.
$$
Freeze $n,q,a$ at representatives in their intervals **only
inside the tests and weights**, retaining exact products and
divisibility conditions. In (4) evaluated on $b\mid t$, the
test $b\mid n/q$ already holds. Thus the frozen version of
$A_{n,q}(t)$ depends on $t$ alone. The tests (1) restrict
$t$ in each box. The least-witness rule excludes from $m$ any
prime in $[qX^{0.001},a)$ using the frozen endpoints.
For $J(am)$ evaluate its formula with a formal prime at the
chosen scale for $a$, using divisors of $m$ and the same
divisors times this prime. Prime identities and Möbius values
are given by this factorization. The resulting coefficient
depends only on $m$. Use it on squarefree rough $m$.

Here are bounds for all errors in this separation, taken
**over all boxes together**. Work first on the original
squarefree rough sample. For a fixed start the number of
actual factorizations and absolute weights is bounded by a
fixed divisor power on $n(n+h)$. By Cauchy with divisor
moments it suffices to show that the set of starts where a
test can change has size $O(X L^C\Delta+X^{1-c})$ for some
fixed $C,c>0$ independent of $j$. For any fixed target
accuracy one then chooses $j$ large enough.

1. For fixed $m$ and varying prime $a$ the formula $J(am)$
   has at most $O(\tau(m)^C)$ jump locations. In $D_0,E_0$
   assign the prime to one factor at a time. Each remaining
   test is constant or a comparison with a threshold in $a$.
   In $F$ either $a$ is marked and each test of $\mathcal F$
   is linear in $\log a$, or it goes into the cofactor and
   exceeds $B$. Again the remaining size tests are threshold
   comparisons. Thus at most $O(\tau(m)^C(1+\Delta X/m))$
   values near jumps can matter for each $m$. Sum over
   $m\le3X^{0.76}$.
2. Any moving test $n\le Wv$ in $r\le W$ or (4) uses an
   actual divisor $v$ of $n$, possibly involving $q$.
   A change forces $v\asymp X/W$ within relative $O(\Delta)$
   of $n/W$. For each such $v$ count multiples in an interval
   of length $O(\Delta X)$ about $Wv$. The total is
   $O(X\Delta+X/W)$. The other tests of (4), for fixed $t$,
   change only for $q$ in $O(\tau(t)^C)$ short intervals
   of relative width $O(\Delta)$. This includes the linear
   tests of $\mathcal F$ with the other prime dividing $t$.
   Count multiples of $qt$ using $qt<X^{0.685}$ and the
   harmonic mass $O(\Delta+X^{-0.24})$ per interval in $q$.
   This also handles the tests in (1) involving only $x,y$.
3. For (1) involving $u$, at fixed $q,t$ a change requires
   $a$ in one of a bounded number of intervals of relative
   width $O(\Delta)$. Only changes of the conjunction matter,
   so (1) holds up to $O(\Delta/L)$ at the actual point.
   In particular $qta<X^{0.999}$ by the strict margin in
   $2u+x\le0.997$ and $y+0.001\le u$. Count the two
   congruences $qt\mid n$, $a\mid n+h$ by $O(X/(qta))$.
   The moduli are coprime on this sample. Sum harmonically
   over $q,t$ and the short $a$ intervals.
4. The least-witness test can change at its lower endpoint
   if a prime $v\mid m$ is within relative $O(\Delta)$ of
   $qX^{0.001}$. Count $q\mid n$, $v\mid n+h$ by the same
   argument with $qv<X^{0.81}$. At its upper endpoint two
   primes of $n+h$ would lie within relative $O(\Delta)$ of
   one another at the scale of $a$. Count multiples of their
   product, which is below $X^{0.93}$. Each short interval
   has harmonic mass $O(\Delta+X^{-0.23})$.

This proves the reduction. In each nonempty box we can use
the actual dyadic scales in (1) with an $o(1)$ perturbation
of all exponents. The smallest witness is used only to avoid
multiple counting. The procedure does not assume that the
distribution theorem holds for an arbitrary selection of
primes from an interval.

### 3.2. The progression estimate

Expand $U(r)$ using $d\mid r$, $d\le D$. Keep $t,d$ rough.
Drop squarefreeness of the product at negligible cost, retaining
the stated coefficient restrictions on $m,t$. The only
roughness condition still to impose is on $n$, since $a,m$
are rough. Sieve it with a marker $z$ supported on primes
through $Y$ coprime to $h$, with
$\omega(z)\le\lfloor L^{1/4}\rfloor$ and coefficient $\mu(z)$.
This is justified by [the one-scale bounds](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
since $n$ is already coprime to $h$ and the weights are divisor
bounded. The exact progression is
$$
                       a m\equiv h\pmod{q\cdot t\cdot dz}.
$$
In particular the marker is combined with the **short Möbius
divisor**, uniquely recoverable from $dz$ by deleting all
primes through $Y$.

Apply [Maynard II, Proposition 8.2](https://arxiv.org/pdf/2006.07088#page=19)
with $N,M,Q_1,Q_2,Q_3$ the scales of $a,m,q,t,dz$ respectively.
The $a$ coefficient satisfies the Siegel–Walfisz and least-factor
conditions as in [the proof with five primes](FIVE_PRIMES.md#2-proof-of-the-distribution-estimate).
All modulus factors are coprime to $h$. The exponent of $dz$
is at most $0.001+o(1)$, so (1) gives all four required strict
inequalities. See [inputs](BitstringSieve/OrderedCorrection.lean).
The cutoff on $am-h$ is handled by a still finer relative mesh
on $a,m$ as in that proof. With a fixed power of $L$ in the
number of original boxes the new mesh can be made sufficiently
fine to absorb that power.

For clarity, to reduce the divisor-bounded coefficients to
unit bounds, truncate them at $L^k$ and rescale. In the actual
sum the discarded tail is $O(X L^{C-k})$ by using one more
power of the discarded coefficient and the divisor moments of
$n(n+h)$. For the model use positive divisor bounds separately
on $am$ and $qtdz$, summing the latter with weight
$1/\varphi(qtdz)$. The same form of bound follows from harmonic
divisor moments. Choose $k$ after fixing the original mesh,
then the final mesh and the log saving in the proposition.
Thus neither truncation nor summing the estimates costs more
than the available arbitrary log accuracy.

The model has density $\mathbf1_{(am,qtdz)=1}/\varphi(qtdz)$.
There is no shared prime with $z$. Removing common primes of
$am$ and $qtd$ costs $O(X L^{O(1)}/Y)$ overall. Indeed for
each $\ell>Y$ the divisor-bounded mass of multiples of $\ell$
at $am\asymp X$ is $O(X L^{O(1)}/\ell)$, and the harmonic
mass on the modulus side is $O(L^{O(1)}/\ell)$. This follows
by extracting $\ell$ and using submultiplicativity of the
divisor function, including the bound $v/\varphi(v)\le\tau(v)$.
Also $1/\varphi(qtd)=(1+O(L/Y))/(qtd)$.
Now the short divisor sum in the model separates completely.
After reassembling its dyadic blocks it is
$$
                  \sum_{\substack{d\le D\\P^-(d)>Y}}\frac{\mu(d)}d,
$$
which [saves every log power](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation).
All other model sums cost at most $X L^{O(1)}$. This proves
(8) and hence (2).

## 4. How much of the three-prime region does the rule cover?

Use $\delta=0.099$ and take the limiting one-integer measure
$dx\,dy/(xy(1-x-y))$ on the ordered triples with
$\delta<x\le y\le1-x-y\le1/2$, deleting $\mathcal F$.
For the product of **two independent copies** of this measure,
the [numerical calculation](checks/ordered_correction.py) gives
about $20.5$ percent removed by (1). It tests all three primes
of the second member as possible witnesses. In the first member
only the ordered choice $t<q<r$ can qualify.

| Mesh width | First triples with a nonempty witness interval | Ordered pairs of triples satisfying the rule |
| ---: | ---: | ---: |
| 0.001 | 50.33% | 20.69% |
| 0.0005 | 50.28% | 20.58% |
| 0.00025 | 50.26% | 20.53% |

These are midpoint approximations. The second column tests
only whether the interval
$$
 [y+0.001,\ \min((0.997-x)/2,\ (1.996-y-4x)/2,\ 1.997-y-5x)]
$$
is nonempty subject to the first two bounds on $x,y$ in (1).
For the third column, among three sorted exponents the number
of hits minus the number of adjacent pairs of hits is the
indicator of at least one hit. This gives an efficient way
to sum the weights of the second triples. The estimates are
geometric and give **no frequency at a fixed gap**.

[Lean](BitstringSieve/OrderedCorrection.lean) checks the size
inequalities, persistence under reducing $t$, removal of a
large prime from $U$ and coefficientwise restoration by a
finite inverse. The [finite tests](checks/test_ordered_correction.py)
exercise the overlaps, the formula at an actual prime for toy
cutoffs and the counting of witnesses.

The remaining asymptotic for the left side of (2) is still
open. For instance, triples close to equal exponents on both
sides fail the size conditions, and (7) changes the contribution
from products with four or more factors. The transfer computes
neither contribution in isolation.
