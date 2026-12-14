# A signed test at the exact shifts

The [integer obstruction in short cells](DIVISOR_OBSTRUCTION.md)
leaves the differences between the members free to vary inside a
cell. Here we retain the **actual arithmetic starts**, with every
difference fixed. The tests on the other positions are now
divisor conditions with a specified total modulus.

There is a bounded signed weight on the first member whose
correlation with all the indicated tests, even summed in absolute
value over their divisor indices, saves every log power. It is
positive and asymptotically constant on primes. At level $5/8$
we can take it supported entirely on primes, semiprimes of one
type and balanced triples. Thus it is possible to change the
weights of the prime tuples themselves while retaining all those
divisor estimates to arbitrary logarithmic precision.

This is a form of the sieve parity obstruction. The localization
to specified prime factor sizes will matter below. It provides
a test for a proposed approximation to primality at the fixed
gap. It does **not** evaluate the prime-tuple count.

## 1. Statement

Let $\mathcal H$ be a fixed set of distinct nonnegative shifts,
$i\in\mathcal H$, $X<n\le2X$, $v=n+i$ and $L=\log X$.
Fix $0\le\theta<1$ and $\epsilon>0$. Use positive integers
$d$ and $e_j$ for $j\ne i$, and set $E$ equal to the least
common multiple of the $e_j$, with value one for the empty list.
Select
$$
      d\le X^\theta,\qquad
      E\le \sqrt{X/d}\, X^{-\epsilon}.                           \tag{1}
$$
There is a real weight $f_X(v)$ bounded by a fixed constant
with $f_X(p)=\alpha+O(1/L)$ on primes in the interval, for
a constant $\alpha>0$. For every fixed $A,C>0$,
$$
 \boxed{\quad
  \sum_{(1)} \tau(dE)^C
     \left|\sum_{\substack{X<n\le2X\\d\mid n+i\\
                   e_j\mid n+j\ (j\ne i)}} f_X(n+i)\right|
                      \ll_{\mathcal H,\theta,\epsilon,A,C} X/L^A .
       \quad}                                                     \tag{2}
$$
The same weight works for any fixed pattern, choosing any one
member. The inner sum can also be taken on any subinterval
of $(X,2X]$ with the same bound. It is enough below to fix
the subinterval before summing the errors.

For $\theta=5/8$ write $\lambda(p)=\log p/L$ and call a prime
small if $1/4<\lambda(p)\le3/8$. The following is one such
weight, zero except on the listed types of squarefree $v$.

| Factorization | $f_X(v)$ |
| --- | ---: |
| Three small primes | $1$ |
| $p q$ with $p$ small and $q$ prime | $-\log((3/8)/(\lambda(q)-3/8))$ |
| One prime | $w_3(\lambda(v))/3$ as defined in Section 2 |

Here $v>X$, so the second row has $5/8<\lambda(q)$.
At the upper edge the logarithm in that row is to be
replaced by zero when $\lambda(q)>3/4$. We have
$$
  -\log(3/2)\le f_X(v)\le1,\qquad
  \alpha=\frac23\int_{1/4}^{3/8}
           \log\frac{3/8}{5/8-x}\frac{dx}{x(1-x)}
             \approx 0.07118136648.                             \tag{3}
$$
The bounds are for large $X$. For example, at $i=0$ and
$\mathcal H=\{0,2\}$ assign each actual start either of
the two nonnegative weights
$$
                  1-f_X(n),\qquad 1+f_X(n)/\log(3/2).
$$
All the counts in (2) agree with the unweighted ones to the
indicated summed precision. Each prime-pair start has its
weight changed by approximately $-7.12$ percent or $+17.56$
percent respectively. This is a relative change **per prime
pair**, regardless of how many there are. In particular no
existence claim about twin primes is implicit in this statement.

## 2. A continuous weight for a cycle of labels

Take $r\ge3$ with $1/r<1-\theta$. Choose
$0<l<1/r<b\le1-\theta$ and let
$$
        g(x)=\frac{\mathbf1_{l<x\le b}}{x},\qquad
        w_j(x)=x\,g^{*j}(x) .
$$
Here $g=0$ at zero and the stars denote **additive convolution
on the real line**. The functions $w_j$ are bounded, supported
in $[jl,jb]$, and of bounded variation. For $j\ge2$ they are
Lipschitz. For the latter use the $L^1$ translation bound for
a bounded-variation function convolved with a bounded function.
The ordinary prime density measure under $t=X^x$ satisfies
$$
               w_j(x)\frac{dt}{\log t}=X^x g^{*j}(x)\,dx .      \tag{4}
$$
The value of this choice is that multiplying independent
prime variables with these weights has a continuous density
depending **only on the sum of their indices**.

For a permutation $\pi$ of $r$ labels let $\mathcal B(\pi)$
be the set of its cycles. Define
$$
 f_X(v)=\frac{(-1)^{r-1}}{r!}
     \sum_{\pi}\operatorname{sgn}(\pi)
       \sum_{\substack{\prod_{B\in\mathcal B(\pi)}p_B=v\\
                       p_B\ {\rm distinct\ primes}}}
               \prod_B w_{|B|}(\lambda(p_B)).                   \tag{5}
$$
In particular $|f_X|=O_{r,l,b}(1)$, since there
are only boundedly many assignments. On a prime the only
possibility is one cycle, so the value is $w_r(\lambda(v))/r$,
giving $\alpha=w_r(1)/r>0$ by $l<1/r<b$.

For $r=3$, $l=1/4$, $b=3/8$, the identity permutation gives
the triple row in Section 1. The three transpositions give
$-w_2(\lambda(q))/2$ on the semiprimes in the table. On
$5/8<y\le3/4$ this is
$$
                 -\frac y2\int_{y-3/8}^{3/8}\frac{dx}{x(y-x)}
                        =-\log\frac{3/8}{y-3/8}.
$$
Using (4) once more gives $w_3(1)/3$ as in (3).
These are the limiting weights that occurred in
[the exact cell calculation](DIVISOR_OBSTRUCTION.md#3-the-balanced-triples-at-level-five-eighths).
Here we need their continuous dependence on the prime sizes,
with arbitrary logarithmic accuracy in (2).

## 3. Removing the positions with prescribed divisors

Non-squarefree $d$ give zero, and $d$ can only have primes
larger than $X^l$. For each term of (5), specify the cycles
that carry the distinct primes of $d$, together with their
assignment. The remaining cycles multiply to $v/d$.
The number of unassigned labels, say $s$, must be at least
two. Indeed if at most one label remained, the remaining
product would be at most $X^b\le X^{1-\theta}$, contradicting
$v/d>X^{1-\theta}$. This uses the upper support of the
one-label weight, even at equality $b=1-\theta$.

For $E$ as in (1), the other divisors impose a single class
on $v$ modulo $E$ or are inconsistent. Each common prime
of $E$ and this class divides one of the fixed nonzero
differences $i-j$. Such a nonunit class contributes zero
since every prime of $v$ is larger than all the differences
on the support. A common prime of $d,E$ is also impossible.
It remains to count $v/d$ in one unit class modulo $E$.

For each choice of the specified cycles and their primes one
may now remove the distinctness restriction on the remaining
prime variables, including their exclusion from the assigned
primes, with negligible aggregate cost. Indeed all added
terms require a square of a prime above $X^l$ dividing $v$.
There are $O(X^{1-l}+\sqrt X)$ such starts before divisor
weights. On each start the number of assignments including
$d$ and the $e_j$, and their total absolute weight, are at
most a fixed divisor power on $\prod_{j\in\mathcal H}(n+j)$.
Use Cauchy with [divisor moments](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
This is an estimate on the actual shifted sample, without
taking a maximum over arbitrary classes in this exceptional
set bound.

Write $Z=X/d$. For the remaining product, let $\mathcal J$
be the interval for $v/d$ inside $[Z,3Z]$. For any partition
of the $s$ remaining labels into cycles the main term in a
unit class is
$$
            \frac1{\varphi(E)}
            \int_{X^t\in\mathcal J} X^t g^{*s}(t)\,dt.          \tag{6}
$$
The summed error estimate for this step is given in Section 4.
The assigned weights at the primes of $d$ are fixed. The
density (6) is the same for every permutation of the
unassigned labels by (4). The signs of these permutations
sum to zero by right composition with a transposition of two
unassigned labels. This also applies when $d=1$. The argument
works even if there is only one possible cycle size in a
particular actual factorization. The cancellation takes place
**after replacing the separate prime products by their common
integral**. A single factorization can have a nonzero weight.

## 4. Distribution lemma for the remaining cycles

Fix positive indices $j_1,\ldots,j_m$ with sum $s\le r$.
For primes $p_1,\ldots,p_m$ allow repetitions and write
$z=\prod p_k$ and $W=\prod w_{j_k}(\lambda(p_k))$.
For $X^{1-\theta}\le Z\le X$ and $\mathcal J$ as above,
the sum over $E\le\sqrt Z X^{-\epsilon}$ of the maximum
over unit classes of
$$
   \left|\sum_{\substack{z\in\mathcal J\\z\equiv u\bmod E}} W
         -\frac1{\varphi(E)}\int_{X^t\in\mathcal J}
                           X^t g^{*s}(t)\,dt\right|              \tag{7}
$$
is $O_A(Z/L^A)$ for every fixed $A$. The sum inside counts
ordered prime tuples with product $z$.

For $m=1$ use [Bombieri–Vinogradov with endpoints](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)
and partial summation for the bounded-variation weight.
For $m\ge2$ first separate one prime from the remaining
product in dyadic ranges $P,Q$, with
$PQ\asymp Z$, $P,Q\gg X^l$. The coefficients on the second
product are bounded by a constant depending on $r,l,b$,
since the number of ways to allocate its primes is bounded.
Use character orthogonality. Here are details of the two
conductor ranges.

* For primitive conductor at most $L^B$ in a nonprincipal
  character, fix the second product. The prime lies in one
  interval. Apply [Siegel–Walfisz](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)
  there, with partial summation and arbitrary log saving.
  The extra primes to remove for an imprimitive character
  number at most $\omega(E)$, negligible since $P\gg X^l$.
  There are $O(L^{2B})$ such characters per modulus and
  $\sum_{E\le X}1/\varphi(E)\ll L^{O(1)}$.
* For conductor $T<q\le2T$ above $L^B$ use the
  [large sieve calculation with a product interval](DOMINANT_DIVISOR.md#41-a-signed-estimate-for-products-in-progressions)
  and the [multiplicative large sieve](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=14).
  Specifically, separate the product constraint into phases
  on the two variables by finite Fourier expansion of the
  sum of their log coordinates rounded at mesh $X^{-5}$.
  An integer product is tested at a half-integer boundary,
  so this is exact and costs $O(L)$ in absolute Fourier
  coefficients. Write $E=q m'$ and impose coprimality with
  $m'$ on the two sequences. For each fixed $m'$ and phase,
  Cauchy and the primitive large sieve give
  $O(\sqrt{PQ(P+T^2)(Q+T^2)})$ for the sum of products of
  absolute character sums over conductors in the block.
  After the reciprocal totient weight, summing $m'$
  harmonically and dividing by $Z$, this costs at most
  $$
           L^{O(1)}(1/T+1/\sqrt P+1/\sqrt Q+T/\sqrt Z).
  $$
  This suffices on taking $B$ large because
  $T/\sqrt Z\le X^{-\epsilon}$.

For the principal character, dropping the coprimality
condition costs $O(ZL^{O(1)}X^{-l})$ before division by
$\varphi(E)$, by counting multiples of primes of $E$
above $X^l$ with bounded multiplicity. Replace each prime
sum by its logarithmic integral in turn. On fixing the
other variables the prime number theorem with arbitrary
log saving and partial summation give error
$O_A(P'/L^A)$ on a dyadic prime block of size $P'$.
All nonempty blocks have $P'\gg X^l$, and summing the
errors over the other blocks costs $O_A(Z/L^A)$ after
increasing the saving. Equation (4) now gives the integral
in (7) by additive convolution. This proves the lemma.

To recover (2), there are at most $\tau(E)^{|\mathcal H|-1}$
lists of opposite divisors for each $E$. Additional divisor
powers on $E$ are harmless by truncating at $L^K$.
For the discarded part use the trivial bound
$O(Z L^{O(1)}/E)$ on (7), from bounded multiplicity and
$E\le\sqrt Z$, and harmonic divisor moments with one extra
power of the truncated weight. There are boundedly many
assignments for each $d$. Sum $Z=X/d$ with the remaining
factor $\tau(d)^C$ by the same harmonic moments, taking the
saving large enough. This completes the proof of (2).

## 5. What follows for an approximation at the actual gap?

Take $\theta=5/8$ and let $G(n)$ be any sum of the joint
divisibility indicators in (1), with coefficients bounded
by fixed powers of $L$ and $\tau(dE)$. For the all-prime
indicator $P_{\mathcal H}(n)$ write
$N_{\mathcal H}=\sum_{X<n\le2X}P_{\mathcal H}(n)$. Then
$$
 \sum_{X<n\le2X}|P_{\mathcal H}(n)-G(n)|
       \ \ge\ (\alpha-O(1/L))N_{\mathcal H}-O_A(X/L^A).          \tag{8}
$$
This follows by testing the difference against $f_X(n+i)$
and using (2)–(3). More specifically, any pointwise lower
or upper bounds $G^-\le P_{\mathcal H}\le G^+$ of this form
satisfy
$$
 \begin{aligned}
   \sum G^- &\le(1-\alpha+O(1/L))N_{\mathcal H}+O_A(X/L^A),\\
   \sum G^+ &\ge(1+\alpha/\log(3/2)-O(1/L))N_{\mathcal H}
                                                   -O_A(X/L^A).
 \end{aligned}
$$
Test the lower bound with $1-f_X$ and the upper bound with
$1+f_X/\log(3/2)$. These inequalities require no prime-tuple
hypothesis, but the size of $N_{\mathcal H}$ is unknown.

There is an unconditional absolute obstruction on the
arithmetic sample if we ask for primality at the distinguished
position and sieve the others through $Y=\exp(\sqrt L)$.
Denote by $\mathcal R$ the starts with
$\prod_{j\in\mathcal H}(n+j)$ squarefree and free of primes
through $Y$. For an admissible pattern of size $k$,
$$
  \boxed{\quad
  \sum_{n\in\mathcal R}|P(n+i)-G(n)|
    \ \ge\ (\alpha-o(1))\mathfrak S(\mathcal H)
      \left(\prod_{p\le Y}(1-1/p)\right)^{k-1}\frac{X}{L} .
   \quad}                                                        \tag{9}
$$
Indeed $f_X$ already restricts $n+i$ to squarefree numbers
free of primes through $Y$. For the other members apply
[the short marker expansion](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
dropping squarefreeness at negligible cost. Each marker is
a product of at most $\lfloor L^{1/4}\rfloor$ small primes,
hence increases $E$ by at most $X^{o(1)}$. Combining
divisibilities by least common multiples creates only
divisor-bounded multiplicities. Apply (2) with $\epsilon/2$
to conclude $\sum_{\mathcal R} f_X(n+i)G(n)\simeq0$, where
$\simeq$ denotes an error $O_A(X/L^A)$ for every fixed $A$.
The prime count at $n+i$ on $\mathcal R$ follows from the
same markers and Bombieri–Vinogradov. The density factor is
$$
       \prod_{p\le Y}\frac{1-\nu_{\mathcal H}(p)/p}{1-1/p}
          \sim\mathfrak S(\mathcal H)
                      \left(\prod_{p\le Y}(1-1/p)\right)^{k-1}
$$
by conditioning on a unit at the prime position. Testing
the error with $f_X$ gives (9).

These conclusions concern a **specified class of tests**.
In particular the bounds in (1) use a single distinguished
position throughout the approximating sum. They do not
cover independent unbounded sign choices on starts, an
arbitrary sum of larger moduli, or every use of a different
distinguished position in different terms. Equation (2)
estimates no correlation of $f_X(n)$ with $P(n+2)$. A
proof via an exact signed identity would still have to
obtain new cancellation for terms beyond these tests.
A [mixed comparison](ROUGH_BLOCKS.md#4-application-to-the-neighboring-prime)
transfers that correlation to a signed sum with at least
three prime factors in the other member.

The [Lean checks](BitstringSieve/DivisorObstruction.lean)
include the transposition step and the absolute correlation
bound. The distribution and convolution arguments are
outside Lean. The [finite tests](checks/test_divisor_obstruction.py)
check the cancellation with prescribed cycle sets, including
assignments with different cycle lengths.
