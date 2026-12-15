# Switched semiprimes in the fifth-root sieve

The signed bound for a fixed pair has one mixed term whose extra
divisors can have product larger than the endpoint. Here we estimate that
term at gap two. Write $L=\log X$ and
$\mathfrak S=2\prod_{p>2}(1-1/(p-1)^2)$.

* On the original squarefree, rough sample the full long term is
  at most $(3.504+o(1))\mathfrak S X/L^2$ for the two signs together.
  There is a local bound even with the smaller binary factor fixed.
  Each dyadic range of the length parameter $X/(be)$ costs $O(X/L^3)$.
  In particular the shortest progressions together cost $o(X/L^2)$
  when their length parameter is at most $X^{o(1)}$.
* For $a\le X^{2/5}$, the long term in **both** orientations together
  is at most $(0.186+o(1))\mathfrak S X/L^2$. The numerical coefficient
  comes from an upper sieve and a [rational integral bound](checks/test_switched_semiprimes.py).
  No prime-pair asymptotic is used.
* Before requiring the last binary factor $b$ to be rough, there is an
  asymptotic for the actual restricted semiprimes, and a mean absolute
  error bound for additional divisibility tests on $b$. The last
  sifting step is essential. The observed counts illustrate the loss.

The finite results are in [OvertoneLedger.lean](BitstringSieve/OvertoneLedger.lean)
and [SwitchedSemiprimes.lean](BitstringSieve/SwitchedSemiprimes.lean).
The analytic proofs below use published results and are outside Lean.
These estimates leave the sign of the prime-pair bound open.

## 1. Which term needs an upper bound

Take $2\le n\le x$, $X=x+2$, $u=\lfloor X^{1/5}\rfloor$, $v=u+1$.
Both $n$ and $n+2$ must be squarefree with all prime factors greater
than $u$. This is a variant of the [fifth-root population](transfer/LOWER.md).
Throughout, rough means no prime factor through $u$.
Discarding members with repeated prime factors costs at most
$2X\sum_{d>u}d^{-2}=O(X/u)$ starts. Let $N$ count the prime pairs
in the remaining sample.

For a member $m$, let $P$ denote its prime indicator and $A,B$ its
counts of unordered factorizations into two and three parts greater
than one. Each part can itself be composite. Since $m<v^5$,
the possible numbers $j$ of prime factors are 1 through 4. Partitioning
the $j$ primes into nonempty blocks gives the table

| $j$ | $A$ | $B$ | $U=1-A$ | $Q=1-A+2B$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 1 | 1 |
| 2 | 1 | 0 | 0 | 0 |
| 3 | 3 | 1 | −2 | 0 |
| 4 | 7 | 6 | −6 | 6 |

In the divisor formulation $\tau(m)=2^j$ and
$\tau_3(m)=\sum_{d\mid m}\tau(d)=3^j$, so
$U=2-\tau/2$ and $Q=3-3\tau/2+\tau_3/3$. With a prime on a symbol
denoting the other member, the table gives $2PP'\ge UQ'+QU'$.
The Lean proof uses $6Q$ to keep everything integral. Thus

$$
 N\ge \sum(1-A-A'+B+B'+AA')-\sum(AB'+BA').
 \tag{1}
$$

For each split leave its largest factor unspecified. For $A$ the
remaining product is at most $X^{1/2}$, for $B$ at most $X^{2/3}$.
In the last sum write

$$
 m=ab,\qquad t=cde=m+\epsilon,\qquad
 1<a<b,\quad 1<c<d<e,\qquad \epsilon=\pm2,\qquad k=cd.
$$

Let $S_\epsilon$ count these rows with $ak>X$. This is the long part.
All the other tests in (1) have product at most $X$, on top of
the original sample restrictions. Let $C_{\le X}$ be the right side
of (1) omitting the long part of the final subtraction. Exactly

$$
 N\ge C_{\le X}-S_2-S_{-2}.
 \tag{2}
$$

## 2. Two readings of the same progression

Since $ke\le X<ak$ and $ab\le X$, we have
$e<a$, $be<X$, $a^2<X$, $k^2>X$. Also $k<e^2$ and $k^3<t^2$.
Consequently

$$
 X^{1/3}<a<\sqrt X,\quad
 X^{1/4}<e<a,\quad
 \sqrt X<k<X^{2/3},\quad b<X^{2/3}.
$$

The first two ternary factors are prime. Indeed $d\ge v^2$ would
force $cde>v^5$ because $c\ge v$ and $e>d$. Every rough composite
is at least $v^2$. This also proves primality of $a,e$ when
$a\le X^{2/5}$.

For fixed $b,e$ the condition is

$$
 k\equiv\epsilon e^{-1}\pmod b,\qquad
 r^2<k<re,\qquad r=P^-(k).
 \tag{3}
$$

The binary and ternary members are odd and coprime. The inequalities
in (3) are exact for $k>1$ on the eligible ternary sample. They say
$r<k/r<e$, and the small-parts argument forces $k/r$ prime.
Thus there is at most one split per $k$. Enforce $a=(ke-\epsilon)/b$,
the ordering, the endpoints, $ak>X$ and both sample restrictions
as well. The step in $(k,a)$ is $(b,e)$ by the
[determinant line lemma](BitstringSieve/MixedDeterminant.lean).
The progression has at most $1+X/(be)$ candidates.

Now sum over $b$ and group by $a$. A test $h\mid b$ is precisely

$$
 cde\equiv\epsilon\pmod{ah}.
 \tag{4}
$$

This second reading is useful because $a\le\sqrt X$ even when $b$
is much larger. Equations (3) and (4) count the same rows with the same
multiplicity. The following estimates concern these sums of progressions.
They do not give an asymptotic for each $(b,e)$.

## 3. A finite upper sieve used twice

For a nonnegative sequence of rows attach a positive integer $w$ to
each row. Write $M(h)$ for the mass with $h\mid w$. Suppose
$M(h)=Yg(h)+R_h$ for squarefree $h$ supported on specified primes,
with $g$ multiplicative and $0<g(p)<1$. Take real weights $\lambda_d$
supported on such squarefree $d\le Z$, with $\lambda_1=1$.
Every row with $w$ free of the specified primes through $Z$ contributes
one to $(\sum_{d\mid w}\lambda_d)^2$. All other contributions are
nonnegative. Expanding proves the upper bound

$$
 Y\sum_{d,f}\lambda_d\lambda_f g([d,f])+
 \sum_{d,f}|\lambda_d\lambda_f|\,|R_{[d,f]}|.
 \tag{5}
$$

Here $[d,f]$ means least common multiple. The Lean results
`square_identity`, `upper_with_error` and `progression_bound` check the
finite expansion and its application to (4) for unit row weights.

For clarity, put $j(p)=g(p)/(1-g(p))$, extend multiplicatively on the
support and set $G(Z)=\sum_{r\le Z}j(r)$ on that support, including 1.
The quadratic form in (5) is

$$
 \sum_{r\le Z} y_r^2/j(r),\qquad
 y_r=\sum_{r\mid d}\lambda_d g(d),
$$

by $g([d,f])=g(d)g(f)\sum_{r\mid(d,f)}1/j(r)$.
Take $y_r=\mu(r)j(r)/G(Z)$ and invert the finite multiple sums.
This gives $\lambda_1=1$, form $1/G(Z)$ and
$|\lambda_d|\le\prod_{p\mid d}(1-g(p))^{-1}$. In both applications
$g(p)=\kappa/p+O(1/p^2)$ for odd primes. Hence
$|\lambda_d|\le C^{\omega(d)}$ for an absolute $C$, and the errors in
(5) are bounded by $\sum_{h\le Z^2} C_1^{\omega(h)} |R_h|$ on the support.

We use $G(Z)\asymp(\log Z)^\kappa$. For a direct verification,
convolve $j$ (extended by zero off the support) with the Dirichlet
inverse of $\tau_\kappa(n)/n$, where $\tau_\kappa$ counts ordered
$\kappa$-factor products including units. The resulting coefficients are
absolutely summable since the linear terms cancel up to $O(p^{-2})$.
The sum is $\prod_p(1+j(p))(1-1/p)^\kappa>0$, with $j(2)=0$.
Summing the convolution back gives this constant times
$(\log Z)^\kappa/\kappa!$ asymptotically by the elementary harmonic
sum for $\tau_\kappa(n)/n$ (iterate the sum over one factor).

## 4. A bound uniform at the square root

Write $c\asymp C,d\asymp D,e\asymp E$ for dyadic intervals,
$Y=CDE$. In this section retain boxes intersecting $X/L^{20}<t\le X$,
so $X/L^{20}\ll Y\ll X$. For each **fixed** rough $a\le\sqrt X$
the number of long rows of either specified sign in the box is

$$
 \boxed{\quad \ll Y/(aL^4).\quad}
 \tag{6}
$$

One can also fix $b$ instead when $b\le X^{0.501}$, replacing $a$
by $b$ in (6). The estimate is an upper bound and does not require
prime weights in a ternary divisor theorem.

**Distribution input.** Use the smooth three-factor form of the
Friedlander–Iwaniec estimate, as stated in
[Kowalski, Bourbaki 1084, pp. 28–29](https://www.bourbaki.fr/TEXTES/1084.pdf#page=29).
For a box of product scale $Y'$ and smooth dyadic weights, the sum in
a unit class modulo $q\le (Y')^{1/2+1/230-\delta}$ differs from its
unit-class average by $O_{J,\delta}(Y'/(q(\log Y')^J))$ for each fixed
$J$. The average is the sum **coprime to $q$** divided by $\varphi(q)$,
as in [the definition of distribution in Fouvry–Kowalski–Michel](https://arxiv.org/pdf/1304.3199#page=1).
The coprimality qualification matters for composite $q$. We only need
fixed smooth majorants of dyadic intervals and the all-moduli exponent.

**Application.** Call the fixed binary factor $f$ and the remaining
one $b_0$. Majorize the three boxes by fixed smooth nonnegative
cutoffs equal to one on the boxes, of product integral $I\asymp Y$.
Take all integers in them with $cde\equiv\epsilon\bmod f$, and put
$w=b_0cde$, $b_0=(cde-\epsilon)/f$. We can drop order and squarefreeness
for this upper bound. Sieve at odd primes with $Z=X^{1/2000}$.
For odd squarefree $h\le Z^2$ expand $h\mid w$ prime by prime.

* Either $p\mid b_0$, forcing $p\nmid cde$, or $p$ divides at least
  one of $c,d,e$. Expand this latter union by inclusion-exclusion.
* Let $h_0$ be the product assigned to $b_0$, and $r_1,r_2,r_3$
  the products assigned to the ternary variables. Put $R=r_1r_2r_3$.
  Then $h\le Rh_0$, $R\le h^3$, $(R,fh_0)=1$. After division by
  the $r_i$ the new congruence is in the unit class
  $\epsilon R^{-1}$ modulo $q=fh_0$.
* We have $Y'=Y/R\ge X^{0.997-o(1)}$ and $q\le X^{0.502}$, within
  the stated range with $\delta=1/10000$. Each new length is
  at least $X^{0.199}$ up to fixed factors. The main term is
  $I(\varphi(q)/q)^2/(Rq)$. Indeed each free variable contributes
  the density $\varphi(q)/q$ and the class average divides by
  $\varphi(q)$. The individual coprime sums follow by elementary
  inclusion-exclusion with $O(\tau(q))$ errors, absorbed with any
  fixed logarithmic saving.

Consequently $M(h)$ has main term $(I/f)(\varphi(f)/f)^2g(h)$ with

$$
 g(p)=1-(1-1/p)^3+(1-1/p)^2/p,\qquad
 1-g(p)=(1-1/p)^2(1-2/p).
$$

The first part is the union on $c,d,e$. The second is the additional
condition $p\mid b_0$ with all three factors units. The error is
$\ll_J 8^{\omega(h)}Y/(fh L^J)$ since there are at most eight
choices per prime and $Rh_0\ge h$. The sum in (5) therefore costs
arbitrarily little on a logarithmic scale by
$\sum_{h\le Z^2}\mu^2(h)C_2^{\omega(h)}/h\ll L^{C_2}$ and a large
enough $J$. Taking $\kappa=4$ proves (6).

**Summation.** Use $a\asymp A_0$ and $Y\asymp X/2^j$. A box with
$a,c,e$ scales specified determines $D$ up to boundedly many choices.
In a dyadic interval of scale $A_0$, the rough $a$ have reciprocal
sum $\ll 1/L$. Indeed $X^{1/3}<a<\sqrt X$ allows only primes and
products of two primes. Apply the prime-counting upper bound to
the last factor and sum the first prime reciprocally in a fixed power
range. Thus each choice of the three scales costs $O(Y/L^5)$.
There are $O(L^3)$ choices, and summing $Y$ geometrically proves
$S_\epsilon\ll X/L^2$. The omitted $t\le X/L^{20}$ cost
$O(X/L^{20})$ since $A\le7,B\le6$.

For a **single dyadic interval** of $X/(be)$, the relation
$b=(t-\epsilon)/a$ fixes $A_0/E$ up to constant factors at fixed $j$.
This leaves $O(L^2)$ choices and proves $O(X/L^3)$ per interval.
The same reasoning applies to $ak/X$ or to a fixed dyadic interval
of $a$. In particular, for $H\ge1$,

$$
 \#\{be\ge X/H\}\ \le\ \#\{X<ak\le HX\}
 \ \ll\ (1+\log H)X/L^3
 \tag{7}
$$

among long rows, using $(ak)(be)\le X^2$.
Similarly the region $a\le X^{1/3}H$ costs
$O((1+\log H)^3 X/L^5)$. Indeed $c<d<e<a$ and $t\asymp X/2^j$
force $c,d,e\gg X^{1/3}/(2^j H^2)$ there. Sum
$2^{-j}(1+\log H+j)^3$.

## 5. Retaining the two primes in the interior

Here is a different distribution estimate with a computable leading
constant. Restrict $c,d$ to primes above $u$ in separate intervals
inside their boxes, and $e$ to squarefree rough integers in a third
interval. The intervals may be as short as desired. Keep
$C,D,E\gg X^{1/5}$ and $X/L^{20}\ll Y=CDE\ll X$. Let $T$ count
these triples and let $T_q$ count those with $cde\equiv\epsilon\bmod q$. For any fixed $J,B>0$, there is $F$ such that

$$
 \boxed{\quad
 \sum_{\substack{q\le \sqrt X/L^F\\q\ {\rm odd}}}
 B^{\omega(q)}
 \left|T_q-\frac{T}{\varphi(q)}\right|
 \ll_{J,B} X/L^J .
 \quad}
 \tag{8}
$$

The result also holds after imposing $(cd,e)=1$ and $c\ne d$.
This is a distribution result for the **actual prime factors**,
averaged after the switch. No assumption on primes beyond the
square-root level is required.

**Proof.** Group $k=cd$ into coefficients $\alpha_k$ of size at most
two and let $\beta_e$ be the third indicator. Put $K=CD$.
For the principal character the missing triples with $(cde,q)>1$
are $O(YL/u)$, by the union bound on prime divisors of $q$ exceeding
$u$. After division by $\varphi(q)$ the sum of these errors is
negligible. For now omit the weight $B^{\omega(q)}$.

For a nonprincipal character induced from conductor $f$ write $q=fr$.
The induced sums are primitive character sums with the extra
restrictions $(k,r)=(e,r)=1$. For $f\le L^M$, apply
[Siegel–Walfisz in character form](https://personal.science.psu.edu/rcv4/571s25/Class571-06.pdf#page=13)
to the prime $c$, by partial summation and removal of prime powers.
Excluding primes dividing $r$ costs $O(L)$ more in this variable.
Thus we save any prescribed power of $L$, enough for the
$O(L^{2M})$ characters since $\sum_{r\le X}1/\varphi(r)=O(L)$.

For larger conductors fix $r$ and group $f\asymp V$.
Cauchy–Schwarz and the
[multiplicative large sieve, Theorem 3.2](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/Parkcitylectures.pdf#page=49)
on each variable bound this group's contribution by

$$
 \ll \frac{\sqrt{KE(K+V^2)(E+V^2)}}{V\varphi(r)}
 \ll \frac{Y/V+\sqrt{Y}(\sqrt K+\sqrt E)+V\sqrt{Y}}{\varphi(r)}.
$$

Indeed $1/\varphi(fr)\le1/(\varphi(f)\varphi(r))$,
and the restriction from $r$ stays fixed while applying the large sieve.
Both $K,E$ are at most $O(X^{4/5})$. Take $M,F$ large to absorb
the $O(L)$ conductor ranges and the $O(L)$ reciprocal totient sum.
The latter estimate follows by expanding
$r/\varphi(r)=\sum_{d\mid r}\mu^2(d)/\varphi(d)$.

To restore the weights, the absolute discrepancy is trivially
$O(YL/q)$ since each rough product in these boxes has bounded
multiplicity. Cauchy–Schwarz against the unweighted result costs only
a fixed power of $L$ using $\sum_{q\le X}B^{2\omega(q)}/q\ll_B L^{O_B(1)}$.
Finally the triples with repeated factors have $t$ divisible by $p^2$
for some $p>u$, hence there are $O(X/u)$ of them by bounded
multiplicity. Their weighted contribution on the congruence side is
$O(X^{1+o(1)}/u)$ by bounding the weighted divisor sum of each
$t-\epsilon$ by $X^{o(1)}$. This proves (8).

### What this gives for the last factor

Take a dyadic block of squarefree rough $a\asymp A_0$ with
$X^{1/3}<a\le X^\theta$, $\theta<1/2$ fixed. Use (5) for $w=b$,
sieving odd primes, with

$$
 Z^2=\frac{\sqrt X}{2 A_0 L^F},\qquad g(p)=\frac1{p-1}.
$$

Here the block is contained in $[A_0,2A_0]$. For $h\le Z^2$ on the
support, $h<u$ for large $X$, and $(a,h)=1$. The modulus $ah$ in (4)
uniquely determines $a,h$ by separating primes above $u$. Thus (8)
sums **all** the error terms in (5), even with their divisor weights.
The main term before sifting is $T\sum_a 1/\varphi(a)$.
This time $\kappa=1$ and

$$
 G(Z)\sim\frac{\log Z}{\mathfrak S},
 \qquad
 \frac12\prod_{p>2}(1+1/(p-2))(1-1/p)=1/\mathfrak S.
$$

Writing $\alpha=\log a/L$, the resulting upper bound for the box is

$$
 \frac{\mathfrak S}{L}\,
 T\sum_a\frac{2+o(1)}{\varphi(a)(1/2-\alpha)}
 +O_J(X/L^J).
 \tag{9}
$$

The $o(1)$ is uniform for fixed $\theta$. Restrict the box to the
required order and size conditions as in Section 6 below. Squarefreeness
of $ab$ can be dropped for the upper bound. The Selberg sieve has
majorized the roughness test on $b$ using only moduli through $Z^2$.
Nothing in (8) evaluates the full test.

## 6. The asymptotic before the last filter and the explicit bound after it

Let $U_\epsilon(\theta)$ count the long rows with $a\le X^\theta$,
retaining squarefree rough $a$ and $t$, and allowing **any** $b$
compatible with the equation, order and endpoints. Write
$S_\epsilon(\theta)$ for the same count with the full sample restrictions.
For $1/3\le z\le1/2$ put

$$
 \rho(z)=\frac{1+\log(\max(1,5z-1))}{z},\qquad
 \ell(z)=\max(1/5,1-2z),
$$
$$
 J(\alpha)=\int_{1/3}^{\alpha}
 \rho(z)\frac{\log((1-z-\ell(z))/\ell(z))}{1-z}\,dz .
$$

Then for fixed $1/3<\theta\le1/2$,

$$
 U_\epsilon(\theta)=\frac X L
 \left(\int_{1/3}^{\theta}\rho(\alpha)J(\alpha)\,d\alpha+o(1)\right).
 \tag{10}
$$

For fixed $1/3<\theta<1/2$ we have

$$
 \limsup_{X\to\infty}
 \frac{S_\epsilon(\theta)}{\mathfrak S X/L^2}
 \le \int_{1/3}^{\theta}
 \frac{2\rho(\alpha)J(\alpha)}{1/2-\alpha}\,d\alpha.
 \tag{11}
$$

**Derivation for $\theta<1/2$.** In (8) use $h=1$ for (10) and
the upper sieve (9) for (11). The variables are now separated.
In the scale $X^z$ through the square root, the rough squarefree
density per integer is $(\rho(z)+o(1))/L$ in a fixed-ratio interval.
This formula also holds down to $z=1/4$. The prime term is $1/(zL)$.
For two primes, sum over the smaller $p$ with
$\log p/L=y\in(1/5,z/2)$ and apply the prime number theorem to the
larger. The extra term, for $z>2/5$, is

$$
 \frac1L \int_{1/5}^{z/2}\frac{dy}{y(z-y)}
 =\frac{\log(5z-1)}{zL}.
$$

The range within a fixed ratio of the square root contributes
$O(1/L^2)$ to the density by counting both primes in bounded-ratio
intervals. The same proof works at the transition $z=2/5$.
For the $a$ sum, $1/\varphi(a)=(1+O(1/u))/a$ on the sample.

Write $\gamma=\log c/L$, $\eta=\log d/L$, and $w=t/X$.
For fixed $c,d$, an interval of length $\Delta w$ gives length
$X\Delta w/(cd)$ in the $e$ variable. Hence the prime reciprocal measures for $c,d$
are $d\gamma/\gamma$ and $d\eta/\eta$, and the $e$ density gives
$\rho(z)/L$ with $z=1-\gamma-\eta$ in the limit.
The reciprocal measure for $a$ is $\rho(\alpha)d\alpha$.
The limiting inequalities are

$$
 1/5<\gamma<\eta<z<\alpha<\theta,\qquad 0<w<1.
$$

Indeed $ak>X$ means $a>e/w$. The condition $a<b$ is automatic
away from the square-root boundary for $w$ bounded below.
The $w$ integral gives one. At fixed $z$ integrate
$1/(\gamma(1-z-\gamma))$ from $\ell(z)$ to $(1-z)/2$,
which yields the logarithm divided by $1-z$ in $J$.

Here are details justifying the box limits. First discard
$t\le X/L^{20}$. Even with unrestricted $b$, a fixed $m$ has
boundedly many rough squarefree divisors because it has at most four
prime factors above $u$. On the rest use intervals of ratio
$1+\delta$ for $a,c,d,e$ with $\delta>0$ fixed. The $O_\delta(L^4)$
boxes allow the errors of (8) and (9) to be summed by increasing $J$
in their error bounds. For (10) use boxes inside and boxes meeting
the region. For (11) use the outer cover only. For $w\ge w_0>0$
the prime number theorem and the preceding two-prime calculation
apply uniformly. Boundaries in the exponent variables have limiting
measure zero and the fixed-ratio uncertainty at $w=1$ costs
$O(\delta)$ after normalization. The part $w\le w_0$ costs $O(w_0)$
on the respective scales by the dyadic version of the same bounds.
Indeed each triple box has $T\ll Y/L^3$ and the reciprocal $a$ sum
in one dyadic interval is $O(1/L)$. At fixed product scale there are
$O(L^3)$ choices and (9) gives one more logarithm.
Now let $\delta,w_0$ tend to zero.

**The endpoint of (10).** For fixed rough $a$ count first all
$t\le X$, $t\equiv\epsilon\bmod a$ which are rough. Each has at most
six ternary splits. On this progression use (5) with $w=t$,
$g(p)=1/p$, $Z=X^{1/10}$. The error per divisibility test is $O(1)$
since all tested primes are coprime to $a$. The result is
$\ll X/(aL)$, uniformly through $\sqrt X$. Summing over
$X^{1/2-\delta}<a\le\sqrt X$ gives
$O((\delta+1/L)X/L)$ as required. The fully filtered count has
the analogous bound $O((\delta+1/L)X/L^2)$ by (6).
In particular $U_\epsilon(1/2)\asymp X/L$ and
$S_\epsilon/U_\epsilon(1/2)\ll1/L$ unconditionally.

**Numerical certificate.** At $\theta=2/5$ the integral in (11)
reduces to

$$
 \int_{1/3}^{2/5}\frac{2}{\alpha(1/2-\alpha)}
 \int_{1/3}^{\alpha}\frac{\log(z/(1-2z))}{z(1-z)}\,dz\,d\alpha .
$$

On a uniform grid of 2,000 intervals use the right endpoint for
the logarithm and the left endpoint for $z(1-z)$. Bound the whole
inner integral by the accumulated rectangles through the current
right endpoint. The outer multiplier is increasing. For the logarithm
at $z$ use $r=(3z-1)/(1-z)\in[0,1/3]$ and

$$
 \log(z/(1-2z))\le
 2\sum_{j=0}^{5}\frac{r^{2j+1}}{2j+1}+
 \frac{2r^{13}}{13(1-r^2)}.
$$

The [exact rational check](checks/test_switched_semiprimes.py)
rounds upwards and gives at most $11527687401/125000000000<0.093$.
Thus for $S_{>}$ denoting the total long cost in both orientations
with $a>X^{2/5}$, equation (2) gives the unconditional inequality

$$
 \boxed{\quad N\ge C_{\le X}-S_{>}-(0.186+o(1))\mathfrak S X/L^2.\quad}
 \tag{12}
$$

This is a cost allowance in the signed test. Its normalization uses
the twin singular series, with no hypothesis about $N$.

## 7. A numerical upper bound even at the square root

The integrand in (11) has a pole at $1/2$. We can avoid integrating
through that pole by first bounding the number of large divisors of
each individual binary member and then interchanging the members
on the four-prime exception.

Let $F(m)$ indicate four prime factors on the eligible sample and
let $T_*(t)$ count eligible ternary splits with $e<cd$.
Extend these functions by zero off the eligible sample.
Use $R(m)$ for the indicator of eligibility. For one orientation,
the long cost with $a>X^{2/5}$ is bounded by

$$
 \sum_{t=m+\epsilon} T_*(t)R(m)
 +2\sum_{t=m+\epsilon} F(m)\big(R(t)+2F(t)\big).
 \tag{13}
$$

To see this, count smaller binary divisors in $(X^{2/5},\sqrt m)$.

* For two prime factors there is at most one. For three, two such
  prime divisors and the remaining prime would have product greater
  than $X$. If a two-prime divisor lies below $\sqrt m$, the third
  prime is above $\sqrt m$ and neither constituent can exceed
  $X^{2/5}$, since their product would exceed $X^{3/5}$.
* For four prime factors all individual primes are below $X^{2/5}$.
  Only pairs are possible and at most one per complementary pair
  lies below $\sqrt m$. This gives at most three.

Thus the multiplicity is at most $R(m)+2F(m)$. Similarly
$T_*(t)\le R(t)+2F(t)$ since for four primes the largest ternary
part is a product of two. In each pairing only the smaller product
can be $e$. Every long split has $e<\sqrt X<cd$, so this proves (13).

Here are two distribution bounds for the opposite member, for the
two sequences $V=T_*$ and $V=F$. They apply with either sign.
For brevity sum over $t$ in the member interval and write $s=t\pm2$.
They are

$$
 \begin{aligned}
 \sum V(t)R(s)&\le (C_0+o(1))\frac{\mathfrak S}{L}\sum V(t)+o(X/L^2),\\
 \sum V(t)F(s)&\le (C_1+o(1))\frac{\mathfrak S}{L}\sum V(t)+o(X/L^2),\\
 C_0&=(3/10-\tfrac14\log(5/4))^{-1}<4.096,\qquad
 C_1=2\log(3/2)<0.811 .
 \end{aligned}
 \tag{14}
$$

For $T_*$ use (8) on the same boxes as before. For $F$, count
ternary splits with composite $e$, $e<cd$, $c<d<e$.
Each four-prime product occurs exactly **three** times, once for each
pairing with the smaller pair as $e$. Indeed every pair exceeds
$X^{2/5}$ while every single prime is smaller. Conversely this type of
split forces exactly four primes. Divide by three.
Restriction to composite $e$ is allowed in (8) since only boundedness
of its coefficient is needed, and the small-conductor estimate uses $c$.
Hence the box proofs and the boundary estimates of Section 6 apply
to both sequences, with no $a$ sum. In particular

$$
 \frac{L}{X}\sum T_*(t)\to J(1/2)<0.364,\qquad
 \frac{L}{X}\sum F(t)\to
 F_0=\frac13\int_{2/5}^{1/2}
 \frac{\log(5z-1)\log(4-5z)}{z(1-z)}\,dz<0.015.
 \tag{15}
$$

For the first line of (14) use (5) with
$Z^2=\sqrt X/L^F$ (here $F$ in an exponent denotes the saving parameter
of (8)), $g(p)=1/(p-1)$ and support on odd primes through $u$.
From the unrestricted $G(Z)$ of Section 5 we must delete moduli
containing a prime $p>u$. Such a modulus contains only one such prime,
and $Z/p<u$. The loss is exactly $\sum_{u<p\le Z}G(Z/p)/(p-2)$.
Thus the restricted $G$ divided by $L/\mathfrak S$ tends to

$$
 1/4-\int_{1/5}^{1/4}(1/4-y)\frac{dy}{y}
 =3/10-\tfrac14\log(5/4).
$$

This limit follows by partial summation, first keeping $Z/p$ above
a fixed small power of $X$ and then using $G(y)\ll1+\log y$ in
the tail. This proves the claimed $C_0$.

For the second line of (14) use the inequality

$$
 F(s)\le R(s)\sum_{\substack{p\mid s\\ u<p\le X^{3/10}}}
 \frac{3/10-\log p/L}{1/5}.
$$

For four primes the sum without truncation is at least one by
$\log s\le L$. Discarding negative weights preserves the bound.
After fixing $p$, sieve the remaining factor $s/p$ with
$Z^2=\sqrt X/(pL^F)$. All primes in this sieve are smaller than $u$,
so (8) with $q=ph$ again controls the total error, since the support
determines $p$. As in (9) the main term has multiplier
$(2+o(1))\mathfrak S/((p-1)L(1/2-\log p/L))$.
Summing the weights gives

$$
 \int_{1/5}^{3/10}\frac{2(3/10-y)}{(1/5)y(1/2-y)}\,dy
 = 2\log(3/2).
$$

Combining (11), (13), (14) and (15), the upper constant for the
**whole** long term in units of $\mathfrak S X/L^2$ is at most

$$
 2\left(\text{integral in (11) at }2/5
 + C_0 J(1/2)+2F_0(C_0+2C_1)\right)<3.504 .
 \tag{16}
$$

The [rational check](checks/test_switched_semiprimes.py) bounds this
expression by $700698893699/200000000000$. It continues the grid
from $2/5$ to $1/2$ with 2,000 more intervals, taking right endpoints
for $\log(5z-1)$ and left endpoints for $\log(4-5z)$ and $z(1-z)$.
This avoids any reliance on floating-point quadrature.

## 8. Measurements and remaining problem

These are counts of factorizations, so a start may be counted several
times. The table combines the two signs.

| $x$ | All mixed | Long before filtering $b$ | Comparison | Trial filter | Long on full sample | $2be\ge X$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 58 | 17 | 17.37 | 17 | 8 | 4 |
| $10^5$ | 796 | 260 | 256.11 | 253 | 78 | 17 |
| $10^6$ | 7,131 | 2,688 | 2,748.60 | 2,454 | 662 | 146 |
| $10^7$ | 57,969 | 27,222 | 27,510.92 | 23,515 | 5,874 | 1,096 |
| $10^8$ | 632,247 | 301,798 | 305,664.41 | 247,280 | 58,810 | 9,037 |

The comparison replaces the condition $a\mid t-\epsilon$ by
$1/\varphi(a)$, summing over the same squarefree rough $a$ with
$X/k<a<\sqrt{t-\epsilon}$. The trial filter requires
$a P^-(b)>\lfloor\sqrt X\rfloor$. It illustrates the available
divisor sizes with the logarithmic loss removed. Equation (9) uses
a weighted quadratic form. The full sample also requires
squarefreeness of $ab$. At $10^8$ the two signs give 29,363 and
29,447 long rows.

The [C++ scan](checks/switched_semiprimes.cpp) factors the ternary
member and enumerates possible $a$. The [Python check](checks/test_switched_semiprimes.py)
enumerates $(b,e)$, walks (3) and independently recomputes all
integer count columns at seven endpoints through $10^6$. In the
[13-row data](checks/switched_semiprimes.csv), `near` means $ak\le2X$,
`balanced` means $4a^2\ge X$, and `corner` means $a^3\le8X$, all on
the fully restricted long rows. From the `checks` directory run

```sh
g++ -O3 -std=c++17 -Wall -Wextra switched_semiprimes.cpp -o switched
./switched > reproduced.csv
diff switched_semiprimes.csv reproduced.csv
python3 -B test_switched_semiprimes.py
```

The final five columns measure the loss in (13) directly. For each
eligible split $t=cde$ with $e<cd$ and eligible neighbor $m$ let

$$
 \nu=\#\{a\mid m:\ \max(X^{2/5},X/k)<a<\sqrt m\}.
$$

The column `small` counts long rows through $a=X^{2/5}$, `splits`
counts these eligible splits, `absent` counts $\nu=0$, and `extra`
sums $(\nu-1)_+$. The column `allowance` is the second sum in (13),
including the coefficient two. Thus the exact count at $10^8$ is

$$
 58{,}810=3{,}412+596{,}482-542{,}515+1{,}431.
$$

Here `extra` is at most the allowance of 26,138. The larger loss
is in the first sum of (13). At this endpoint **90.95%** of the
596,482 eligible splits have no large divisor in the required
interval on their neighbor. This is a finite observation.
Both programs check the decomposition.

Equation (7) lets us discard the shortest progression ranges at the
scale of a fixed positive margin. Equation (16) gives a finite constant
but spends most of it by replacing the actual large-divisor test by
one on every eligible neighbor of a balanced ternary split. That loss
is visible already in (13). The [next study](ABSENT_DIVISORS.md) gives a
positive lower bound for the number of these neighbors having
**no** divisor in $(\max(X^{2/5},X/k),\sqrt m)$. It also pairs the
two orientations and lowers the constant in (16) to 2.934.
The signed sum $C_{\le X}$ also needs a lower estimate. Neither the
individual bounds nor the finite counts prove that the difference in
(2) is positive for arbitrarily large cutoffs.
