# Pairing complementary divisors at gap two

The [small-factor argument](CANCELLATION.md) paired $d$ with $pd$.
Here the second pairing is $d$ with $b/d$. It leads to a different
weight with three useful properties.

* It gives the same target for the mixed-pair problem after an explicit
  change of normalization.
* It vanishes on **every partner with 3, 5, 7, ... distinct prime
  factors**. No averaging is involved.
* The two-factor terms are positive and the four-factor terms are
  nonpositive. There is a closed form for each. The higher even terms
  need not have a fixed sign.

Section 4 proves the first moment at gap two using the distribution
estimates from the earlier notes. Section 6 computes the contribution
of each even factor count for ordinary integers. For the actual trials,
the remaining open question is whether the sum of those even contributions
has the predicted size.

## 1. Setup and main result

Use the [mixed trials](MIXED.md) with $p_n^2\le a+2<p_{n+1}^2$,
$3\le n<N$. The composite member $c$ survives through $p_n^\alpha$.
Its partner $b$ equals $c+2$ for CP and $c-2$ for PC. Work separately
with either sign, keeping the gap fixed. Write

$$
 P=p_N,\quad X=P^2,\quad L=\log X,\quad
 L^{-A}\le\delta=1-\alpha\le1/10,
$$

where $A>0$ is fixed. Let $M$ count trials with prime partner and put

$$
 R=\sum_{\rm trials}\frac1{\log b},\qquad
 \mathfrak S=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad
 Z=\mathfrak S\log((2-\alpha)/\alpha)\frac X{L^2}.
$$

Products indexed by $p$ are over primes. We have $\mathfrak S R\sim Z$
by [MIXED.md, Section 2](MIXED.md).

Write $b=\prod_{j=1}^k r_j$ as the product of its **whole prime-power
blocks**, one $r_j=p^{v_p(b)}$ for each distinct prime $p\mid b$.
Then $k=\omega(b)$. A unitary divisor $d\parallel b$ satisfies
$(d,b/d)=1$, so it is exactly a product of a subset of the blocks.
Define

$$
 H(b)=\sum_{d\parallel b}(-1)^{\omega(d)}
       \left(1-\frac{2\log d}{\log b}\right)_+,\qquad
 E_k=\sum_{\substack{\rm trials\\ \omega(b)=k}}H(b).
$$

For example $45=9\cdot5$ has two blocks. Its unitary divisors are
$1,5,9,45$. Splitting a repeated prime between the two complementary
divisors would spoil the parity argument.

The fixed-gap first moment is

$$
 \boxed{\sum_{\rm trials} H(b)=2\mathfrak S R+
 O_A\left(Z L^{-1/30}\right).} \tag{1}
$$

The implied constant can depend on $A$. Put $E_{\rm even}=\sum_{m\ge1}E_{2m}$
and let $Q_*$ count trials with a higher prime power as partner, with
weight one per partner. There is an **exact finite identity**

$$
 \sum_{\rm trials}H(b)=M+Q_*+E_{\rm even},\qquad 0\le Q_*\le20P.
 \tag{2}
$$

The prime-power estimate uses injectivity of the partner map and the
bound from [MixedSlope.lean](BitstringSieve/MixedSlope.lean). Thus

$$
 M\sim Z \quad\Longleftrightarrow\quad E_{\rm even}\sim Z.
$$

In terms of the [original Möbius tail](MIXED.md) at
$K=\lfloor X^{2/5}\rfloor$ this gives
$T_K=\mathfrak S R-E_{\rm even}+O_A(Z L^{-1/30})$, since the
original short sum is $\mathfrak S R+O_{A,J}(X/L^J)$ for any fixed
$J$ and both prime-power corrections are $O(P)$.
This reduction uses all trials. It has no lower cutoff on the prime
factors of $b$.

## 2. Why the odd terms vanish

Let $x_j=\log r_j/\log b$, so $\sum x_j=1$. For a list $S$ of block
sizes define the centered differences

$$
 D_\varnothing(t)=t_+,\qquad
 D_{S\cup\{x\}}(t)=D_S(t+x)-D_S(t-x).
$$

Each block has its own label. Expanding yields

$$
 H(b)=D_S(0)=\sum_{I\subseteq S}(-1)^{|I|}
                   \left(1-2\sum_{i\in I}x_i\right)_+.
$$

For $k=1$ the result is one. For $k\ge2$ the affine part of
$t_+=(t+|t|)/2$ vanishes after two differences. This leaves an even
function before taking differences, so reflection gives
$D_S(-t)=(-1)^k D_S(t)$. Equivalently, a subset and its complement
give equal absolute values with opposite signs for odd $k$.
Thus $E_3,E_5,\ldots$ vanish term by term. This proves (2).

For $0\le u\le v$ the second difference is a trapezoid,

$$
 D_{\{u,v\}}(t)=\min(2u,(u+v-|t|)_+).
$$

If $k\ge3$ and the largest block is at least the sum of the others
in log coordinates, the score vanishes. Indeed take that difference
last. The earlier differences evaluate an affine function at one end
and zero at the other. In integer coordinates the condition is
$\max r_j\ge\sqrt b$.

## 3. The first two even classes

Let $x_1\le\cdots\le x_k$. Then

$$
 \begin{aligned}
 k=2:\quad H(b)&=2x_1,\\
 k=4:\quad H(b)&=-2\min(2x_1,(1-2x_4)_+).
 \end{aligned} \tag{3}
$$

The four-block expression is twice the difference of the trapezoid
at $x_4+x_3$ and $x_4-x_3$. The first value is zero. In particular
the sign and magnitude need only the smallest and largest blocks.
Only four-block partners with **every block below the square root**
can offset the positive two-block contribution.

There is no general sign rule from the number of blocks alone above
four. Section 7 records both signs for six blocks. The identities
refer to the new weight $H$. The [earlier numerical study](CANCELLATION.md)
used a different signed weight, removed multiples of 3 and 5, and
grouped by the number of factors with multiplicity.

## 4. Proof of the fixed-gap first moment

The weight in (1) runs right up to $\sqrt b$. The distribution estimate
of [MIXED.md, Section 3](MIXED.md) applies below $\sqrt X/L^C$.
The missing interval matters here because the parity identity needs the
exact midpoint. We switch the roles of the factorizations and retain
cancellation among the small prime-power blocks.

### 4.1 Below the midpoint

Choose a desired saving $O_{A,J}(X/L^J)$ with $J>A+5$. Remove
$b<X/L^F$ for a sufficiently large fixed $F$. This costs
$O(XL^{1-F})$ for $H$ by the divisor bound. In the retained range
$c=pq$ with $p\le q$ prime and $X^{0.43}<p\le\sqrt X$, by
[MIXED.md, Section 2](MIXED.md). Let $D_0=\sqrt X/L^C$ with $C$
sufficiently large compared with $F,J$ and the auxiliary exponents below.
Then $D_0<\sqrt b$ on the retained range.

For odd $d\le D_0$ put $\sigma(d)=(-1)^{\omega(d)}$. Use

$$
 \mathbf1_{d\parallel b}
   =\sum_{e\mid d}\mu(e)\mathbf1_{de\mid b}.
$$

Terms with $e>L^G$ can be discarded for a large fixed $G$. On the
actual side their total absolute contribution is at most

$$
 X\sum_{e>L^G} e^{-2}\sum_{j\le D_0/e}j^{-1}
 \ll XL^{1-G},
$$

by $d=ej$ and injectivity of $b$. On the main-term side the same
bound with an extra power of $L$ follows from
$1/\varphi(m)\ll L/m$ for $m\le X$.

For $e\le L^G$ use the rectangle estimate from the mixed study
at moduli $de\le\sqrt X/L^{C-G}$. Its proof uses the
[multiplicative large sieve](https://kskedlaya.org/ant/chap-bombieri2.html).
On each rectangle freeze $1/\log b$ as in Section 4 of that study.
Only logarithmically many powers of $L$ are lost. More explicitly,
each modulus occurs at most $L^G$ times, and the absolute divisor
weight per partner before cancellation is at most $\tau(b)^2$.
The boundary argument of the mixed study therefore applies with
$\sum_{b\le X}\tau(b)^4\ll XL^{15}$ and a sufficiently fine
logarithmic mesh. Choose the grid first, then $C$ large enough to
supply the required saving for every cell.

Restoring the $e$-sum on the main-term side gives the density

$$
 \sum_{e\mid d}\frac{\mu(e)}{\varphi(de)}
 =\frac1{\varphi(d)}\prod_{p\mid d}(1-1/p)=\frac1d.
$$

In particular the density here is $1/d$, including when $d$ contains
a prime square. Denote the number of trials by $n$. After restoring
the removed initial range in the main term, the short contribution is

$$
 n\sum_{\substack{d\le D_0\\d\ {\rm odd}}}\frac{\sigma(d)}d
 -2R\sum_{\substack{d\le D_0\\d\ {\rm odd}}}\frac{\sigma(d)\log d}d
 +O_{A,J}(X/L^J).
$$

The Dirichlet series of the first sum factors as

$$
 \prod_{p>2}\left(1-\frac1{p^{1+w}-1}\right)
   =\frac{B(w)}{\zeta(1+w)},\qquad B(0)=\mathfrak S.
$$

At two the factor of $B$ is $(1-2^{-1-w})^{-1}$. At an odd prime it is
$1-1/(p^{1+w}-1)^2$. Thus the coefficients of $B$ are absolutely
summable with a small positive power weight. Convolution and the
[Mertens function estimate](https://webpages.charlotte.edu/aroy15/image/krr-class.pdf#page=1)
as in [MIXED.md, Section 4](MIXED.md) justify evaluating both the
series and its first derivative at zero with arbitrary logarithmic
saving. The value is zero and the derivative is $\mathfrak S$.
This gives $2\mathfrak S R+O_{A,J}(X/L^J)$ below $D_0$.

### 4.2 Keeping the signs near the square root

An earlier version lost a factor $L$ when comparing an upper bound
with $Z\asymp\delta X/L^2$. Counting **all** divisors in this band
and multiplying by the maximum weight does not give the claimed
saving. We give a replacement argument and a weaker rate in (1).

Put $h=C\log L$ with $C$ as in Section 4.1. Choose a smooth function
$\psi$ equal to one on $(-\infty,1]$ and zero on $[2,\infty)$, with
$0\le\psi\le1$. For $u=\log(\sqrt b/d)$ write the weight as
$2u_+(1-\psi(u/h))/\log b$ plus $2f(u)/\log b$, where

$$
 f(u)=u_+\psi(u/h).
$$

The first part is supported on $d\le D_0$. It still gives
$2\mathfrak S R+O_{A,J}(X/L^J)$. Indeed its dependence on $\log b$
is uniformly Lipschitz on the retained range, so the same rectangle
argument applies. In the model the change is supported on
$d\ge \sqrt b\,e^{-2h}\ge \sqrt X/L^{2C+F/2}$. As a function of $d$
the change has bounded variation uniformly in $b$, so partial
summation with the first series estimate in Section 4.1 suffices.

To bound the second part put

$$
 T=L^{1/2},\qquad y=e^T,\qquad V=B T\log L
$$

for a sufficiently large fixed $B$. Let $a_0$ be the full part of
$b$ supported on primes at most $y$. Discard $\log a_0>V$ at cost
$O_{A,J}(X/L^J)$. Indeed, even summing $\tau(b)$ over all such integers
costs at most

$$
 \ll XL e^{-V/T}
 \prod_{\ell\le y}(1-\ell^{-1+1/T})^{-2}
 \ll XL^{1-B}T^2 .
$$

Here $\ell$ ranges over primes. We used submultiplicativity of $\tau$
and $\sum_{\ell\le y}(\ell^{1/T}-1)/\ell\ll1$ by the prime harmonic
sum with log weight.

Write $b=a_0 dr$ with $d\parallel b/a_0$, so $d,r$ have no prime
factor at most $y$. All choices of the small part of a unitary
divisor can now be summed **before** taking absolute values. With
$x=\log(\sqrt b/d)$ their signed contribution, apart from the
factor $2\sigma(d)/\log b$, is

$$
 F_{a_0}(x)=\sum_{s\parallel a_0}\sigma(s)f(x-\log s).
$$

It is supported in $[0,V+2h]$. We will bound the number of possible
$(d,r)$ in each unit interval of $x$ and then sum the local suprema
of $|F_{a_0}|$. Dropping $(d,r)=1$ is harmless at this stage.

### 4.3 A counting bound in each interval

For fixed $a_0$ and $i\le x<i+1$ meeting this support, the number
of such factorizations of retained partners is at most

$$
 \ll_A \frac{\delta X}{a_0 L T^2}(\log L)^{O(1)}
       + X^{0.93}. \tag{4a}
$$

To see this, work on $D\le c<2D$ for dyadic $D$ and fix the smaller
prime $p$ of $c=pq=a_0dr\pm2$. Here $p>X^{0.43}$ and $a_0=X^{o(1)}$.
Write $\eta=\min(1,\delta L)$. The moving threshold and $p\le q$
restrict $c$ to an interval of length $O_A(\eta D)$ since

$$
 p^2\le c\le p^{2/\alpha}(1+O_A(L^{-A-3})).
$$

On this dyadic piece $\alpha\log D/2-O(1)\le\log p\le
\log D/2+O(1)$, giving $\sum_p1/p\ll\delta+1/L$ by dyadic prime
counting. For $U=\sqrt D e^{-i}$ we have $d\asymp U$.
Cut $d$ into $O(1/\eta)$ intervals of ratio $1+\eta$. Each gives
an enclosing box of side lengths $O(\eta U),O(\eta D/(a_0 U))$,
using $r=(c\mp2)/(a_0 d)$. Both variables are $X^{1/2+o(1)}$.

First impose $p\mid a_0dr\pm2$. Sieve the quotient $q$ by the odd
primes through $z=X^{1/100}$ and both $d,r$ through $y$. For each
odd $\ell\le z$ the forbidden proportion of pairs modulo $\ell$ is

$$
 g(\ell)=\frac{\mathbf1_{\ell\le y}(2\ell-1)
           +\mathbf1_{\ell\nmid a_0}(\ell-1)}{\ell^2}.
$$

The axes and the nonzero product congruence are disjoint. Since $p>z$,
the latter congruence tests divisibility of $q$. For squarefree odd
$m\le z^2$, imposing the forbidden event at every $\ell\mid m$
selects $m^2g(m)\le 3^{\omega(m)}m$ pairs of residue classes.
For a box of integer side lengths $U_1,V_1$ the count is

$$
 \frac{p-1}{p^2}U_1V_1g(m)
 +O\left(3^{\omega(m)}m X^{3/8} L^2\right).
$$

Indeed restrict to each pair of classes, rescale by $m$ and translate
modulo $p$. Apply the [modular hyperbola estimate, equation (3)](QUADRATIC.md)
to the nonzero product modulo $p$. The length and rounding errors
are $O(1+(U_1+V_1)/p)$ per pair, within the displayed error.

Use the squared Selberg root of [CANCELLATION.md, Sections 2–3](CANCELLATION.md)
with this $g$ and indices through $z$. Its mean is $1/J_z$, with

$$
 J_z=\sum_{\substack{m\le z\\m\ {\rm odd}}}\mu^2(m)
      \prod_{\ell\mid m}\frac{g(\ell)}{1-g(\ell)}
 \gg \frac{L T^2}{(\log L)^{O(1)}}.
$$

For the lower bound first take the full Euler product through $z^{1/10}$.
Under its normalized weights the mean of $\log m$ is
$\sum g(\ell)\log\ell\le(3/10+o(1))\log z$. Thus more than half
its mass has $m\le z$. The product has one Mertens factor through
$z^{1/10}$ and two through $y$, up to constants and a loss of at
most $\prod_{\ell\mid a_0}(1+O(1/\ell))\ll(\log L)^{O(1)}$.
For this last estimate split at $L^2$ and use $a_0\le X$.

The total area of the boxes for each $p$ is $O(\eta D/a_0)$.
Sum the sieve main terms using $\eta(\delta+1/L)\le 2\delta$,
then sum $D$ geometrically. The expanded square has coefficient
cost at most $3^{\omega(m)}$ for each $m$. The errors sum to at most

$$
 X^{1/2+3/8} L^{O_A(1)}
 \sum_{m\le X^{1/50}}9^{\omega(m)}m
 \le X^{1/2+3/8+2/50+o(1)}.
$$

This proves (4a). Even after summing the errors over $a_0,i$ and
multiplying by $\|F_{a_0}\|_\infty\ll h\tau(a_0)$ they remain
$O(X^{0.95})$.

### 4.4 Cancellation from the small blocks

Write $\sum_{a_0}'$ for the sum over the allowed small parts.
The key is the strict inequality $1/2+\sqrt 2<2$. We claim

$$
 \sum_{a_0}'\frac1{a_0}\sum_i
      \sup_{i\le x\le i+1}|F_{a_0}(x)|
 \ll T^{1/2+\sqrt 2}(\log L)^{O(1)} . \tag{4b}
$$

Let $\theta=1/\sqrt 2$. Cauchy–Schwarz bounds the square of the
left side by a constant times

$$
 (V+2h+2)\sum_{a_0}'\frac{\theta^{-\omega(a_0)}}{a_0}
 \ \cdot\
 \sum_{a_0}'\frac{\theta^{\omega(a_0)}}{a_0}
       \int_{\mathbb R} (|F_{a_0}|^2+|F'_{a_0}|^2)\,dx .
$$

Indeed each squared supremum is bounded by twice the corresponding
integral over the unit interval, by the fundamental theorem of calculus
and Cauchy–Schwarz. The first factor is $\ll V T^{1/\theta}$ by
the Euler product. In the second apply Plancherel, with Fourier
kernel $e^{-itx}$. The multiplier on $\widehat f(t)$ is
$\prod_{\ell^j\parallel a_0}(1-e^{-itj\log\ell})$ where $j=v_\ell(a_0)$.
Dropping the size restriction on $a_0$, the sum of the weighted
squared multipliers is at most

$$
 \prod_{\ell\le y}
 \left(1+\frac{2\theta(1-\cos(t\log\ell))}{\ell}
             +O(\ell^{-2})\right)
 \ll T^{2\theta}(2+|t|)^{1/2}.
$$

Here is a justification of the uniform dependence on $t$. For
$\beta=1+1/T$, comparison with the absolutely convergent Euler
product gives
$\sum_{\ell\le y}\cos(t\log\ell)/\ell=\log|\zeta(\beta+it)|+O(1)$.
The error through $y$ follows as in Section 4.2 and the tail is
$\ll\int_y^\infty du/(u^\beta\log u)\ll1$ by prime counting.
For any fixed $\epsilon>0$ one has
$|1/\zeta(\beta+it)|\ll_\epsilon(2+|t|)^\epsilon$. Indeed truncate
the series for $1/\zeta$ at $\exp((2+|t|)^\epsilon)$, use the
harmonic bound below this point and partial summation with
$\sum_{n\le u}\mu(n)\ll_K u/\log^K u$ above it. Taking
$K>1+1/\epsilon$ bounds the tail. Now use $2\theta\epsilon<1/2$.

Since $|\widehat f(t)|\ll\min(h^2,|t|^{-2})$ by the bounded
variation of $f'$ (including its jump at zero), integration with
$(1+t^2)(2+|t|)^{1/2}$ against $|\widehat f(t)|^2$ costs at most
$O(h^4)$. Thus the second factor is $\ll T^{2\theta}h^4$.
Taking the square root proves (4b).

Finally multiply (4a) by the suprema and $O(1/L)$ from the original
weight. By (4b) the missing term is

$$
 \ll_A Z\,T^{-(3/2-\sqrt2)}(\log L)^{O(1)}+X^{0.95}
 \ll_A Z L^{-1/30}.
$$

This proves (1), since $(3/2-\sqrt 2)/2>1/30$. The saving depends
on summing the signed choices of the small blocks together. Replacing
their sum by the count of choices would cost $T^2$ in (4b).

## 5. Removing very small blocks at fixed factor count

For each **fixed** $k\ge2$ the contribution to $E_k$ from
$\min x_i\le\epsilon$ is bounded in absolute mass by

$$
 \ll_{k,A} Z\epsilon(1+\log(1/\epsilon))^{k-2}+o(Z)
 \quad(0<\epsilon<1/(32k)).
 \tag{4}
$$

This also shows that repeated prime factors can be discarded within
each fixed class in the limit. The constants here do not justify
summing the estimate over $k$.

First, taking the difference for the smallest block first and using
that $t_+$ is 1-Lipschitz gives $|H|\le 2^k\min x_i$.
Exclude $b<\sqrt X$, and take $\theta=1/(16k)$. Remove any $b$ with
a block $p^j>X^{2\theta}$ for $j\ge2$. The cost is $o(Z)$ since
$\sum_{p^j>U,\ j\ge2}1/p^j\ll U^{-1/2}$ by separating $p>\sqrt U$
from the smaller primes and summing geometric series.

Let $d$ be the product of the blocks whose underlying primes are
at most $X^\theta$. Now $d\le X^{1/8}$ and at least one block lies
outside $d$. For $\min x_i\in(u/2,u]$ with $u\le\epsilon$, $d$
has between one and $k-1$ blocks. All are at least $X^{u/4}$, and
at least one is at most $X^u$.

For each such $d$, impose $d\mid b$ and sieve $b/d$ by the odd
primes through $X^\theta$. On each retained rectangle of the mixed
study the main mass is the trial count divided by $\varphi(d)$.
The density for a quotient hit at $\ell$ is
$\varphi(d)/\varphi(d\ell)$, which is $1/\ell$ for $\ell\mid d$
and $1/(\ell-1)$ otherwise. Hence $J_{X^\theta}\gg_k L$ uniformly
by comparison with $\sum_{m\le X^\theta,\ m\ {\rm odd}}\mu^2(m)/m$.
The same squared root bound as in Section 4 gives a main upper
bound $\ll_k Z/\varphi(d)$. The total remainder over all $d$
saves any fixed power of $L$. Indeed $dm\le X^{1/8+2\theta}$
for the expanded root indices $m$, and each resulting modulus $v$
has total coefficient cost at most $\tau(v)3^{\omega(v)}$.
The Cauchy–Schwarz step in [MIXED.md, Section 3](MIXED.md) absorbs
this fixed divisor weight by the same Euler product argument.
Use disjoint retained cells, discarding the exceptional boundary
trials just once before taking upper bounds. Each actual $d$ is
uniquely specified, so no additional sum of errors by $u$ is needed.

The total $1/\varphi(p^j)$ over blocks in $[X^{u/4},X^u]$ is $O(1)$
by the prime harmonic sum and convergence for higher powers.
For each remaining block the interval $[X^{u/4},X]$ costs
$O(1+\log(1/u))$. These estimates also hold when the lower endpoint
is below three. Multiply by $2^k u$ and sum over
$u=\epsilon,\epsilon/2,\ldots$ to get (4). On the complementary
range every repeated block exceeds $X^{\epsilon/2}$, so the same
prime-power estimate handles it. First let $X\to\infty$ and then
$\epsilon\downarrow0$.

## 6. An exactly solvable comparison

The following calculation explains an alternating pattern in the
**ordinary integer** problem. Transferring its individual coefficients
to the fixed-gap trials would require additional information.

For fixed $k\ge2$ let $\Delta_{k-1}$ denote the positive simplex
$\sum x_i=1$ with measure $dx_1\cdots dx_{k-1}$. Write
$D_x(0)$ for the centered difference with these $k$ steps. Then

$$
 \frac L X \sum_{\substack{2\le b\le X\\\omega(b)=k}}H(b)\longrightarrow
 I_k=\frac1{k!}\int_{\Delta_{k-1}}\frac{D_x(0)}{x_1\cdots x_k}\,dx .
 \tag{5}
$$

Here is a justification of the edge and interior limits. Ignore
$b<X/L^3$ since $|H|\le2^k$. For the edge $\min x_i\in(u/2,u]$,
fix the $k-1$ other blocks after setting aside a largest block.
That largest block is at least $X^{1/(2k)}$, so for fixed product
$m$ of the other blocks it has $O_k(X/(mL))$ possibilities by
prime counting, including prime powers. The same harmonic sums as
in Section 5 now give the normalized edge bound
$O_k(\epsilon(1+\log(1/\epsilon))^{k-2})$. The integral obeys this
bound too by integrating the smallest coordinate and bounding the
largest reciprocal by $k$. Repeated blocks away from the edge cost
$o_k(X/L)$.

In the interior count ordered $k$-tuples of primes and divide by $k!$.
Prime collisions have negligible weight by the square-divisor bound.
The prime number theorem replaces the tuple count by the product of
$dt_i/\log t_i$ there. For detail, partition into boxes of ratio
$1+L^{-J}$ for $J>2k+5$. The variables exceed $X^{\epsilon/2}$,
so the prime number theorem with arbitrary log saving is uniform
after summing over the polynomially many boxes. With $t=\prod t_i$
and $x_i=\log t_i/\log t$ the volume element is
$(\log t)^{k-1}dt\,dx$. Boxes at the product boundaries have relative
thickness $O_k(L^{-J})$, and those at $x_i=\epsilon$ have thickness
$O_k(L^{-J-1})$. Even their integer volumes are negligible at the
chosen mesh, since each box side grows. The score is Lipschitz for
fixed $k$. The product measure becomes
$dt\,dx/(\log t\prod x_i)$, proving (5) after removing the edge.

### The integral in one dimension

For even $k=2m$, the positive-part representation gives

$$
 D_x(0)=\frac{(-1)^{m+1}2^{2m}}{\pi}
       \int_0^\infty \prod_i\sin(tx_i)\,\frac{dt}{t^2}.
$$

Indeed $|v|=(2/\pi)\int_0^\infty(1-\cos(tv))\,dt/t^2$.
The constant cancels and the alternating exponential sum factors
as $\prod_i(2i\sin(tx_i))$. The absolute-value identity follows
by integration by parts and the Dirichlet integral, or by integrating
the exponentially damped sine integral and taking the limit.

Extend the simplex integral to the positive orthant with density
$e^{-\sum x_i}$. Homogeneity of $D$ of degree one makes the radial
factor $\int_0^\infty e^{-r}\,dr=1$. Fubini is justified for fixed
$k\ge2$ since $\int_0^\infty e^{-x}|\sin(tx)|\,dx/x$ is $O(t)$
at zero and $O(1+\log t)$ at infinity. Its signed version equals
$\arctan t$ by differentiation. Consequently

$$
 I_{2m}=\frac{(-1)^{m+1}}{\pi(2m)!}
   \int_0^\infty (2\arctan t)^{2m}\frac{dt}{t^2}
 =\frac{(-1)^{m+1}}{\pi(2m-1)!}
   \int_0^\pi \theta^{2m-1}\cot(\theta/2)\,d\theta.
$$

The sign alternates **after integration**. Individual six-block
scores can have either sign. For $m=1$ integration by parts gives
$I_2=2\log 2$ using $\int_0^{\pi/2}\log(\sin u)\,du=-(\pi/2)\log2$,
which follows by reflection and the double-angle formula.

| Blocks | $I_k$ | Partial sum |
| ---: | ---: | ---: |
| 2 | +1.386294 | 1.386294 |
| 4 | −0.477277 | 0.909017 |
| 6 | +0.103597 | 1.012614 |
| 8 | −0.013756 | 0.998858 |
| 10 | +0.001214 | 1.000073 |
| 12 | −0.000076 | 0.999997 |

The whole series has an exact sum. Summing under the integral is
justified by $(\cosh(2\arctan t)-1)/t^2$, which is integrable.
Thus

$$
 \boxed{\sum_{m\ge1}I_{2m}
 =\frac1\pi\int_0^\infty\frac{1-\cos(2\arctan t)}{t^2}\,dt
 =\frac2\pi\int_0^\infty\frac{dt}{1+t^2}=1.}
$$

### Checking the signed tail for ordinary integers

The integral sums the **limiting coefficients**. To verify separately
that the ordinary-integer sum has the same limit, switch the order of
summation over $b$ and its unitary divisors. For fixed $d\le\sqrt X$,
the count of $2\le b\le u$ with $d\parallel b$ is
$u\varphi(d)/d^2+O(\tau(d))$ by inclusion-exclusion. The weight
$(1-2\log d/\log u)_+$ is monotone and bounded by one on $u\ge2$.
Partial summation therefore gives

$$
 \sum_{2\le b\le X} H(b)
 =\int_2^X\sum_{d\le\sqrt u}
   \frac{\sigma(d)\varphi(d)}{d^2}
   \left(1-\frac{2\log d}{\log u}\right)\,du
   +O(\sqrt X\log X).
$$

The series for the coefficients now includes two and factors as

$$
 \prod_p\left(1-\frac{1-1/p}{p^{1+w}-1}\right)
     =\frac{B_0(w)}{\zeta(1+w)},\qquad B_0(0)=1.
$$

After extracting $1/\zeta(1+w)$, the remaining factors differ from
one by $O(p^{-2-\Re w}+p^{-2-2\Re w})$ near zero, with the same
bound for the sum of absolute nonconstant local coefficients there.
The convolution from Section 4.1 makes the integrand
$2/\log u+O(1/\log^2 u)$. Subtract the prime powers using the prime
number theorem and the odd classes using Section 2. This gives

$$
 \frac L X\sum_{\substack{2\le b\le X\\\omega(b)\ {\rm even}}}H(b)\to1 .
$$

By subtraction the normalized signed contribution of all classes above
$2J$ tends to $1-\sum_{m\le J} I_{2m}$ for fixed $J$, which vanishes
as $J\to\infty$. This proves the signed tail condition in the comparison
problem. The fixed-gap tail still requires a separate estimate.

## 7. Numerical check at gap two

The [counter](checks/complement.py) factors **all** partners at
$\alpha=0.99$. It generates the composite member directly as a
product of two primes, with exact integer window cutoffs. The prime
and trial counts independently reproduce all ten corresponding rows
in [mixed.csv](checks/mixed.csv). The unitary sum uses integer
comparisons to select the smaller of each pair of complementary
divisors. Across the five endpoints the discrepancies from the closed
forms for one, two, four, odd and dominant-block cases were below
$10^{-12}$ per partner.

Here $P=100003$, with $9\,083\,512$ CP trials and $9\,083\,513$
PC trials. To compare with the integer benchmark the table divides
by $\mathfrak S R$ for each orientation. The [raw data](checks/complement.csv)
give the earlier slope normalization $(1-\alpha)E$ and include
$\mathfrak S R/((1-\alpha)E)$ in the target column. As in the
previous study, the Euler product is truncated through one million.

| Blocks | CP, $E_k/(\mathfrak S R)$ | PC, $E_k/(\mathfrak S R)$ | Ordinary integer limit |
| ---: | ---: | ---: | ---: |
| 2 | +1.446666 | +1.449146 | +1.386294 |
| 4 | −0.522544 | −0.522300 | −0.477277 |
| 6 | +0.062777 | +0.062652 | +0.103597 |
| 8 | −0.000347 | −0.000441 | −0.013756 |
| **All even** | **0.986552** | **0.989056** | **1** |

The four-block class cancels about 36% of the two-block class in both
orientations. Of the 2,293,467 CP partners with four blocks, 1,092,591
have every block below the square root. Only these give a nonzero
contribution. The six-block net hides both signs. On the original
slope scale the positive and negative CP contributions are $+0.117288$
and $-0.017837$, respectively.

For context, the following ratios have target one. The total columns
test (1). The even columns test the remaining conjectural balance.

| $P$ | CP even / $\mathfrak S R$ | CP total / $2\mathfrak S R$ | PC even / $\mathfrak S R$ | PC total / $2\mathfrak S R$ |
| ---: | ---: | ---: | ---: | ---: |
| 1009 | 1.12662 | 1.06384 | 1.23546 | 1.18915 |
| 3163 | 1.06752 | 1.02001 | 1.09749 | 1.06450 |
| 9973 | 1.00150 | 0.99706 | 1.01011 | 1.01537 |
| 31607 | 0.98736 | 0.99435 | 0.98737 | 0.99753 |
| 100003 | 0.98655 | 0.99337 | 0.98906 | 0.99559 |

At the two largest endpoints the even ratios are below one. Neither
monotone convergence nor a rate for the even part follows from these
data.

## 8. Formal status and next question

[MixedComplement.lean](BitstringSieve/MixedComplement.lean) checks the
subset recursion, reflection, odd cancellation, two- and four-block
formulas, the dominant-block criterion, and (2) for the actual mixed
trial sets. Its `prime_iff_even` theorem takes the normalized total
limit and a scale dominating $P$ as inputs. With scale $\mathfrak S R$
and target one these follow on paper from (1) and the trial estimate.
The distribution argument, (4) and the integer comparison calculation
are outside Lean.

A concrete sufficient route to the coefficient is to prove, for the
actual gap-two trials,

$$
 \frac{E_{2m}}{\mathfrak S R}\longrightarrow I_{2m}
 \quad\text{for each fixed }m,\qquad
 \lim_{J\to\infty}\limsup_{X\to\infty}
 \frac{\left|\sum_{m>J}E_{2m}\right|}{Z}=0.
$$

These are stronger than the single required balance and are not proved
here. The two-block case already asks for a weighted count of
semiprimes at distance two from the trial semiprimes. By Section 5
one can remove repeated blocks and truncate the small-factor edge
first. The resulting first target is $2\log 2$ for the weighted
two-block class. The four-block identity specifies the opposing
term on a smaller region of factor space.

The [two-block study](TWO_BLOCK.md) isolates the cofactor error at
gap two and derives the first correction to the coefficient on average
over a family of shifts.

### Reproduce

Run from the Lean directory with Python and NumPy. The full
factorization counter also uses Numba. No previous pair counts are
read by that counter.

```sh
python -B checks/complement.py
python -B checks/complement_benchmark.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```
