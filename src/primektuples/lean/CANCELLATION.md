# Cancellation at the fixed gap two

The [mixed-pair study](MIXED.md) reduced the linear coefficient to a
signed Möbius tail $T_K$. Here we replace that tail, to within $o(Z)$,
by a different signed sum. In the new sum we can **remove every partner
with a sufficiently small prime factor**. The surviving problem concerns
only products of large primes. The sign of the new sum is reversed.

The [follow-up on complementary divisors](COMPLEMENT.md) uses a second
weight. It cancels partners with an odd number of distinct prime factors
greater than one, and gives exact formulas for the two- and four-factor
contributions at the fixed gap.

## 1. Statement

Use either orientation separately. In the window
$p_n^2\le a+2<p_{n+1}^2$, $n\ge3$, let $c=a$ for CP or $c=a+2$ for PC.
A trial requires $c$ composite and $P^-(c)>p_n^\alpha$. Its partner is
$b=c+2$ for CP and $b=c-2$ for PC. $M$ counts the trials with prime $b$.
As before, put $P=p_N$, $X=P^2$, $L=\log X$, and assume
$L^{-A}\le 1-\alpha\le 1/10$ with $A>0$ fixed. The main term is

$$
 Z=\mathfrak S\log((2-\alpha)/\alpha)\frac X{L^2},\qquad
 \mathfrak S=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
$$

with products over primes. Let $K=\lfloor X^{2/5}\rfloor$ be the
original Möbius cutoff. The following profile uses two smaller levels.

$$
 F(t)=2(1-9t/2)_+-(1-8t)_+
 =\begin{cases}
 1-t & 0\le t\le 1/8,\\
 2-9t & 1/8\le t\le2/9,\\
 0 & t\ge2/9 .
 \end{cases}
$$

For a squarefree $b$ with prime factors $r_1,\ldots,r_k$, let
$x_i=\log r_i/L$ and put

$$
 G(b)=\sum_{I\subseteq\{1,\ldots,k\}}(-1)^{|I|}
             F\left(\sum_{i\in I}x_i\right).
$$

All results below concern the actual two signs of the shift by two.
There is no averaging of the gap. Set $s=\log L/(16\log 2)$ and
$y=X^{1/(8s)}$ for sufficiently large $X$. Then

$$
 \boxed{T_K=-\!\!\sum_{\substack{\text{trials with }b\text{ squarefree composite}\\
                               P^-(b)>y}}G(b)+o(Z).}
$$

In particular, $M\sim Z$ is equivalent to this last sum being $o(Z)$.
The sum contains no prime partners or prime powers. Each partner has at
most $\log L/\log 4$ prime factors. The parameter choice is asymptotic
and would be unsuitable at the numerical endpoints in Section 7.

There is also a fixed-complexity version. Fix a sufficiently large $s$
and put $y=X^{1/(8s)}$. The same identity holds with an additional
error bounded by

$$
 Z\exp\left(-\tfrac12s\log s+O(s)\right).
$$

In this version there are fewer than $8s$ prime factors per term.
One can first take an upper limit as $X\to\infty$ and then let
$s\to\infty$. No estimate here forces the remaining signed sum to
vanish. The reduction and its analytic estimates are proved below on
paper. Section 6 identifies the parts checked in Lean.

## 2. A signed weight with the correct first moment

Work on the trial set $\mathcal T$ after dropping partners $b\le D$,
where $B=\lfloor X^{1/8}\rfloor$ and $D=\lfloor X^{2/9}\rfloor$.
At most $D$ partners are dropped by injectivity. Write $n=|\mathcal T|$
and $R=\sum_{\mathcal T}1/\log b$. By Section 2 of [MIXED.md](MIXED.md),
$n\sim ZL/\mathfrak S$ and $\mathfrak S R\sim Z$.

Use the independent divisibility model on the odd primes up to $D$.
A prime $p$ hits with probability $g(p)=1/(p-1)$. Write $I_p$ for its
indicator and $h(p)=g(p)/(1-g(p))=1/(p-2)$. Define

$$
 k_p=\frac{g(p)-I_p}{1-g(p)},\qquad
 k_d=\prod_{p\mid d}k_p,\qquad h(d)=\prod_{p\mid d}h(p).
$$

All index families consist of odd squarefree integers and contain one.
On actual trials evaluate $I_p=\mathbf1_{p\mid b}$. In the model
$\mathbb E k_p=0$ and $\mathbb E k_p^2=h(p)$, so
$\mathbb E k_d k_e=\mathbf1_{d=e}h(d)$. For any family $C$ put

$$
 J_C=\sum_{d\in C}h(d),\qquad U_C=J_C^{-1}\sum_{d\in C}k_d .
$$

Write $U_z,J_z$ for the full family through $z$. This is the linear
form whose square gives the Selberg upper bound. See
[Ford, Section 4](https://ford126.web.illinois.edu/sieve2023.pdf#page=42)
for the sieve construction. The calculations we need are finite.
For $C\subseteq H$,

$$
 \mathbb E U_H=\mathbb E(U_C U_H)=\mathbb E U_H^2=1/J_H .
$$

Put $W=(1-a_*)U_B+a_*U_D$. Every retained prime partner has $W=1$.
For any $C$ contained in the family through $B$ we have

$$
 \begin{aligned}
 \mathbb E W&=(1-a_*)/J_B+a_*/J_D,\\
 \mathbb E W^2&=1/J_D+(1-a_*)^2(1/J_B-1/J_D),\\
 \mathbb E[W(1-U_C)]&=0 .
 \end{aligned}
$$

By the convolution in [Section 5 of the previous note](MIXED.md),
$J_z=(\log z)/\mathfrak S+O(1)$ for $z\ge1$. The bounded error follows
by using the absolutely summable logarithmic moment of the factor left
after extracting $\zeta(1+w)$ and the harmonic sum estimate. Thus
$a_*=2$ gives $n\mathbb E W\sim Z$ because $2(9/2)-8=1$, and
$n\mathbb E W^2\sim8Z$. For the numerical experiment we set

$$
 a_*=\frac{1/J_B-\mathfrak S R/n}{1/J_B-1/J_D}
$$

so $n\mathbb E W=\mathfrak S R$ already at the finite endpoint.
This uses no count of prime partners. In fact $a_*=2+O_A(\log L/L)$
since $R/n=L^{-1}(1+O_A(\log L/L))$ by cutting off $b<X/L^{A+5}$.
Both choices work in the argument.

## 3. Transferring moments to the fixed gap

The input from [MIXED.md, Sections 2–3](MIXED.md) concerns divisibility
of $pq\pm2$, where the trial composite is $pq$. We record precisely
what is needed. For products of at most two of the forms above, and
also for $V^2\sum_{p\le y} I_p$ below, we have, for every fixed $H$,

$$
 \sum_{\mathcal T} f(b) = n\,\mathbb E f+O_{A,H}(X/L^H).
 \tag{1}
$$

To see this, expand $U_C$ as a divisor sum. The coefficient of
$\mathbf1_{d\mid b}$ is

$$
 \lambda_C(d)=\frac{\mu(d)}{g(d)J_C}
                \sum_{\substack{m\in C\\d\mid m}}h(m),\qquad
 g(d)=\prod_{p\mid d}g(p).
$$

All families used here are closed under taking divisors, so
$|\lambda_C(d)|\le1$. Indeed for each $m=de$ in the sum all $re$
with $r\mid d$ are in $C$. They are distinct across the choices of
$e,r$ and contribute $h(e)\prod_{p\mid d}(1+h(p))=h(m)/g(d)$.
Each pair of indices with least common multiple $q$ then costs
$O(3^{\omega(q)})$ in total, allowing bounded coefficients of the blend.
For the additional prime indicator, select the prime dividing $q$,
then allow its absence from both original indices as well. This costs
$O(6^{\omega(q)})$ in total. The largest moduli are $D^2\le X^{4/9}$
and $B^2y\le X^{3/8}$ respectively for $y\le B$.

Thus (1) follows on the rectangles of the earlier proof. The
[Cauchy–Schwarz and large sieve argument](https://kskedlaya.org/ant/chap-bombieri2.html)
there absorbs any fixed base in place of $3^{\omega(q)}$ since
$\sum_{q\le X}36^{\omega(q)}/\varphi(q)\ll L^{O(1)}$.
On discarded boundaries $|f(b)|\ll\tau(b)^3$ uniformly, and
$\sum_{b\le X}\tau(b)^6\le\sum_{b\le X}\tau_{64}(b)\ll XL^{63}$.
The pointwise inequality follows prime by prime, or by encoding six
divisor exponents as nested subsets of six labels, one subset per
unit of exponent. Hence the same removal of boundary cells with
arbitrarily large logarithmic saving applies. The $O(D)$ initial
partners removed here are harmless by the same estimate.

## 4. Cancellation on the small-factor set

Let $y=X^{1/(8s)}$ with $s$ sufficiently large. It can be fixed or grow
as slowly as in Section 1. Restrict the family through $B$ to indices
having only prime factors at most $y$, call it $C$, and put $V=U_C$.
Let $\mathcal B$ denote the retained trials with $P^-(b)\le y$.
Every partner is odd, and $V=1$ off $\mathcal B$. Consequently,

$$
 \sum_{\mathcal B}W =
 \sum_{\mathcal T}W(1-V)+\sum_{\mathcal B}WV .
$$

The first sum is $O_{A,H}(X/L^H)$ by orthogonality and (1).
For the second, $\sum_{\mathcal T}W^2\ll Z$, so it remains to
control $\sum_{\mathcal B}V^2$. The positive majorant
$V^2\sum_{2<p\le y}I_p$ admits (1).

### The boundary of the paired indices

Fix $2<p\le y$. On a hit, $k_p=-1$. Pair $d$ with $pd$ whenever
$p\nmid d$ and both are in $C$. They cancel exactly. The unpaired
terms have $p\nmid d$ and $B/p<d\le B$. They are independent of
$I_p$ in the product model. By orthogonality,

$$
 \mathbb E[I_p V^2]=\frac{g(p)}{J_C^2}
   \sum_{\substack{d\in C,\ p\nmid d\\ B/p<d\le B}} h(d).
 \tag{2}
$$

There are two useful bounds for the inner sum. The unrestricted
difference $J_B-J_{B/p}$ is $O(\log p)$. For the other bound,
$pd>B$ implies $d>y^{s-1}$ since $pd$ is an integer and
$B=\lfloor y^s\rfloor$. With $\sigma=\log s/\log y$ we get

$$
 \sum_{\substack{d\in C\\d>y^{s-1}}}h(d)
 \le s^{-(s-1)}\prod_{2<q\le y}(1+h(q)q^\sigma)
 \ll \log y\,\exp(-s\log s+O(s)).
$$

Indeed the product at zero is $O(\log y)$ by Mertens' theorem, and
the extra logarithm is bounded by
$\sum g(q)(q^\sigma-1)\ll s$.
Use convexity to bound $q^\sigma-1\le(s-1)\log q/\log y$, then
$\sum_{q\le y}g(q)\log q\ll\log y$ over the odd primes.

Write $\eta=\exp(-s\log s+O(s))<1$ for an upper bound in this last
estimate after dividing by $\log y$. Since $J_C\ge J_y\gg\log y$,
summing (2) gives

$$
 \sum_{2<p\le y}\mathbb E[I_p V^2]
 \ll\frac1{\log^2 y}\sum_{2<p\le y}g(p)\min(\log p,\eta\log y)
 \ll\frac{\eta(1+\log(1/\eta))}{\log y}.
$$

For the last step split at $y^\eta$ and apply the prime harmonic sum
estimate on the upper part. If $y^\eta<3$ the same bound follows
from $\log\log y\le\log(1/\eta)+O(1)$. Keeping the $\log p$ estimate
for the smallest primes avoids a loss growing with $X$ for fixed $s$.

Applying (1) and Cauchy–Schwarz now proves

$$
 \boxed{\left|\sum_{\mathcal B} W\right|
 \ll Z\exp\left(-\tfrac12s\log s+O(s)\right)+O_{A,H}(X/L^H).}
 \tag{3}
$$

Here $n/\log y\ll sZ$, and we may start with a larger logarithmic
saving in (1) before taking the square root. In particular with the
growing $s$ in Section 1 the small-factor sum saves **every fixed
power of $\log X$**. This concerns the new signed weight $W$. It
does not assert the same bound for the old tail restricted term by
term to $\mathcal B$.

## 5. From the Möbius tail to a problem about large factors

Write $M_{\le D}$ for the discarded prime partners. At the original
cutoff $K$ let $S_K$ denote the short sum and $Q$ the higher prime
power correction of [MIXED.md](MIXED.md). For $y\le B$ the following
identity holds at every endpoint.

$$
 T_K+\sum_{\substack{\mathcal T,\ P^-(b)>y\\ b\ {\rm composite}}} W(b)
 =\left(\sum_{\mathcal T}W-S_K\right)
    -\sum_{\mathcal B}W+Q+M_{\le D}.
 \tag{4}
$$

In fact $S_K+T_K=M+Q$, all retained primes have weight one and all
small-factor partners in $\mathcal T$ are composite. We have
$Q\le20P$ and $M_{\le D}\le D$. Both $\sum_{\mathcal T}W$ and $S_K$
are asymptotic to $Z$ by (1) and the earlier short-sum estimate.
With exact finite calibration their difference even saves every
fixed logarithmic power. Thus (3) and (4) leave only the rough
composite partners.

To replace $W$ by $G$, notice first that
$\#\{a\in\mathcal T:P^-(b)>y\}\le\sum_{\mathcal T}V^2\ll sZ$
by (1) and $J_C\gg\log y$. There are $O(X/y)$ rough partners with
a repeated prime factor, by summing $X/p^2$ for $p>y$. Every rough
partner has fewer than $8s$ prime factors counted with multiplicity,
and its weight is $O(2^{8s})$ by the coefficient bound. Consequently
the repeated-factor contribution is $o(Z)$ for either choice of $s$.

For a squarefree divisor $d$ of a rough partner and $z=B,D$, the
coefficient formula becomes, when $d\le z$,

$$
 \lambda_z(d)=\mu(d)\frac{h(d)}{g(d)}
   \frac{\sum_{e\le z/d,\ (e,d)=1}h(e)}{J_z}
 =\mu(d)\left(1-\frac{\log d}{\log z}\right)
   +O(1/L+s/y),
$$

where the sum uses odd squarefree $e$. Indeed $h(d)/g(d)=1+O(s/y)$,
and enforcing coprimality costs at most $J_{z/d}\sum_{p\mid d}h(p)$
in the numerator. Use $J_u=(\log u)/\mathfrak S+O(1)$ for the rest.
For $d>z$ use zero, giving the positive part of the linear function.
The floors in $B,D$ change the profile by $O(1/L)$ at most.
Hence the blend gives $G(b)$ up to a total error bounded by

$$
 O_A\left(sZ\,2^{8s}\left(\frac{\log L}{L}+\frac{s}{y}\right)\right)=o(Z).
$$

For the growing choice of $s$, $2^{8s}=\sqrt L$. This proves Section 1.

### Which terms can be negative?

Work away from $b\le X^{1/2}$, a negligible range even with the
factor $2^{8s}$. A semiprime $b=rt$, $r<t$, has $t>X^{1/4}>D$.
Put $x=\log r/L$. Its signed contribution is

$$
 1-F(x)=
 \begin{cases}
 x & x\le1/8,\\
 9x-1 & 1/8<x<2/9,\\
 1 & x\ge2/9 .
 \end{cases}
$$

Thus every semiprime contributes positively. The same nonnegativity
holds whenever at most one factor is below $X^{2/9}$. If there are
at least two such factors but their product (over all of them) is at
most $X^{1/8}$, all relevant subset sums lie on the initial linear
piece. The alternating sum of an affine function in two or more
variables is zero.

In particular **negative terms require at least three prime factors**
and a divisor in $(X^{1/8},X^{1/4}]$. To find such a divisor, take a
single small prime above $X^{1/8}$ if available. Otherwise multiply
small primes until the product first exceeds $X^{1/8}$. For example,
the exponent vector $(0.10,0.10,0.80)$ gives the profile value
$1-2F(0.10)+F(0.20)=-0.60$. This example describes the weight,
without asserting the occurrence of a particular prime pattern.

The remaining cancellation must therefore balance the positive
semiprime contribution and other positive terms against a restricted
set of higher products. Equidistribution of single divisibility events
alone has not supplied that balance.

## 6. Formalization

The following finite results are checked in Lean.

* [MixedKernel.lean](BitstringSieve/MixedKernel.lean) works in a product
  probability model on an arbitrary finite prime set. It proves tensor
  orthogonality, nested first and second moments, the blend formulas,
  the exact pairing on a hit and the unnormalized form of (2).
* [MixedCancellation.lean](BitstringSieve/MixedCancellation.lean) proves
  the finite Cauchy–Schwarz bound on any trial set, the discarded-prime
  bound and (4) for any weight equal to one on the retained primes.
  It also checks the initial and final profile pieces, the semiprime
  sign inequality and the negative example.

The transfer estimate (1), the sum of the boundary estimates, the
asymptotic profile replacement and the resulting limit criterion are
analytic arguments outside Lean. No prime tuple conjecture is used
as an assumption.

## 7. Numerical results at gap two

Use $P=100003$, $\alpha=0.99$, $B=17$, $D=166$. All signed quantities
in this section are divided by $(1-\alpha)E$, where the numerical
expectation starts at $5^2$. The finite weight uses $a_*\simeq2.307$.
The cutoffs $y=3,5,7,17,166$ are diagnostics. They illustrate the
effects of changing the set of discarded primes at a fixed endpoint.

For the product model, let $V_0(y)=\prod_{2<p\le y}(1-g(p))$.
Conditioning on no hits through $y$ leaves a nonzero mean for $k_d$
only when every prime of $d$ is at most $y$. Thus

$$
 \mathbb E[U_z\mathbf1_{\rm rough}]=
 \frac{V_0(y)}{J_z}\sum_{\substack{d\le z\\p\mid d\Rightarrow p\le y}}h(d).
$$

For $y=5$ the full product of odd primes is $15\le B$, so the model
predicts exactly zero small-factor sum for both roots. At $y=7$ the
product is $105$, beyond $B$ but still inside $D$. This explains the
change in the prediction.

| $y$ | Small, CP | Model, CP | Small, PC | Model, PC |
| ---: | ---: | ---: | ---: | ---: |
| 3 | −0.001486 | 0 | +0.000269 | 0 |
| 5 | −0.000118 | 0 | −0.000176 | 0 |
| 7 | −1.140540 | −1.141941 | −1.145653 | −1.141941 |
| 17 | −2.018784 | −2.019503 | −2.023568 | −2.019503 |
| 166 | −2.185407 | −2.187532 | −2.191880 | −2.187532 |

With $y=5$, the discarded fraction is 62.53% of the retained CP trials
and 62.46% of PC. Across both orientations and the eight tested exponents
at this endpoint the magnitude of the signed discarded sum is below
0.0011 on the slope scale.

### Direct check of the remaining composites

For $y=5$ we factored the remaining partners by trial division and
summed $W$ on composites independently of the earlier prime counts.
The respective counts are 2,856,598 and 2,861,242. Splitting the net
weight by number of prime factors **with multiplicity** gives

| Factors of $b$ | CP | PC |
| ---: | ---: | ---: |
| 2 | +1.958389 | +1.964215 |
| 3 | −0.300490 | −0.303725 |
| 4 | −1.071558 | −1.075791 |
| 5 or more | −0.588776 | −0.588026 |
| **All composites** | **−0.002436** | **−0.003328** |

At this endpoint the largest negative net contribution is from products
of **four** primes. Products of three primes alone account for only a
small part of the offset. The positive and negative parts within each
row are available in [the factorization data](checks/cancellation_factors.csv).
In particular some semiprimes have negative **finite** weight. The
sign result in Section 5 concerns the limiting function $G$, after
discarding a growing range of small primes. These finite sums do not
establish a limiting distribution by factor count.

A second way to see the balance is to split at $D=166$. For CP the
composites whose least factor exceeds $D$ contribute $+2.182852$
and those with least factor in $(5,D]$ contribute $-2.185289$. For
PC these numbers are $+2.188377$ and $-2.191704$. The first group
has unit weights. In the limit it can contain at most four factors.
Only the second group needs signed weights.

### Reproduce

[The main calculation](checks/cancellation.py) uses the same exponents
as [the original data](checks/mixed.csv). It enumerates composite trials
as $pq$ with $p\le q$ prime, using integer comparisons for the moving
cutoff. This is exact for $\alpha\ge0.90$. Three factors would give
$c>p_n^{2.7}>4p_n^2$ for $p_n\ge11$, and the next allowed factors
in the first two windows are at least 5 and 7 respectively. For each
$p$, the last member must be below the square of the first window prime
$r$ with $r^k\ge p^{100}$ at exponent $k/100$, capped at $P^2$.

The program checks all 80 trial counts and sums of reciprocal logs
against the earlier run before using its mixed counts for the final
prime subtraction. [The resulting table](checks/cancellation.csv)
contains one row per endpoint, orientation, exponent and distinct
cutoff. The small-factor sum, its model prediction, the total weight
error, the two composite parts and both second moments are all on
the slope scale. The Euler product is truncated through one million
as in the earlier program. [The direct factorization](checks/cancellation_factors.py)
uses no previously measured prime counts. Its signed totals agree with
the subtraction to the displayed precision.

Use Python and NumPy from the Lean directory. The direct factorization
also uses Numba.

```sh
python -B -m unittest discover -s checks -p "test_*.py"
python -B checks/cancellation.py
python -B checks/cancellation_factors.py
lake build
```
