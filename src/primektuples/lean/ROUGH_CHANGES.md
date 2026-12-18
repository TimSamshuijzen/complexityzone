# Factoring the composite corners in a simultaneous change

Take the twin pattern in [equation (14) of the neighboring
correlations note](NEIGHBOR_CORRELATIONS.md#neighboring-differences).
A pair of opposite changes has two occupied and two empty positions.
Keep the prime factors of the two empty positions. This gives a
test for a discrepancy between primes and the
[comparison construction](NEIGHBOR_CORRELATIONS.md#7-a-test-of-what-the-neighboring-data-can-force).

The bounds for the factor counts and the [variance
alternative](#6-an-unconditional-alternative-using-only-neighboring-counts)
are unconditional. To control **almost every shift** we use
Dirichlet GRH as in the neighboring correlations note. We
obtain necessary conditions for a shortage of twins.
The upper bound that could exclude it remains open.

The strongest unconditional constraint is [equation (21)](#a-fixed-positive-excess-by-averaging-the-marked-starts).
If the normalized twin count tends to zero and the marked
changes agree with the model, the weighted mean of pair
counts at gaps $W,2W,\ldots,(T-1)W$ must exceed its prediction
by a fixed positive amount.

## 1. Two tests excluding every twin start

Write $L=\log X$, $z=\lfloor\log L\rfloor$,
$W=\prod_{p\le z}p$, $w=W/\varphi(W)$, $T=\lceil L^8\rceil$,
$D=\lceil\sqrt{2T}\rceil$, $y=\exp((\log L)^2)$ and
$S=\mathfrak S(\{0,2\})=2C_2$. Thus $w\to\infty$ and
$w\asymp\log z$. For $1\le t\le T$ put $a=Wt$.
Let $\theta$ be the log-weighted prime indicator, $f=\theta-R$
with [the same centering](NEIGHBOR_CORRELATIONS.md#2-a-local-model-for-every-frequency)
as before, and $\Delta_t f(n)=f(n)-f(n+a)$. Define
$$
 Q_t=\frac1{2X}\sum_{n=1}^X\Delta_t f(n)\Delta_t f(n+2),
 \qquad
 \tau_X=\frac{L^2}{SX}\#\{m\le X:m-2,m\text{ prime}\}.
$$
Under Dirichlet GRH, by (9), (13) and (14) of that note,
$Q_t/S=\tau_X-1+o(1)$ in mean square over $t$.
Changing logs to $L$ costs $o(1)$ by the upper sieve after
discarding $m<X/L^{10}$. Moving the endpoint by two is harmless.

For $s=6,5$ let $\mathcal H_s$ consist of squarefree $m$ in
$[\sqrt X,X]$ with exactly two or three prime factors, **all**
greater than $X^{1/s}$. For $s=5$ impose one extra restriction
on triples only. Their largest factor must be at most $\sqrt X$.
Use the following four positions with $n=m-2$.

| | Left | Right |
|---|---|---|
| Before shifting | $m-2$ prime | $m\in\mathcal H_s$ |
| After shifting | $m+a-2$ has a prime divisor $q\le y$ | $m+a$ prime |

Denote the set of such $m$ by $\mathcal C_s(t)$. Define
$$
 \begin{aligned}
 B_s&=\frac{L^2}{SX}\#\{m\in\mathcal H_s:m-2\text{ prime}\},\\
 K_s(t)&=\frac{L^3}{S w X}|\mathcal C_s(t)|,\\
 Q_{t,s}&=\frac1{2X}\sum_{m\in\mathcal C_s(t)}
           \Delta_t f(m-2)\Delta_t f(m).
 \end{aligned}                                                    \tag{1}
$$
Neither row of the table can contain twins. Every factor of $m$
exceeds $a+2$ eventually, so divides none of the other three
positions. Also $q\nmid 2a(a-2)$ by subtracting the three
positions from its own, hence $q>z$. In particular both changes
of the prime indicator are forced, with opposite signs.

We obtain the following estimates. The last column is for the
specific random construction from the previous note with the
same arithmetic test on the empty positions.

| $s$ | Lower bound $c_s$ for $\tau_X+B_s$ | Upper bound $U_s$ for $\tau_X+B_s$ | Upper bound for the model limit of $K_s$ |
|---|---:|---:|---:|
| 6 | 2.8029 | 3.625 | 2.2932 |
| 5 | 1.7583 | 3.500 | 1.7053 |

Both rows hold unconditionally up to $o(1)$ errors. We also obtain
the uniform identity below unconditionally, and the mean square
estimate under Dirichlet GRH.
$$
 -\frac{2L}{S w}Q_{t,s}=K_s(t)+o(1)\quad\text{uniformly},\qquad
 \frac1T\sum_{t=1}^T|K_s(t)-B_s|^2=o(1).                       \tag{2}
$$
Consequently under Dirichlet GRH, for all but $o(T)$ shifts, simultaneously,
$$
 \boxed{\quad c_s-1-o(1)\ \le\
     \frac{Q_t}{S}-\frac{2L}{S w}Q_{t,s}
       \ \le\ U_s-1+o(1).\quad}                               \tag{3}
$$
The coefficient $2L/w$ is important. These terms occupy only
$O(w/L)$ of the unscaled sum. In particular (3) does not give a
constant improvement to $Q_t$ by just omitting those terms.

## 2. Sieve the neighbor of a prime

Count primes $m-2$ with $\sqrt X\le m\le X$ and no prime factor
of $m$ at most $X^{1/s}$. Normalize by $L^2/(SX)$ and denote the
result by $N_s$. At odd primes the density to remove is $1/(p-1)$,
from the fixed reduced class $-2$ of the prime $m-2$. At 2 it is
zero. By Mertens' theorem,
$$
 V(u)=\prod_{2<p\le u}\left(1-\frac1{p-1}\right)
       \sim \frac{S e^{-\gamma}}{\log u}.
$$
This product also gives the dimension-one sieve condition.

Use the well-factorable linear sieve of Iwaniec, in the form of
[Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213#page=30),
and the [Bombieri–Friedlander–Iwaniec theorem for a fixed
residue](https://www.numdam.org/item/AFST_2014_6_23_5_933_0.pdf#page=9)
at level $X^\lambda$, $\lambda<4/7$. Specifically, use the
well-factorable errors of each sign on the odd sieve divisors.
The usual [prime interval construction of the
weights](https://arxiv.org/pdf/2505.00653#page=24) has support
on squarefree products of the sieving primes. The residue is
fixed independently of the level, the product factors of $m$
and the later shift $t$. For each fixed sieve precision there
are only boundedly many such errors, each $O_A(X/L^A)$.
One may first use all primes through $X-2$ and then remove
the initial segment trivially from the sifted count.

Take $X\to\infty$ first, then let the precision error go to
zero and $\lambda$ approach $4/7$ from below. At $u=4s/7$ the
constants are $s e^{-\gamma}$ times the lower and upper linear
sieve functions. Here $2<u<4$, so
$$
 A_s-o(1)\le N_s\le U_s+o(1),\qquad
 A_s=\frac72\log(u-1),\qquad
 U_s\ \ge\ \frac72\left(1+
   \int_3^{\max(3,u)}\frac{\log(v-2)}{v-1}\,dv\right).          \tag{4}
$$
Here $U_s$ denotes the rounded upper bound in the table.
In particular $A_6>3.10555$, $A_5>2.16663$. The fixed-residue
input beyond level $1/2$ matters for the separation below.

## 3. Which products must be subtracted?

There are at most $s-1$ factors with multiplicity since each
exceeds $X^{1/s}$. Multiples of a square of any such prime
cost $O(X^{1-1/s})$ before normalization. Let $h_j(s)$ be the
coefficient of $X/L$ in the number of products of $j$ such
primes in $[\sqrt X,X]$, with no test at $m-2$. Put $h_j(v)=0$
for $v<j$, $h_1(v)=1$ for $v\ge1$. For $j\ge2$,
$$
 h_j(s)=\int_{j-1}^{s-1}h_{j-1}(v)\frac{dv}{v}
       \qquad(s\ge j).                                        \tag{5}
$$
Indeed, allowing ordered prime factors and dividing by $j!$,
the prime number theorem gives the integral of
$1/(j!\prod_i u_i)$ on $\sum_i u_i=1$, $u_i\ge1/s$,
in the first $j-1$ coordinates. To see the normalization,
sum the last prime up to $X/(p_1\cdots p_{j-1})$. On the region
where that endpoint exceeds $X^{1/s+\eta}$ the lower cutoff is
negligible, and each other prime contributes the reciprocal
measure $du_i/u_i$ with $u_i=\log p_i/L$. On the remaining strip
the upper bound from the prime number theorem gives $O_s(\eta)$
in the limit. Send $\eta$ to zero. Products below $\sqrt X$
and repeated factors are negligible. Picking the smallest
coordinate $b$ and scaling the others by $1-b$ gives (5) with
$v=(1-b)/b$ and $db/(b(1-b))=-dv/v$.

For $s=5$ a triple can have at most one factor larger than
$\sqrt X$. Picking that coordinate $b>1/2$ instead gives the
discarded coefficient
$$
 J=\int_2^{5/2}\frac{5h_2(v)}{v(5-v)}\,dv,\qquad v=5(1-b).
                                                               \tag{6}
$$
Write $H_s$ for the coefficient retained in $\mathcal H_s$
and $G_s$ for the other composite products. Thus
$$
 \begin{array}{ll}
 H_6=h_2(6)+h_3(6),&G_6=h_4(6)+h_5(6),\\
 H_5=h_2(5)+h_3(5)-J,&G_5=h_4(5)+J .
 \end{array}                                                   \tag{7}
$$
These are counts of integers. To subtract the discarded terms
from (4) we need an upper bound with $m-2$ prime as well.

### Upper sieve on the discarded products

First allow repetitions with weight $1/j!$ per ordered tuple.
This majorizes the squarefree count and leaves its leading
coefficient unchanged. For the part of (6) with a large prime,
specify its slot and sum over slots. All restrictions are now
individual prime intervals and a range for the product.
Here we can dispense with Dirichlet GRH. Write $b_m$ for
the resulting weights, including the product range. For
each family in (7), every fixed $\epsilon>0$ and $A>0$ we have
$$
 \sum_{d\le X^{1/2-\epsilon}}
 \max_{(c,d)=1}\left|
 \sum_{m\equiv c\bmod d} b_m -
 \frac{\sum_m b_m}{\varphi(d)}\right|\ll_{\epsilon,A} X/L^A .
                                                               \tag{8}
$$
This is for the ordered counts with repetitions, before
removing squares. Here is a proof using the
[multiplicative large sieve](https://pub.math.leidenuniv.nl/~evertsejh/Appendix.pdf#page=1)
and [Siegel–Walfisz](https://pub.math.leidenuniv.nl/~evertsejh/Appendix.pdf#page=11).
Both groups of variables used below have power size, so
the argument only needs a bilinear estimate.

By character orthogonality the error of replacing the
principal character by the full mass costs at most
$X^{1-1/s}L^{O(1)}$ in total, since for each product
$$
 \sum_{\substack{d\le X^{1/2-\epsilon}\\(d,m)>1}}\frac1{\varphi(d)}
 \ll L^{O(1)}\sum_{p\mid m}\frac1{p-1}
 \ll L^{O(1)}X^{-1/s}.
$$
For each nonprincipal character write $d=rk$ where $r>1$
is its primitive conductor. We must bound the sum of
$$
 \frac1{\varphi(rk)}\sum_{\chi\bmod r}^{*}
                 \left|\sum_{(m,k)=1} b_m\chi(m)\right|
$$
over $rk\le X^{1/2-\epsilon}$. The asterisk denotes primitive
characters. Use $\varphi(rk)\ge\varphi(r)\varphi(k)$ and
$\sum_{k\le X}1/\varphi(k)\ll L$. Keep the restriction
$(m,k)=1$ on the coefficients throughout.

For $r\le L^B$ with $B$ fixed, hold all but one prime
variable fixed, including in the product bounds. The remaining
prime lies in an interval above $X^{1/s}$. Siegel–Walfisz
gives its character sum up to either endpoint $P$ as
$O_{B,C}(P/L^C)$ for arbitrary $C$. Omitting primes dividing
$k$ costs $O_s(1)$ per such sum. Sum over the other primes
using $P\le X/\prod p_i$ for nonempty intervals and the
harmonic bound. This gives arbitrary logarithmic savings
even after the small conductors and $k$ have been summed.

For $R_0<r\le 2R_0$ above $L^B$ split the primes into dyadic
boxes meeting the product range. Group one variable against
the product of the others, of respective sizes $M,N$ with
$MN\ll X$ and $\min(M,N)\gg X^{1/s}$.
Separate the two product endpoints by truncated Perron at
half-integers on the line $1/L$ with height $X^{10}$.
Each tuple has product $O(X)$ and log-distance from the
endpoint $\gg X^{-1}$, so the truncation errors are negligible
even summed over all moduli. The kernel costs $O(L)$ in
absolute integral. At each height the two sequences have
squared norms $O(M),O(N)$ since an integer has at most $j!$
ordered representations by this many primes. The coprimality
condition with $k$ splits between the sequences.

For fixed $k$, Cauchy–Schwarz and the multiplicative large
sieve on each side give, apart from powers of $L$, at most
$$
 \frac{\sqrt{MN(M+R_0^2)(N+R_0^2)}}{R_0\varphi(k)}
 \ll \frac{X/R_0+X^{1-1/(2s)}+\sqrt X R_0}{\varphi(k)} .
$$
Here $1/\varphi(r)\ll L/R_0$. Since $R_0\le X^{1/2-\epsilon}$,
taking $B$ sufficiently large in terms of $A$ absorbs the
losses from the boxes, conductor ranges, integral and sum
over $k$. This proves (8).

Sieve $m-2$ at odd primes with level $D'=X^{1/2-\epsilon}$
and cutoff $\sqrt{D'}$. Equation (8) bounds the sum of the
absolute errors for $m\equiv2\bmod d$.
Every prime being counted exceeds this cutoff. The upper
linear sieve at parameter 2 gives the factor
$V(\sqrt{D'})F(2)$ with $F(2)=e^\gamma$, hence at most
$4G_s+o(1)$ in our normalization on letting $\epsilon\downarrow0$.

Subtract from (4). The remaining terms are precisely the twins
and the products in (1), up to negligible endpoint and square
errors. Therefore
$$
                A_s-4G_s-o(1)\le \tau_X+B_s\le U_s+o(1).       \tag{9}
$$

### Numerical margins

The following outward enclosures suffice.

| $s$ | $h_2$ below | $h_3$ below | $h_4$ below | $h_5$ below |
|---|---:|---:|---:|---:|
| 6 | 1.609451 | 0.683699 | 0.074769 | 0.000875 |
| 5 | 1.386306 | 0.406105 | 0.014889 | zero exactly |

Also $0.087170<J<0.087185$. Thus $A_6-4G_6>2.8029$,
$A_5-4G_5>1.7583$ and $H_6<2.2932$, $H_5<1.7053$.
The [integer checks](checks/test_rough_changes.py) enclose
(5) and (6) on a mesh of width $2^{-15}$. Each $h_j$ is
nondecreasing. Bound numerator and denominator separately
at the endpoints, rounding out after each addition.
For (4) lower-bound each logarithm by truncating the positive
series in $(x-1)/(x+1)$ for $\log x$. For the upper integral
use a right sum for $\log(1+b)/(2+b)$, increasing on
$[0,3/7]$, with the alternating series through degree seven.

## 4. The actual summands of the centered difference

First ignore the condition on $m+a-2$ in the table. The other
three positions have no prime divisor up to $X^\delta$ for a
sufficiently small fixed $\delta>0$. Uniformly for $1\le t\le T$
the number of such starts is $\ll wX/L^3$. Among them, the
number for which $m+a-2$ also avoids all primes through $y$ is
$$
              \ll \frac{wX}{L^3}\frac{w}{\log y}
                    =o(wX/L^3).                              \tag{10}
$$
Here are details of the upper sieve. Sieve the residues
$2,0,-a$ of $m$ through $X^\delta$ and, for the second
bound, also $2-a$ through $y$. Through $z$ there are just
the two original residues, coincident at 2. Beyond $z$ the
only collisions are at divisors of $a(a-2)(a+2)$, whose
prime reciprocals above $z$ have sum
$O(\log L/(z\log z))=o(1)$. Compared with three independent
positions this saves one factor of $w$ in the sieve cost
through $z$, and the extra position contributes at most
$O(w/\log y)$ by Mertens' theorem.

To justify a constant times the product of local densities,
use the Selberg upper sieve with divisors up to $X^{1/5}$.
If $\nu(p)$ counts the excluded residues, the denominator sum
over squarefree divisors has factors $\nu(p)/(p-\nu(p))$.
Before truncation its normalized mean of $\log d$ is
$\sum_{p\le X^\delta}\nu(p)\log p/p\le (4\delta+o(1))L$.
Take e.g. $\delta=1/100$ so truncation retains a fixed
fraction. The progression errors for pairs of divisors cost
$X^{2/5+o(1)}$ since both the weights and the number of
residue classes per modulus are $X^{o(1)}$.

For clarity, the same finite sieve calculation will be used
with a larger divisor limit in Section 6. Put
$g(p)=\nu(p)/p$, $h(p)=g(p)/(1-g(p))$, extending both
multiplicatively on squarefree products of the sieving primes.
For divisor limit $M$ put $Z=\sum_{d\le M}h(d)$ over these
products. Use weights supported there,
$$
 \lambda_d=\frac{\mu(d)h(d)}{g(d)Z}
    \sum_{\substack{r\le M/d\\(r,d)=1}} h(r).
$$
They satisfy $\lambda_1=1$ and
$|\lambda_d|\le\prod_{p\mid d}(1-g(p))^{-1}=X^{o(1)}$.
Square the sum of the weights over divisors of the product
of the primes at which a start hits a forbidden residue.
This majorizes the survivor indicator. The main term divided
by $X$ is
$$
 \sum_{d,e}\lambda_d\lambda_e g([d,e])
  =\sum_\ell\frac1{h(\ell)}
       \left(\sum_{\ell\mid d}\lambda_d g(d)\right)^2
  =\frac1Z .
$$
The first equality uses $1/g((d,e))=\sum_{\ell\mid(d,e)}1/h(\ell)$,
where $[d,e]$ is the least common multiple. In the inner sum
collect terms with the same $dr$. The divisor sum of $\mu(d)$
over $\ell\mid d\mid dr$ leaves just $dr=\ell$, giving
$\mu(\ell)h(\ell)/Z$ for $\ell\le M$. The reciprocal of the
**untruncated** sum is the product of local survival densities,
and in its normalized measure the probability of $p\mid d$
is $g(p)$. This proves the claimed log mean and explains how
truncation affects the constant.

On $\mathcal C_s(t)$ the uncentered product is exactly
$-\log(m-2)\log(m+a)$. Replacing both logs by $L$ costs
$o(w/L)$ after division by $X$, using the preceding bound
and discarding $m<X/L^{10}$. The normalized sixth moment
of each translate of $R$ is $L^{o(1)}$ by
[the moment calculation](NEIGHBOR_CORRELATIONS.md#replacing-the-prime-weights).
Hölder bounds the terms containing one or two centering
factors in absolute mean by
$$
       L^{1+o(1)}(w/L^3)^{5/6}
          + L^{o(1)}(w/L^3)^{2/3}=o(w/L).
$$
This proves the first assertion of (2). The estimate bounds the total centering error. Individual
centered products can have either sign.

### Transfer to almost every shift under Dirichlet GRH

Put $g(m)=L^2\mathbf1_{\mathcal H_s}(m)\mathbf1_{m-2\ {\rm prime}}$.
By (9) the normalized squared norm is $O(L^2)$.
By (10) and the log replacement,
$$
 K_s(t)=\frac1{S w X}\sum_m g(m)\theta(m+Wt)
                   + O(w/\log y+\log L/L).
$$
Using [the arbitrary coefficient estimate (9)](NEIGHBOR_CORRELATIONS.md#3-from-frequencies-to-errors-at-individual-shifts)
with $h=0$ gives a mean square error $O(L^4/(Dw^2))$ on
replacing $\theta$ by $R$. On the support of $g$,
$b_W(m+Wt)=w$. The denominator 1 term in $R$ therefore
gives exactly $B_s$.

For $1<v\le D$, squarefree and coprime to $W$, put
$m_{v,r}=X^{-1}\sum_{m\equiv r\bmod v}g(m)$.
These masses sum to $S B_s=O(1)$ and each is $\ll1/v$.
Indeed a class forcing a prime divisor of $m(m-2)$ from
$v$ is impossible. Otherwise use the two-position upper
sieve through $X^\delta$ on the progression, skipping primes
dividing $v$. The cost of the skipped primes is
$O((v/\varphi(v))^2)=O(1)$ by the same reciprocal bound.
Thus $v\sum_r m_{v,r}^2\ll1$. As in
[the residue calculation (10)](NEIGHBOR_CORRELATIONS.md#4-one-moving-position-and-actual-fixed-partners),
Parseval and the additive large sieve for the distinct
frequencies $uW/v$ with $(u,v)=1$, spaced by $1/D^2$, bound
the remaining mean square by
$$
 \ll (1+D^2/T)
    \sum_{\substack{v>1\\(v,W)=1}}\frac{\mu^2(v)}{\varphi(v)^2}
 \ll 1/(z\log z).
$$
Combining the errors proves
$$
 \frac1T\sum_{t=1}^T|K_s(t)-B_s|^2
  \ll \frac{L^4}{Dw^2}+\frac1{z\log z}
      +\left(\frac{w}{\log y}+\frac{\log L}{L}\right)^2=o(1).
                                                               \tag{11}
$$
In particular this argument never needs to treat the two
primality tests in the table as independent.

## 5. Applying exactly the same test to the comparison set

Use the construction for $\{0,2\}$ in
[Section 7 of the neighboring correlations note](NEIGHBOR_CORRELATIONS.md#7-a-test-of-what-the-neighboring-data-can-force).
Keep the **actual integer factorization** at $m$ and the
small-divisor test at $m+a-2$. Replace the prime indicators
at $m-2,m+a$ by membership in the random set. This still
forces the two other sites to be empty. Indeed $m$ is
excluded by the pair at distance two, and $m+a-2$ is
excluded by its small divisor. Denote the resulting statistic
with the normalization in (1) by $K_s^{\rm model}(t)$.

There are realizations satisfying all the earlier tests and,
simultaneously for every $1\le t\le T$ and both $s$,
$$
                     K_s^{\rm model}(t)=H_s+o(1).             \tag{12}
$$
This compares with that particular construction. Other artificial
sets could have different behavior on the new tests.

To prove (12), let $U(n)$ equal
$\prod_{p\le y}(1-1/p)^{-1}$ on integers avoiding all primes
through $y$, and zero elsewhere. Since $a+2>2$, the two
occupied sites use independent bits and independent thinning.
Their joint probability is $U(m-2)U(m+a)/L^2$. Average the
two weights over the products in $\mathcal H_s$. Every $m$
is already a unit modulo each $p\le y$. The excluded unit
residues for $m$ are therefore the distinct **nonzero** classes
among $2,-a$. Write $\nu^*_p$ for their number.

Apply Bonferroni at consecutive orders near
$j=\lceil\log L\rceil$. Each resulting modulus $d$ is
squarefree and at most $y^{j+1}=X^{o(1)}$. For each of
these moduli the main term in a unit class is
$|\mathcal H_s|/\varphi(d)$. There are at most $3^{j+1}$
classes per modulus, even with a third exclusion below.
By (8) the summed errors are $O_A(X/L^A)$ for every fixed
$A$ since $3^{j+1}$ is only a fixed power of $L$ at most.
Removing repetitions costs at most $X^{1-1/s+o(1)}$ on
these moduli in total. The relative gap for the main terms
at order $j$ is bounded by
$(3\sum_{p\le y}1/(p-1))^j/j!$, smaller than every inverse
power of $L$. This justifies multiplying the local factors.

Without the small-divisor condition the resulting multiplier
on $|\mathcal H_s|$ in the sum of the two weights is
$$
 \prod_{p\le y}
 \left(1-\frac1p\right)^{-2}
 \left(1-\frac{\nu^*_p}{p-1}\right)
                 = wS(1+o(1)).                               \tag{13}
$$
At 2 the factor is 4. For odd $p\le z$ only 2 is nonzero
among the forbidden residues. The factor at every $p\le z$
is exactly the product of those of $w$ and $S$.
For $p>z$ it is $1+O(1/p^2)$ unless $p\mid a(a+2)$,
when it is $1+O(1/p)$. The exceptional reciprocal sum is
$o(1)$ uniformly. To remove the starts with $m+a-2$ also
a unit through $y$, add $2-a$ to the forbidden list.
Through $z$ nothing changes. Beyond $z$ this imposes one
additional restriction away from divisors of $2a(a-2)(a+2)$,
leaving at most a proportion $O(w/\log y)$ by Mertens.

Now $|\mathcal H_s|=(H_s+o(1))X/L$, proving (12) in
expectation. For fixed $t$ each indicator can share random
choices with only boundedly many others, since a shared site
or two sites at distance two determine the difference of the
starts from a bounded list. Thus the raw count has variance
$O(X)$. Chebyshev and a union bound over $2T$ tests give (12)
with probability tending to one, together with the original
construction's simultaneous conclusions. The same amplification
in (2) also works for its centered products on the selected
starts, using the model weight $L$ at occupied sites, (12)
and the identical moment bound for $R$.

## 6. An unconditional alternative using only neighboring counts

The transfer (11) gives control at individual shifts under
Dirichlet GRH. There is also a way to dispense with it for a
test on averages. In particular **genuine primes cannot
simultaneously have a vanishing normalized twin count, the
comparison value of the marked count and the comparison
accuracy for the other pairs**. This statement needs no
hypothesis on zeros.

Write $\overline K_s=T^{-1}\sum_{t=1}^T K_s(t)$ and define
$$
 u_m=\frac1{wT}\sum_{t=1}^T\theta(m+Wt),\qquad
 V_X=\frac1X\sum_{\substack{1\le m\le X\\(m,W)=1}}(u_m-1)^2 .
$$
The sum of $u_m$ over the marked starts, normalized by
$L^2/(SX)$, equals $\overline K_s+o(1)$ by
(10) and the uniform log replacement. Here the marked starts
are exactly the $m$ counted by $B_s$, regardless of the shift.
For any fixed $r>0$ use
$2ru+(u-1)^2\ge 2r-r^2$, which follows by squaring $u-1+r$.
Sum over these starts, then extend the nonnegative square
to all units. This gives
$$
 (2r-r^2)B_s\le 2r\overline K_s +\frac{L^2}{S} V_X+o(1).
                                                               \tag{14}
$$
With $s=6$, $r=0.18$, (9) now gives the unconditional inequality
$$
 \boxed{\quad 0.3276\,\tau_X+0.36\,\overline K_6+
              \frac{L^2}{S}V_X\ \ge\ 0.3276\cdot 2.8029-o(1).\quad}
                                                               \tag{15}
$$
In particular, along any sequence where $\tau_X\to0$ and
$\overline K_6\le2.2932+o(1)$,
$$
                  L^2 V_X/S\ge 0.09267-o(1).                  \tag{16}
$$
This is also an inequality for the marked centered sum by the
uniform part of (2). The bound does not need (11).

### The variance uses no count at gap two

Put $C(h)=X^{-1}\sum_{1\le n\le X}\theta(n)\theta(n+h)$.
Expansion gives
$$
 w^2 V_X=\frac2{T^2}\sum_{d=1}^{T-1}(T-d)C(Wd)
                    -w+O(L/T)+O_A(L^{-A}) .                  \tag{17}
$$
Indeed, translating each pair to begin at its first position
costs $X^{-1+o(1)}$. The restriction to units is automatic
for primes above $z$. The diagonal costs $O(L/T)$ by the
prime number theorem, the first moment contributes $-2w$
up to arbitrary logarithmic precision, and the number of
units contributes $w+X^{-1+o(1)}$. The same identity holds for
the comparison set with $L$ times its indicator, using its
singleton estimate. The gaps $Wd$ are all larger than two.

For the comparison pairs we can replace $C(Wd)$ by
$\mathfrak S(\{0,Wd\})$ with arbitrary logarithmic precision.
To see the accuracy needed here, write
$$
 \frac{\mathfrak S(\{0,Wd\})}{w}
  = P_z\sum_{b\mid d} a_b,\qquad
 P_z=\prod_{p>z}\left(1-\frac1{(p-1)^2}\right),\qquad
 a_b=\mathbf1_{(b,W)=1}\mu^2(b)\prod_{p\mid b,\ p>z}\frac1{p-2}.
$$
Then $P_z\sum_{b\ge1}a_b/b=1$ by the local factors and
$\sum_{b\le U}a_b\ll\log(2U)$ by Mertens. The triangular
weight of multiples of $b\le T$ in (17) is $1/b+O(1/T)$.
Partial summation handles the tail $b>T$. Thus the predicted
weighted pair mean in (17) is $w+O(w\log(2T)/T)$.
It follows that the comparison set has $L^2 V_X=o(1)$,
incompatible with (16). In particular, if the first two
statistics in (15) agree with that set up to $o(1)$, the
triangular mean of the **actual** neighboring pair counts
exceeds its singular-series mean by at least
$(0.09267-o(1))S w^2/L^2$.

### A smaller analytic input for the averaged test

For the mean alone, Cauchy–Schwarz on the same starts gives
$$
 |\overline K_s-B_s|
       \le L\sqrt{B_s V_X/S}+o(1).                            \tag{18}
$$
### A fixed positive excess by averaging the marked starts

One can remove the factor $L^2$ in (16) at the cost of a
factor $w^2$ and a smaller positive constant. In particular
the triangular mean of the neighboring pair counts must
have an excess bounded away from zero in the same scenario.

Let $g_s$ be $L^2/S$ times the indicator of the set counted by
$B_s$, extended by zero outside $[\sqrt X,X]$. For $1\le J_0\le T$
average the weight first,
$$
 F_s(n)=\frac1{J_0}\sum_{h=0}^{J_0-1}g_s(n-Wh).
$$
By the same uniform count as in (10),
$$
 \overline K_s-B_s
    =\frac1X\sum_{n=1}^X F_s(n)(u_n-1)+O(J_0/T)+o(1).
                                                               \tag{19}
$$
Indeed, translating $n=m+Wh$ replaces the interval of shift
indices $[1,T]$ by $[1+h,T+h]$. Each added or removed index
contributes $O(1)$ before division by $T$, by the upper sieve
on $m-2,m,m+Wt$ for $1\le t\le2T$. No zero shift enters.
The endpoints of the $n$ interval cost $X^{-1+o(1)}$.
The support of $F_s(n)$ is still on units modulo $W$.

For $1\le d<J_0$ the two marks at $m$ and $m+Wd$ imply
that all four positions $m-2,m,m+Wd-2,m+Wd$ avoid every
prime through $X^{1/10}$. The product of their local survival
densities is uniformly
$$
 (1+o(1)) S w^2\left(\frac{10 e^{-\gamma}}L\right)^4.
$$
Indeed through $z$ there are just the two residues of the
twin pattern. Relative to four independent factors this gives
$w^2$ times the twin singular product through $z$.
Beyond $z$ use the same exceptional reciprocal estimate as
in (10), and the other ratios are $1+O(p^{-2})$.

Use the Selberg upper sieve as in Section 4, now with divisors
up to $X^{1/2-\epsilon}$. The normalized mean of $\log d'$
in the untruncated denominator sum is at most $(0.4+o(1))L$.
By Markov's inequality at least a fraction
$1-(0.4+o(1))/(1/2-\epsilon)$ remains for any fixed small
$\epsilon>0$. The error from the pairs of divisors is
$O(X^{1-2\epsilon+o(1)})$. Letting $\epsilon$ decrease to zero
gives an upper bound of five times the local prediction in
the limit. Restoring the two factors $L^2/S$ and using
$X^{-1}\sum_m g_s(m)^2=(L^2/S)B_s$ on the diagonal gives
$$
 \frac1X\sum_{n=1}^X F_s(n)^2
 \le (C_*+o(1))w^2+\frac{L^2 B_s}{S J_0},\qquad
 C_*=\frac{50000 e^{-4\gamma}}{S}.                             \tag{20}
$$

Take $J_0=\lceil L^2\rceil$ for $T=\lceil L^8\rceil$.
The diagonal is $o(w^2)$ and $J_0/T=o(1)$.
Apply Cauchy–Schwarz to (19) and then (9). With
$$
 E_X=\frac2{T^2}\sum_{d=1}^{T-1}(T-d)
             \big(C(Wd)-\mathfrak S(\{0,Wd\})\big)
       =w^2V_X+o(1)
$$
by (17), we obtain **unconditionally**
$$
 \boxed{\quad \tau_X+\overline K_s+
        \sqrt{C_*\max(0,E_X)}\ \ge\ c_s-o(1).\quad}            \tag{21}
$$
In deriving this form one can restrict to bounded $w^2 V_X$
since otherwise the inequality is automatic. In particular
if $\tau_X\to0$ and $\overline K_6\le2.2932+o(1)$, then
$$
           \liminf E_X\ge \frac{(0.5097)^2 S e^{4\gamma}}{50000}>0 .
                                                               \tag{22}
$$
Thus even an $o(1)$ upper error for this **one weighted
average** of the other prime pairs would force the marked
excess in the absence of twins. This argument also localizes
the alternative. The two-position upper sieve gives
$C(Wd)\ll w$ uniformly here. In the case (22) at least
$\gg T/w$ neighboring gaps must have positive error exceeding
half of the constant in (22).

### A smaller analytic input for the averaged test

For the mean alone, (19) and (20) show that $w^2V_X=o(1)$
suffices for $\overline K_s=B_s+o(1)$. Under Dirichlet GRH
use the [short progression estimate](NEIGHBOR_CORRELATIONS.md#the-short-progression-estimate)
at the **single modulus** $W$ and length $T$ in progression
steps. One can use that note with exponent $16$ so that
the allowed segment length covers $T$. It gives
$w^2 V_X\ll (T L^2+L^4/W+X^{-1/3})/T^2$.
This works for the mean even with $T=\lceil L^2\log L\rceil$
and the same $J_0=\lceil L^2\rceil$. For this shorter version
(10) is unchanged and the centering in (2) may be kept
fixed. Equation (11) and the assertion about almost every
shift use the longer range.

### Other fixed even gaps

The same argument works for each **fixed** positive even gap
$b$. Replace the positions $m-2,m+a-2$ by $m-b,m+a-b$,
the forbidden pattern by $\{0,b\}$ and all normalizations $S$
by $S_b=\mathfrak S(\{0,b\})$. Keep the identical product
sets $\mathcal H_s$ and the same $W,T$. All constants in the
table are unchanged.

Indeed, primes dividing $b$ impose no sieve loss on either
side, apart from finitely many small primes being counted.
The two sieves now use residues $-b$ and $b$ on moduli coprime
to $b$. The product over $p\nmid b$ of $1-1/(p-1)$ through a
cutoff $u$ is asymptotic to $S_b e^{-\gamma}/\log u$. The
distribution input in Section 2 permits any such fixed
nonzero residue. In the comparison construction and the
upper sieves, for large $X$ every prime dividing $b$ divides
$W$. At these primes both pair positions coincide, so the
factor in (13) is $(1-1/p)^{-2}$ as required for $wS_b$.
Above $z$ the exceptional primes now divide $a(a-b)(a+b)$
and have the same reciprocal bound. The two selected sites
are at distance $a+b>b$, so the independence argument is
unchanged.

In particular (21) holds for each such gap with
$C_*=50000 e^{-4\gamma}/S_b$. The quantity $E_X$ is
**common to all these tests**, as it involves only $Wd$.
The bounds hold simultaneously for any fixed finite list
of gaps. This gives no claim of uniformity for a growing
list or of joint primality at three or more offsets.

## 7. What remains

The [joint count calculation](JOINT_COUNTS.md#1-keeping-both-counts)
improves the sixth-root interval below from $[2.8029,3.625]$
to $[2.8637,3.5412]$ for $\tau_X+B_6$. The original constants
are kept here to show what follows from the simpler sieve.
The [remaining signed sum](JOINT_COUNTS.md#6-a-remaining-sum-supported-on-two-composites)
uses only composite neighbors.

Under Dirichlet GRH, (9) and (11) give a lower bound in
terms of counts that exclude twins on both rows of the table,
$$
 \tau_X\ \ge\
 \max\{0,\ 2.8029-\overline K_6,\ 1.7583-\overline K_5\}
       -o(1).                                                 \tag{23}
$$
If $\tau_X\to0$ along a sequence, then on all but $o(T)$ shifts
of that sequence both tests exceed the respective comparison
values by at least $0.5097-o(1)$ and $0.0530-o(1)$.
Thus the comparison set with no twins fails (3) already
on a class of **negative** changes, even though its unmarked
neighboring prime counts are accurate.

It would suffice to prove $\liminf_X\overline K_6<2.8029$
or $\liminf_X\overline K_5<1.7583$. Even an upper bound with
fixed slack on a positive proportion of shifts for arbitrarily
large $X$ would suffice by (11). The current upper bounds
$3.625$ and $3.500$ leave this open. Unconditionally, the same
thresholds for $B_6$ and $B_5$ suffice by (9). In fact (11) identifies
the obstruction exactly as an upper bound for $B_s$, a
prime next to a specified product of two or three primes.
Longer averaging alone cannot lower its mean.

A concrete way to sharpen this test is to separate the two
factor counts in $B_6$. It is enough to bound their
**combined** excess over $H_6$ below $0.5097$ with fixed slack.
Bounding each contribution by a separate multiple of its
integer density loses their dependence on the same sieved
prime. The issue is to limit their joint excess, with the
factor count and the fixed shift of two both retained.

## 8. Verification

[RoughChanges.lean](BitstringSieve/RoughChanges.lean) checks
20 finite lemmas on divisibility, the product cutoff, the
sign and centering, residue masses and energy, the sieve
subtraction, variance expansion, rational margins and the
implication of an upper bound with slack. [Independent tests](checks/test_rough_changes.py)
check the integral bounds by integer arithmetic, local factors,
the four positions, the variance, block translation and the
finite Selberg sieve weights. The analytic estimates,
limiting arguments, other-gap extension and model existence
proof are outside Lean.
