# Variance over the lifts of a row prime

The [last calculation](DISTINGUISHED_PRIMES.md#81-a-more-specific-subtraction-using-the-row-prime)
asked for a power saving below $R^{3/2}$ in a mean variance
of sums of two fractions. We obtain such a saving for the
separated weights needed at the balanced endpoint. The same
argument works for sums of three fractions in two other ranges.

There are two important restrictions. The coefficient on the
denominator must be independent of the modulus being averaged,
and the weight on the short numerator must have controlled
variation. We arrange both by choosing which variable to leave
inside a moment and by retaining the whole additive phase in
Poisson summation.

Here are the consequences at $h=2$ and $h=-2$ separately.
We give conservative exponents to make the strict gains explicit.

* The [prime-factor count (1)](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors)
  with absolute errors for each $m,c$ holds for
  $H\asymp R\asymp X^\beta$ through $\beta=8/15+10^{-7}$.
  In particular the correlation estimate (2) and the
  representation asymptotic (3) there extend through this value.
* The [uniform step estimate (12)](DISTINGUISHED_PRIMES.md#63-the-whole-step-range)
  with absolute values in each original row holds through
  $D=p\ell r\le X^{1+1/18+10^{-7}}$. Here we use the actual
  cutoff on $c$ and its Möbius weight. We do not claim the
  stronger absolute values over $c$ in this additional unequal
  range.

The improvements are small. The reason for crossing the endpoints
is that one can **subtract a complete frequency before bounding
the other frequencies**. No distribution result for the full
tail is assumed.

## 1. The variance and a positive majorant

Write $e_q(x)=\exp(2\pi i x/q)$ and use bars for inverses in
its argument. For $d\sim A$ meaning $A<d\le2A$, and positive
$k\asymp K$ in an interval in $[K,2K]$, let
$$
 F_q(z)=\sum_{\substack{d\sim A\\(d,q)=1}}a_d
                  \sum_k b_k e_q(zk\bar d).
$$
Here $|a_d|\le1$, and the supremum plus the total variation
of the sequence $b_k$ on its interval is at most one. These
coefficients are the same for all $q$. More generally a cost
$V$ in the variation norm gives a factor $V^{2j}$ in a
$2j$-th moment by homogeneity.

Suppose $q=Mm=Mp\ell$, $M=1080$, with $p$ a row prime.
Let $N_q(b)$ be the coefficient at $b\bmod q$ in the Fourier
expansion of $F_q^2$. It counts ordered pairs of fractions
$k_1/d_1+k_2/d_2$ with the product weights. Write $\bar N_q$
for the mean in each fiber of reduction modulo $q/p$. By
[the exact subtraction (13)](DISTINGUISHED_PRIMES.md#81-a-more-specific-subtraction-using-the-row-prime),
$$
 \sum_{b\bmod q}|N_q(b)-\bar N_q(b\bmod q/p)|^2
  =\frac1q\sum_{\substack{z\bmod q\\p\nmid z}}|F_q(z)|^4
  \le\frac1q\sum_{z\ne0\bmod q}|F_q(z)|^4.                    \tag{1}
$$
This version has absorbed the fixed multiplier of the inverse
into $z$. A fixed nonzero multiplier such as $h$ also works in
(1) with a constant on the upper bound for $p\nmid h$, since
multiplication has bounded multiplicity and cannot reach zero
from this set.

The right side remains positive when we enlarge the sum of
moduli to **all integers** in a dyadic interval. This enlargement
is where independence of the coefficients from $q$ enters.
For $j=2,3$ set
$$
       \mathcal V_j=\sum_{q\sim Q}\frac1q
                            \sum_{z\ne0\bmod q}|F_q(z)|^{2j}.
$$

**Moment estimate.** Suppose the three base-$X$ logarithms of
$Q,A,K$ are each within $1/1000$ of the indicated values in
one row of the table.

| $j$ | $\log_X Q$ | $\log_X A$ | $\log_X K$ | Use |
| ---: | ---: | ---: | ---: | --- |
| 2 | $8/15$ | $4/15$ | $1/15$ | balanced fourth moment |
| 3 | $8/15$ | $2/15$ | $1/15$ | short denominator |
| 3 | $5/9$ | $1/6$ | $1/18$ | unequal step range |

Then, for sufficiently large $X$,
$$
          \boxed{\quad\mathcal V_j\ll
                   (AK)^{2j}X^{-1/100000}.\quad}                \tag{2}
$$

For example at $Q\asymp R=X^{8/15}$, $A\asymp\sqrt R$ and
$K\asymp R^{1/8}$, dividing (2) by $Q$ gives
$O(R^{3/2}X^{-1/100000})$ for the mean upper bound in (1).
One may sum over the actual $m=p\ell$ and divide by the
ambient scale of $m$ since $M$ is fixed. Each $m$ has at most
a divisor-function number of representations, absorbable by
reducing the saving. A mean normalized by the size of a
particular subset of moduli incurs its reciprocal density.

## 2. What the zero frequency subtracts

Take a nonnegative Lipschitz function $W$ supported on
$[1/2,4]$, at least one on $[1,2]$. It suffices to bound the
sum with weight $W(q/Q)$ on all positive $q$. Use the same
weights when expanding every modulus. In a tuple of $2j$ pairs
$(d_i,k_i)$ set
$$
 D_0=\prod_i d_i,\qquad
 N=\sum_i \epsilon_i k_i D_0/d_i,\qquad
 \epsilon_i=\begin{cases}+1&i\le j,\\-1&i>j.\end{cases}
$$
Here $D_0$ is a denominator product, distinct from the original
line step $D$. Let $\lambda$ be the product of $a_{d_i}b_{k_i}$
on the first half and of their conjugates on the second half.
Orthogonality gives each tuple the weight $\lambda$ times
$$
 \mathcal C(N,D_0)=
 \sum_{(q,D_0)=1}W(q/Q)
          \left(\mathbf1_{q\mid N}-\frac1q\right).              \tag{3}
$$
The second term comes from deleting just $z=0$. Replacing (3)
by the sum of absolute values over moduli would lose the gain.

Let $T=KA^{2j-1}$, $S=T/Q$ and $Z=X^{1/800}$. In all three
boxes $S>X^{1/10}$, $A>K>Z$ by power margins. Factors
$X^\epsilon$ below mean bounds available with every fixed
positive $\epsilon$, with constants allowed to depend on it.
All the quantities to which the divisor bound is applied have
polynomial size.

Tuples with $N=0$ cost
$$
                      \ll_\epsilon X^\epsilon Q(AK)^j .         \tag{4}
$$
This uses the [rational energy bound with repetitions](DISTINGUISHED_PRIMES.md#41-exact-rational-equalities-including-repetitions)
from [Bloom and Maynard, Theorem 2](https://arxiv.org/pdf/2011.13266#page=2).
For $N\ne0$ we have $|\mathcal C|\ll_\epsilon X^\epsilon$ by
counting divisors of $|N|$. Restrict to $|N|\ge T/Z$ by
a Lipschitz cutoff $\chi(|N|Z/T)$ zero up to 1 and one
from 2 onwards. This costs $O_\epsilon(X^\epsilon(AK)^{2j}/Z)$,
since fixing all variables except $k_1$ leaves $O(1+K/Z)$
choices in the discarded range.

### 2.1 Removing primes shared with the denominators

For $N\ne0$ write
$$
 G=\prod_{l\mid D_0,\ l\ {\rm prime}} l^{v_l(|N|)},\qquad
 n=|N|/G.
$$
This uses the **entire** power in $N$, which may exceed the
power in $D_0$. We claim
$$
 \#\{\text{tuples with }N\ne0,\ G>Z\}
               \ll (AK)^{2j} Z^{-1/80}.                       \tag{5}
$$
All counts here may use the full boxes of integers, ignoring
the coefficients.

If some prime $l>\sqrt Z$ divides both $N$ and $D_0$, it must
divide two denominators or a denominator and its own numerator.
Indeed with just one denominator divisible by $l$, reduction of
$N$ modulo $l$ leaves just that term. The cost relative to
the full box is $O(\sum_{l>\sqrt Z}l^{-2})=O(Z^{-1/2})$.
The bound for multiples holds also near the ends of the
intervals since all variables are positive and in dyadic ranges.

Otherwise $G>Z$ has a divisor $u$ in $(\sqrt Z,Z]$ by
multiplying prime factors with repetitions until crossing
$\sqrt Z$. Let $\rho(l^v)$ be the proportion of residues of
all tuple variables modulo $l^v$ for which $l\mid D_0$ and
$l^v\mid N$. Extend multiplicatively. We have
$$
             \rho(l^v)\ll_j\min(l^{-2},l^{-v/10}).
$$
The first bound is the preceding argument modulo $l$.
For the second, if any of the at most five denominators
$d_i$, $i\ne1$, has valuation at least $v/10$, this costs
$O_j(l^{-v/10})$. Otherwise the coefficient of $k_1$ has
valuation below $v/2$. Solving the linear congruence in $k_1$
costs at most $l^{-v/2}$. Consequently
$\sum_{u\ge1}u^{1/40}\rho(u)<\infty$ by the Euler product.
For $v\le20$ use $l^{-2}$ and for $v>20$ sum the geometric
tail with ratio $l^{-3/40}$. Since $u\le Z<\min(A,K)$,
counting each residue in its interval costs only a bounded
factor over uniform density. Summing $\rho(u)$ for $u>\sqrt Z$
now gives (5).

### 2.2 The complementary divisor

For $G\le Z$ and $|N|\ge T/Z$ we have $n/Q\ge S/Z^2$.
The allowed divisors $q$ in (3) are precisely the divisors
of $n$. Switch $q=n/w$. A divisor $w$ of $n$ is equivalently
a divisor of $N$ coprime to $D_0$. Uniformly for $U\ge1$,
$$
 \sum_{(w,D_0)=1}\frac{W(U/w)}w
   =\frac{\varphi(D_0)}{D_0}\int_0^\infty W(y)\frac{dy}{y}
                         +O_W(\tau(D_0)/U).
$$
The same holds for $W(w/U)$. Expand coprimality by Möbius
inversion and compare the sum on each progression with the
integral by bounded variation. In the first integral use
$y=U/w$. Taking $U=n/Q$ and $Q$ respectively shows that (3)
equals
$$
 \sum_{(w,D_0)=1}W\left(\frac{|N|}{G w Q}\right)
              \left(\mathbf1_{w\mid N}-\frac1w\right)
       + O_\epsilon\left(X^\epsilon(Z^2/S+1/Q)\right).          \tag{6}
$$
The two principal terms thus cancel up to the displayed error.
The new scale is at most a constant times
$S$, much smaller than $Q$ in the three boxes.

We need to separate the dependence on $G$. In the main sum of
(6) insert
$$
  \sum_{\substack{g\le Z\\\operatorname{rad}(g)\mid D_0}}
  \ \sum_{\substack{b\le Z\\ b\mid D_0}}
             \mu(b)\mathbf1_{gb\mid N}                         \tag{7}
$$
using $g$ in place of $G$ inside $W$ in each summand.
Indeed for $G\le Z$ any admissible $g$ divides $G$, and the
inner sum enforces $(N/g,D_0)=1$ when $g\mid N$. Every divisor
needed in this inversion divides $G/g$, so truncation is exact.
Only $g=G$ survives. We can now extend to $G>Z$ at the cost
in (5) times $X^\epsilon$. For $N\ne0$ the pairs $gb\mid N$,
the divisors $w\mid N$ and the reciprocal-weight sum over $w$
all cost at most $X^\epsilon$ together. The cutoff at $N=0$
remains in force.

## 3. Bounding the complementary frequencies

Fix $g,b$ in (7) and put $l=gb\le Z^2$. Split each of the
$4j$ variables into residue classes modulo $l$. This decides
all the conditions in (7), since $b$ and $\operatorname{rad}(g)$
divide $l$. In every nonempty case all prime factors of $l$
divide $D_0$, so $(w,l)=1$. This last fact protects the
nonzero frequencies when we sum over $k$ in progressions.

### 3.1 An elementary separation

The product $\chi(|N|Z/T)W(|N|/(gwQ))$ is supported with
$S/(4gZ)\le w\ll S/g$. Impose this range on $w$. In the
coordinates $k_i/K,d_i/A$ its Lipschitz constant is $O_j(Z)$,
since $N/T$ is a fixed polynomial in those coordinates.
Divide each coordinate interval into $O(Z^2)$ pieces of
length at most $Z^{-2}$. Replace the product by its value at
one point in the cell, still allowing dependence on $w$.
This costs $O(1/Z)$ per tuple before the divisor sums.
The total error is $O_\epsilon(X^\epsilon(AK)^{2j}/Z)$ by
the divisor argument following (7). On a cell containing
$N=0$ the replacement is identically zero for large $X$,
since the variation of $N/T$ there is $O_j(Z^{-2})$.

The number of choices of $g,b$, residue classes and cells
together is at most
$$
                     O_j(Z^{2+16j})\ll Z^{50}.                 \tag{8}
$$
This loss is deliberately crude. Within one choice the
coefficients of the pairs separate, and the remaining conditions
on $w$ are its range, $(w,l)=1$ and the requirement that each
$d_i$ be a unit modulo $w$.

### 3.2 A bound at every nonzero frequency

For one pair in one cell write
$$
 U_w(z)=\sum_{d}\alpha_d
                 \sum_k b_k e_w(zk\bar d),
$$
with the selected intervals and classes, $(d,w)=1$ and
$|\alpha_d|\le1$. Conjugate versions are allowed. For
$z\ne0\bmod w$ and $(l,w)=1$,
$$
                  |U_w(z)|\ll_\epsilon X^\epsilon(A+K).
                                                                  \tag{9}
$$
The sum on $k$ is bounded by a constant times
$\min(K,w/|t|)$ by geometric summation and partial summation.
Here $t$ is a centered representative of $zl\bar d\bmod w$,
so $0<|t|\le w/2$. For $1\le T_1\le w/2$ the number of $d$
with $|t|\le T_1$ is at most
$$
          O_\epsilon\left(X^\epsilon(1+AT_1/w)\right).
$$
Indeed $dt\equiv zl\bmod w$ and $0<|dt|\le 2AT_1$.
Count the possible signed integer products and then their
factorizations. Summing dyadically with the geometric bound
proves (9), including the case $w<K$.

### 3.3 The two remaining factors

For the same cell we also have
$$
       \sum_{w\ll S}\frac1w\sum_{z\bmod w}|U_w(z)|^2
                \ll_\epsilon X^\epsilon\big(SAK+(AK)^2\big).     \tag{10}
$$
Expand and take absolute values after orthogonality. When
$kd'=k'd$ there are $O_\epsilon(X^\epsilon AK)$ pairs of
pairs by the divisor bound. Otherwise $w$ divides a fixed
nonzero integer of polynomial size. The unit conditions on
$d,d'$ are used before clearing denominators.

For $(w,D_0)=1$ the signed kernel in (6) is
$$
 \mathbf1_{w\mid N}-\frac1w
       =\frac1w\sum_{z\ne0\bmod w}
          e_w\left(z\sum_i\epsilon_i k_i\bar d_i\right).
$$
We now have a product of $2j$ sums of the form $U_w(z)$.
Apply (9) to $2j-2$ factors. Apply Cauchy–Schwarz and (10)
to the last two over $w,z$ with measure $1/w$. The cell
weight depending on $w$ is bounded. Including (8), the cost
divided by $(AK)^{2j}$ is at most
$$
 \ll_\epsilon X^\epsilon Z^{50}
          K^{-(2j-2)}\left(1+\frac{A^{2j-2}}{Q}\right).          \tag{11}
$$
We used $A\ge K$ and $S/(AK)=A^{2j-2}/Q$. Notice that the
large smooth frequency sum is used **after** the divisor
switch. The old second moment alone at scale $Q$ would give
the larger factor $1+Q/(AK)$.

Combining the bounds gives
$$
 \frac{\mathcal V_j}{(AK)^{2j}}\ll_\epsilon X^\epsilon
 \left(
 \frac{Q}{(AK)^j}+Z^{-1/80}+\frac{Z^2}S+\frac1Q
 +Z^{50}K^{-(2j-2)}\left(1+\frac{A^{2j-2}}Q\right)
 \right).                                                       \tag{12}
$$
In the three boxes of Section 1 the first term is at most
$X^{-1/20}$ and each term of (11) before $X^\epsilon$ is at
most $X^{-1/100}$. We have $Z^{-1/80}=X^{-1/64000}$.
Taking $\epsilon$ sufficiently small proves (2).

## 4. Inserting the estimate into the prime count

We use the notation of the
[prime-count theorem](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors).
Thus $m\sim H$, $ce\sim R$, $q=Mm$, and $e$ carries a von
Mangoldt weight. The parameters $H,R$ may change by constant
factors. In particular $Q\asymp H$. We recall precisely the
two features of the previous proof needed here.

### 4.1 Keeping the smooth numerator

In [the completion (4)](DISTINGUISHED_PRIMES.md#3-completion-in-the-partner-variable)
for a fixed class $s\equiv u\bmod M$ retain the phase
$$
         e_q\left(k(mu+h)\overline{ce}\right)                   \tag{13}
$$
as one character. Do not separate it by splitting $k$ into
classes. After subtracting the zero frequency, the remaining
analytic weight is
$$
 \frac{X}{qce}\widehat W_{m,c}\left(\frac{kX}{qce}\right)
                 \exp\left(-2\pi i\frac{kh}{qce}\right).
$$
As in the previous proof the intervals may depend on $m,c$.
Smooth over width $X^{-\rho}$ in $x/X$ and split frequencies
by sign and size $K\ll X^{2\rho}HR/X$. The smoothing error
$O_\epsilon(X^\epsilon(X^{1-\rho}+H R^{3/4}))$ saves a
power in all ranges below.

Use [Fourier inversion in the logarithm](DISTINGUISHED_PRIMES.md#31-separating-the-fourier-weight)
on this analytic weight. Three integrations by parts give
a bound $O(X^{6\rho}/(1+|\tau|^3))$ on the resulting
coefficients after taking out $X/(HR)$. In each integral the
$k$ weight is $(k/K)^{i\tau}$ on its dyadic interval. Its
variation norm is $O(1+|\tau|)$ and is independent of $m,c$.
This cost is integrable since we take the $2j$-th root
**before** integrating. In the free-factor terms the same
linear cost in $|\tau|$ comes from partial summation in that
factor, with the $k$ sum taken trivially instead.

Consider a bilinear term $ce=dy$ with $d\sim A$, $y\sim B$,
$AB\asymp R$. We will specify which factor is $d$. Suppose
its coefficient $a_d$ is independent of $m$, apart from the
unit condition $(d,q)=1$. The other coefficient can depend
arbitrarily on $m,y$ up to the divisor bounds. For each fixed
$u$ put $z=(mu+h)\bar y\bmod q$. Then
$$
       (mu+h,Mm)\le M(m,h)\le2M.
$$
Thus $z\ne0$ for large $m$ and each $z$ occurs $O_M(1)$ times
since $B\ll H$. This remains true for either sign of $k$.
Partitioning into the fixed number of choices of $u$ is harmless.
In particular the actual inverse phase avoids the zero in (2).

Let $T_m=\sum_{y\sim B}b_{m,y} F_q((mu+h)\bar y)$ on units,
normalizing the bounded weights to one. Hölder first in $y$
and then over $m$ gives
$$
 \left(\frac{\sum_{m\sim H}|T_m|}{HR}\right)^{2j}
 \ll_M \frac{\mathcal V_j}{B A^{2j}}
 \ll \frac{K^{2j}}B X^{-1/100000}                               \tag{14}
$$
in the boxes of (2). The first inequality uses $q\asymp H$
and enlarges from $q=Mm$ to all $q$ by positivity. Outside
these boxes we can always use
[the earlier moment estimate (7)](DISTINGUISHED_PRIMES.md#4-a-moment-estimate-averaged-over-the-moduli),
$$
 \ll_\epsilon X^\epsilon\left(
            \frac H B(K/A)^j+\frac{K^{2j}}B\right),             \tag{15}
$$
which allows both coefficients to depend on $m$. In this
application one completes over all $z$ with the bounded
multiplicity just proved. The congruence in the old moment
argument then has multiplier one, independent of $m$.
The losses from separating cutoffs, dyadic sums and the
Fourier integration are $X^{O(\rho)+\epsilon}$ in the final
normalized estimate. We choose $\rho$ and then $\epsilon$
after the strict margins below.

### 4.2 Choosing a factor independent of the modulus

For comparable sizes we retain the full strength of the
absolute values in the earlier count. In particular any
arbitrary phase depending on $m,c$ must stay on the side
carrying $c$. Here and below a variable is called independent
of $m$ when its coefficient, apart from the explicit
coprimality test, can be chosen independent of $m$ in each
separated term.

Set $U=\lfloor R^{0.26}\rfloor$, increasing the earlier
cutoff. First take $c\le R^{0.74}$.

* For $c\ge U$ use the two factors $c,e$ directly. Both
  are $\gg R^{0.26}$ and $e$ is the independent side.
* For $c<U$ apply the [same Vaughan identity](DISTINGUISHED_PRIMES.md#5-using-the-primality-of-the-partner-factor)
  to $\Lambda(e)$. The final convolution gives two factors
  at least $U$, attaching $c$ to the first one. The isolated
  short term is absent.
* In the first two convolutions the product is $c a b y$
  with $a,b\le U$ and $y$ free or log weighted. Take $b=1$
  in the first. If $cab<U$ use the free-factor estimate.
  If $U\le cab\le R^{0.74}$ take $cab,y$. If $cab>R^{0.74}$
  take $ca,by$. In the last case
  $R^{0.48}<ca\le R^{0.52}$, so both new factors exceed the
  required lower bound.

In each bilinear piece the factor not containing $c$ is
independent of $m$. For clarity, write the two groups as
$cz$ and $d$ so $e=zd$. The cut $e\in J_{m,c}$ specifies
an interval for $d$ given $m,c,z$. Its endpoint tests
separate by Fourier expansion of the sign of a difference
of integer indices on a cyclic group of polynomial size.
The sum of absolute normalized Fourier coefficients is
$O(\log X)$ by the geometric series. The resulting coefficient
of $d$ is independent of the other endpoint. In the regrouped
case $e=a(by)$ and the additional test $cab>R^{0.74}$
separates in $b$ versus $ca$ by the same argument before
grouping $by$. Split factors modulo $M$ for the class of $e$.
Grouping by products costs at most $X^\epsilon$ by the
divisor bound. Neither step puts a new weight on $k$.

For $R^{0.74}<c\le R^{3/4}$, take $c,e$ directly. The
shorter factor $e$ now lies between $R^{1/4}$ and
$2R^{0.26}$ and is independent of $m$. This last case
needs the sixth moment in (14) near its lower endpoint.

For $cab<U$, the free factor has size $\gg R^{0.74}$.
Repeating the [complete-period and incomplete-period estimates](DISTINGUISHED_PRIMES.md#52-the-free-factor)
based on the [Weil bound](https://arxiv.org/pdf/1502.00769#page=1)
gives the normalized bound, apart from the stated losses,
$$
                    K^2/H+K^{3/2} H^{1/2}/R^{0.74}.            \tag{16}
$$
Only the count of allowed short products and the reciprocal
length in the second term changed. The linear term in the
phase from any fixed residue condition still has denominator
dividing $M$. The inverse coefficient in (13) has gcd at most
$2MK$ up to an absolute constant, so the same completion
bound applies, including the Ramanujan estimate on complete
periods.

## 5. Margins at the two endpoints

Use lower-case letters $h_0,r_0,a,k_0$ for the base-$X$
logarithms of $H,R,A,K$ respectively. The signed gap is
still $h$. In each use of (14) the exponent of $K^{2j}/B$
will be at most $4\cdot10^{-6}$ apart from $o(1)$ due to
constant factors. This leaves a strict saving against
$10^{-5}$, including after taking the $2j$-th root.
All comparisons below are for sufficiently large $X$.

### 5.1 Comparable sizes

It suffices to treat $8/15\le\beta\le8/15+10^{-7}$, with
$H,R\asymp X^\beta$. Then $k_0\le1/15+3\cdot10^{-7}$ for
small enough $\rho$. The free-factor bound (16) saves a
power, since $3k_0/2-0.24\beta$ and $2k_0-\beta$ are negative.

For the other terms initially label the shorter scale $A$.
Then $\beta/4+o(1)\le a\le\beta/2+o(1)$. The fourth moment
(15) has exponents
$$
                      2k_0-a,\qquad 4k_0+a-\beta
$$
up to $o(1)$. If $k_0\le1/15-2\cdot10^{-6}$ these are
strictly negative throughout. Otherwise they are still
strictly negative in the middle interval
$$
             2/15+2\cdot10^{-6}\le a\le4/15-2\cdot10^{-6}.
$$

At the **upper** end choose the independent side for $A$
even if slightly longer. Its new exponent is at most
$4/15+2.5\cdot10^{-6}$ and is within $1/1000$ of $4/15$.
Use the first box of (2) and (14) with $j=2$.
Here $4k_0+a-\beta\le4\cdot10^{-6}$.

At the **lower** end only the case $c>R^{0.74}$ in Section 4.2
is possible. Thus $A$ is already independent of $m$. Use
the second box with $j=3$. Here
$6k_0+a-\beta\le4\cdot10^{-6}$. At $a=\beta/4$ and
$\beta=8/15$ the old sixth moment would have exponent zero
in this term. The subtraction is required at this end too.

These cases prove the asserted extension of the prime-factor
count. As in [the earlier transfer](DISTINGUISHED_PRIMES.md#62-unequal-sizes),
the higher powers satisfy $e>R^{1/4}$ and cost a power saving
even with absolute values. Partial summation recovers the
unweighted prime test. The derivations of the two-prime
correlation and of the three-prime representation count in
[Sections 1 and 2](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors)
therefore apply in the added interval. The powers saved in
comparison with actual prime sums are distinct from the
errors in replacing those sums by their leading asymptotics.

### 5.2 The original unequal step range

Put $\delta=1/18+10^{-7}$ and $\xi=10^{-8}$.
Return to the [original divisor weights](SHORT_LINES.md#1-statement).
As in [the earlier step proof](DISTINGUISHED_PRIMES.md#63-the-whole-step-range)
we need only $X<D\le X^{1+\delta}$. The boxes
$R<X^{1/2-\xi}$ still save a power by the earlier estimate
since $2\delta<0.24$. For the others,
$$
 HR\asymp D,\quad H\gg X^{1/2}/L^{O(1)},\quad
 R\ge X^{1/2-\xi},\quad HR\ll X^{1+\delta}.
$$
Both divisors are proper by the same size calculation.
We have $c\le Y_p\le X^{0.285}\le R^{3/4}$.

There is an extra point about separation here. The absolute
value is required in each row $p$, and we keep the actual
coefficient $\mu(c)\mathbf1_{c\le Y_p}$. The window in $x$
depends on $p$, independently of $c$. The factor $m=p\ell$
determines $p$ because $p>X^{0.43}$ and $m<X^{0.57}$ in
these boxes. Thus after expanding the residue test in classes
of $s$ the arbitrary coefficients, including the smoothed
transform, depend only on $m$ for each fixed class. The
comparison $c\le Y_p$ separates by the integer Fourier
expansion used above. The restriction on $mce$ and the box
on $ce$ separate as well. For an integer product bound replace
the threshold by its floor plus $1/2$ and round the individual
logs on a sufficiently fine inverse-polynomial mesh before
Fourier expansion, as in [the product cutoff argument](SHORT_LINES.md#31-separation-of-the-cutoffs).
This avoids introducing a large imaginary power on $k$.

Use the original Vaughan split at $R^{1/4}$. Both factor
coefficients can now be taken independent of $m$ within each
separated term. There is no arbitrary $m,c$ phase in this use.
For the free factor keep the interval restriction directly,
before the product separation, and use the earlier bound
$K^2/H+K^{3/2}H^{1/2}/R^{3/4}$. Its exponents have strict
margins since $2\delta<1/8$ and $\xi$ is small.

For the bilinear pieces take $A$ shorter, so
$r_0/4+o(1)\le a\le r_0/2+o(1)$. We can use
$$
 h_0\le5/9+2\cdot10^{-7},\quad
 r_0\ge1/2-2\cdot10^{-8},\quad k_0\le1/18+2\cdot10^{-7}.
$$
The two exponents in (15) are
$h_0-r_0+j k_0-(j-1)a$ and $2j k_0+a-r_0$ up to $o(1)$.

* For $a\ge1/6+2\cdot10^{-6}$ both are strictly negative
  with $j=2$. Use $a\le r_0/2+o(1)$ in the second term.
* For $a\le1/6-2\cdot10^{-6}$ both are strictly negative
  with $j=3$. Use $a\ge r_0/4+o(1)$ in the first term.
* In the intervening interval the fourth moment still suffices
  if $h_0\le5/9-10^{-4}$ or $k_0\le1/18-10^{-4}$.
  Otherwise we are in the third box of (2). Apply (14)
  with $j=3$, using $6k_0+a-r_0\le4\cdot10^{-6}$.

Choose the smoothing and divisor losses small enough compared
with the fixed margins throughout. This proves for some
$\sigma>0$
$$
 \boxed{\quad \sum_p |S_p(D\le X^{1+1/18+10^{-7}},g)|
                      \ll X^{1-\sigma} .\quad}                 \tag{17}
$$
The same argument permits any smaller upper step cutoff.
The [original transfer](SHORT_LINES.md#21-transfer-including-the-edge)
still costs an arbitrarily large fixed logarithmic saving.
It leaves a signed tail with $st<X^{1-1/18-10^{-7}}$.
No smallness claim for that full tail follows from (17).

## 6. Checks and what to try next

The [counter](checks/lift_variance.py) uses $q=1080p$,
$A=\lfloor\sqrt q\rfloor$, $K=\lfloor q^{1/8}\rfloor$,
$d\in(A,2A]$ and $k\in(K,2K]$. It takes all unit denominators
and then only the prime unit denominators, with weights one.
These are finite moment examples, with $\ell=1$. The
prime-count theorem also involves growing $\ell$.

The [archive](checks/lift_variance.csv) records the proportion
of the full fourth moment at zero and the proportion on all
multiples of $p$ including zero. The last column below is the
left side of (1) divided by $q^{3/2}$.

| $p$ | Denominators | Zero share | Removed share | Normalized variance |
| ---: | --- | ---: | ---: | ---: |
| 61 | units | 0.33890 | 0.40412 | 0.00864 |
| 61 | primes | 0.17786 | 0.21715 | 0.00346 |
| 257 | units | 0.34252 | 0.40615 | 0.00432 |
| 257 | primes | 0.14532 | 0.17406 | 0.00133 |
| 509 | units | 0.44829 | 0.49899 | 0.00470 |
| 509 | primes | 0.19039 | 0.21311 | 0.00130 |

For $p=509$, removing zero already accounts for most of the
deletion in (1). At these sizes $K$ only reaches five. The
calculation illustrates the identity and cannot resolve a
power as small as the saving in (2).

[Tests](checks/test_lift_variance.py) independently enumerate
ordered pairs and their lifts, check the divisor switch with
exact fractions and sharp endpoints, including full prime-power
removal, and compare the switched expression with direct fourth
and sixth moments on small boxes.

[MixedLiftVariance.lean](BitstringSieve/MixedLiftVariance.lean)
checks the complex variance identity on a fiber, the deletion
of zero, the coprime divisor switch, the nonzero progression
condition, the common-prime implication and exponent bounds.
The analytic estimates and the assembly of the argument are
outside Lean.

From the Lean directory run

```text
python -B checks/lift_variance.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

### The main loss

In (12) the loss $Z^{50}$ comes from separating crude residue
classes and small rectangles. The exceptional set is then
estimated by a weak tail $Z^{-1/80}$. Together these force
a small gain. The next question is whether one can sum the
local coprimality conditions **with their densities** before
applying the geometric estimate, while keeping the complementary
frequency nonzero. Any such refinement must still handle both
$A\asymp R^{1/4}$ and $A\asymp R^{1/2}$ and preserve the
separation in Section 4.

The [local density study](LOCAL_DENSITIES.md) resolves this
loss. It keeps the full prime powers, uses a translated product
interval for the smooth weight and applies a fourth moment
inside the switched sixth moment. The resulting comparable
exponents are $7/13$ and $6/11$ with different placements of
the absolute value. The uniform range reaches every fixed
$\delta<1/14$.
