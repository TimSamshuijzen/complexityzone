# Two distinguished prime factors at a fixed gap

The [previous reduction](SHORT_LINES.md#61-two-distinguished-prime-factors-near-the-boundary)
left the correlation
$$
     cet-pavs=h,\qquad v,e\ \text{prime},\qquad h=\pm2.
$$
Write $\ell=av$, $m=p\ell$, $r=ce$, $x=ms$ and $n=\ell s$.
The two prime factors are on opposite sides of the gap.
For each fixed $p,\ell,c$ we sum over the prime $e$ and the
two remaining integers $s,t$.

**The main gain is the order of summation.** We can take
absolute values separately for each $p,\ell,c$. In particular,
on these ranges the cancellation for the centered test does
not need opposite Möbius signs, different choices of $v$, or
different rows to offset one another. Moduli must still be
averaged to bound the sum of those absolute values.

* For $m\asymp r\asymp X^\beta$ the estimate works for every
  fixed $1/2<\beta<8/15$, passing the previous $14/27$ bound.
* For unequal sizes it extends the uniform removal in the
  [short-line theorem](SHORT_LINES.md#1-statement) to
  $p\ell r\le X^{1+\delta}$ for every fixed $0<\delta<1/18$.
* Keeping the zero frequency gives a count with prescribed
  classes of both distinguished primes. Section 2 gives an
  explicit example of order $X/(\log X)^3$.

The proof uses the additive energy of **rational** fractions
$k/d$. Averaging the corresponding modular equalities costs
little for every tuple which fails to be an equality in
$\mathbb Q$. This allows the short Fourier frequency $k$ to
participate in the cancellation. The proof below does not
require the trilinear preprint used in the previous refinement.

## 1. A prime count with absolute errors

Use $M=1080$, $L=\log X$, and $h=2$ or $-2$ separately.
Write $m\sim H$ for $H<m\le 2H$. For each positive integer
$m\sim H$ and $1\le c\le R^{3/4}$ with $(c,Mm)=1$, let
$I\subseteq(0,X]$ and $J\subseteq(R/c,2R/c]$ be intervals.
Use length $|I|$ in the real variable $x$. For $u,w\bmod M$,
$w$ a unit, let
$$
\begin{aligned}
 N_{m,c}(I,J,u,w)
  &=\sum_{\substack{e\in J\ {\rm prime},\ e\equiv w\bmod M\\
                    (e,Mm)=1}}
      \#\{s\in\mathbb Z: ms\in I,\ s\equiv u\bmod M,\
                                     ce\mid ms+h\},\\
 B_{m,c}(I,J,w)
  &=\frac{|I|}{Mmc}
        \sum_{\substack{e\in J\ {\rm prime},\ e\equiv w\bmod M\\
                        (e,Mm)=1}}\frac1e .
\end{aligned}
$$
There is no unit restriction on $u$. The mean is the same for
every $u$, since the two congruences on $s$ give a progression
of step $Mce$.

**Theorem.** For some $\sigma>0$ the following holds in either
of the two ranges below, with the exponent allowed to depend
on the fixed margins.
$$
 \boxed{\quad
 \sum_{m\sim H}\ \sum_{\substack{c\le R^{3/4}\\(c,Mm)=1}}
 \sup_{I,J,u,w}|N_{m,c}(I,J,u,w)-B_{m,c}(I,J,w)|
                    \ll X^{1-\sigma} .\quad}                   \tag{1}
$$

1. **Comparable sizes.** $H\asymp R\asymp X^\beta$ for any
   fixed $1/2\le\beta<8/15$.
2. **Uniform range.** Fix $0<\delta<1/18$. For some sufficiently
   small $\xi=\xi(\delta)>0$ take
   $X\ll HR\ll X^{1+\delta}$ and
   $\min(H,R)\ge X^{1/2-\xi}$.

The same estimate holds with $\Lambda(e)$ on all positive
integers in place of the primality indicator, on **both** sides
of the comparison. Here $\Lambda$ denotes the von Mangoldt
function. A fixed power of $L$ in any of these estimates is
absorbed by decreasing $\sigma$. Constants may depend on $M$.

### 1.1 How this controls the correlation

Take the [same rows and cutoffs](SHORT_LINES.md#1-statement)
and a bounded test $g_p(n)$ supported on the allowed classes
$\Omega_p$ with mean zero modulo $M$. A nonzero contribution
requires $(\ell,M)=1$. Then $s\mapsto g_p(\ell s)$ has mean
zero over **all** $s\bmod M$. Thus the $B$ term vanishes
after inserting this test, even separately for each class $w$
of the prime $e$. A bounded factor depending on $w$ is allowed.

For example, in the comparable range with $p\ge X^{0.49}$
and $17/33\le\beta<8/15$, one obtains
$$
\begin{aligned}
 \sum_{p,a,v,c}
 \left|
 \sum_{\substack{cet-pavs=h,\ avs\in I_p\\
                 ce\sim R,\ e\ {\rm prime}}}
 \frac{\log v\log e}{\log(avs)\log(cet)}
               g_p(avs)\,\psi(e)
 \right| \ll X^{1-\sigma'} .                                  \tag{2}
\end{aligned}
$$
Here $m=pav\sim H$, $v$ is prime,
$a\le\max(1,U_p)$, $c\le Y_p$, $(avc,M)=1$, $(m,c)=1$,
$\psi$ is any fixed bounded function modulo $M$, and
$s,t$ are positive integers. One may keep or drop any of the
outer tuples. The condition $(e,Mm)=1$ is automatic on these
solutions for large $X$ since $e>R^{1/4}$ and $(m,ce)\mid h$
with both arguments odd. We have $Y_p\le X^{0.285}<R^{3/4}$.
Separate partial summation in $x$ and $e$ handles the displayed
logs, using the interval suprema in (1). For given $m$ the
number of representations $pav=m$ is $O_\epsilon(X^\epsilon)$.
These losses are absorbed by the power saving. The same proof
applies to the logarithmically weighted sum over prime powers.

In this range $\ell>\max(1,U_p)^2$ and $r>Y_p^2$ by the
[large quotient argument](SHORT_LINES.md#61-two-distinguished-prime-factors-near-the-boundary).
Its inequalities also hold between $0.53$ and $8/15$.
This identifies (2) with the two prime quotients singled out
there, with absolute values before the Möbius weights are put
back. Taking $\psi=\overline{\chi}_{0,2,2}$ tests the shifted
prime against the original character of $avs$.

## 2. A count for three primes and two unrestricted factors

Here is a consequence where both distinguished factors really
are prime and both of their residue classes are prescribed.
Put $P=\sqrt X$, fix $1/2<\beta<8/15$ and take
$$
 \frac P2<p\le\frac{3P}4,\qquad
 4X^{\beta-1/2}<v\le8X^{\beta-1/2},\qquad
 4X^\beta<e\le8X^\beta,\qquad
 \frac{5X}8<pvs\le\frac{7X}8 .
$$
Let $p,v,e$ be primes and $s,t$ positive integers with
$et-pvs=h$. Fix any three unit classes of $p,v,e$ modulo
$M$ and any class of $s$ modulo $M$. The number of ordered
representations is asymptotic to
$$
 \boxed{\quad
 \frac{\log(3/2)(\log 2)^2}
      {2M\varphi(M)^3\,(\beta-1/2)\beta}
             \frac{X}{L^3}.\quad}                              \tag{3}
$$
The same holds if the prescribed class of $s$ is replaced by
a prescribed class of $n=vs$, since $v$ is a fixed unit modulo
$M$. Specifying $s$ and the three prime classes also determines
$t\bmod M$. No second independent condition on $t$ is imposed.

Indeed take $a=c=1$ in (1), split $pv$ into a bounded number
of dyadic boxes and keep just the specified $p,v$. We have
$e>p,v$. The main term is $X/(4M)$ times the product of the
three reciprocal-prime sums in their respective classes.
By the [prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)
and partial summation, a fixed class on $(bX^\nu,dX^\nu]$
contributes $\sim\log(d/b)/(\nu\varphi(M)L)$ for fixed
$0<b<d$ and $\nu>0$. This gives (3). The power error in
(1) is for comparison with the actual reciprocal-prime sums.
Replacing those by their asymptotics is a separate step.

For any fixed $0.9\le\alpha<1$ these intervals lie inside
the retained windows for large $P=p_N$. Indeed $p^2\le9X/16$,
$p>P^\alpha$ eventually, and $pvs$ stays away from both ends
of the product range. The rows have length $\gg P$. Thus
this is an example inside the original trial rule.

In particular the classes of $v,e$ have a product distribution
to leading order. One can restrict to $(vs(pvs+h),M)=1$ as well.
For each fixed pair of classes of $p,v$ this leaves 108 choices
of $s\bmod M$, independent of $e$. Hence the sum of
$\chi(v)\overline{\chi(e)}$ on these allowed solutions is
$o(X/L^3)$ for $\chi=\chi_{0,2,2}$. Even taking absolute values
after fixing $p,v$ works, since the reciprocal-prime sum with
$\overline{\chi(e)}$ is $o(1/L)$. With
$\chi(vs)\overline{\chi(e)}$ the zero frequency already vanishes
in (1), giving a power saving.

These are representation counts. The same $n$ may be counted
with different $v$. Both $s$ and $t$ are large in (3), so
$n$ and $pn+h$ are composite. Nothing in (3) supplies a count
with $n,pn+h$ both prime.

## 3. Completion in the partner variable

We prove (1) first with $\Lambda$. Select the intervals and
residues independently for each $m,c$ and allow a complex phase
of modulus one on each comparison. Uniformity then implies the
sum of suprema, by approaching each supremum arbitrarily closely.
The residue choices cost only a fixed number of partitions.
All divisor functions of bounded order at polynomial-size
arguments, and fixed powers of $L$, cost $O_\epsilon(X^\epsilon)$.

Choose a small fixed $\rho>0$. Smooth the indicator of $I$ in
$x/X$ over width $X^{-\rho}$ by convolution with a smooth
kernel of mass one. Call the result $W_{m,c}$, supported in
$[-1,2]$, with derivatives of order $j$ bounded by $O_j(X^{j\rho})$.
This keeps its integral equal to $|I|/X$. At each endpoint
only $O(X^{1-\rho}/(mc)+1)$ possible $s$ satisfy $c\mid ms+h$,
since $(c,m)=1$. Each gives at most $O_\epsilon(X^\epsilon)$
choices of $e\mid ms+h$. Even in the strips $ms+h\ne0$
since $m>|h|$. The total cost is
$$
          \ll_\epsilon X^\epsilon(X^{1-\rho}+H R^{3/4}).
$$
This saves a power since $H R^{3/4}\ll X^{7\beta/4}$ in the
first range and $\ll X^{1+\delta-(1/2-\xi)/4}$ in the second.
The smoothed sum here allows all integers $s,t$ in the strips.

Write $q=Mm$, $r=ce$, $e_q(y)=\exp(2\pi i y/q)$,
$\mathrm e(y)=\exp(2\pi i y)$, and
$\widehat W(z)=\int W(y)\mathrm e(-zy)\,dy$.
On $rt=ms+h$ the class $s\equiv u\bmod M$ says precisely
$$
                  t\equiv (mu+h)\bar r\bmod q ,
$$
where the bar denotes modular inversion. Poisson summation in
$t$ gives, for fixed $m,c,e$ with $(r,q)=1$,
$$
 \frac X{qr}\sum_{k\in\mathbb Z}
 \widehat W_{m,c}\left(\frac{kX}{qr}\right)
 \mathrm e\left(-\frac{kh}{qr}\right)
 e_M(ku\bar r)\ e_q(hk\bar r).                                  \tag{4}
$$
In $e_M$ the inverse is reduced modulo $M$. The zero term is
exactly $|I|/(M m c e)$. This completion puts the inverse of
the **partner** in a phase with modulus $Mm$.

### 3.1 The coefficients after completion

Drop the zero term and split the rest by sign and dyadic
size $k\asymp K$ with $k$ now positive. Integration by parts
as many times as needed restricts the sum to
$$
                  1\le K\ll X^{2\rho}HR/X                       \tag{5}
$$
up to a negligible error. Singletons such as $k=1$ are included.
The sign can be absorbed in $h$ in the final character.
Split $k,c,e$ into classes modulo $M$ so that the factor $e_M$
is a bounded coefficient depending only on the chosen classes
and $m,c$.

We record the separation of the smooth factors, since allowing
a different phase for every $m,c$ is important. For fixed sign
let $z=(k/K)(H/m)(R/r)$. Multiply
$$
  \widehat W_{m,c}\left(\frac{\pm KXz}{MHR}\right)
       \mathrm e\left(\frac{\mp Khz}{MHR}\right)
$$
by a smooth cutoff equal to one on the possible compact range
of $z$ in $(0,\infty)$. Fourier inversion in $\log z$ represents
the result by powers $z^{i\tau}$ with coefficients bounded by
$O(X^{4\rho}/(1+\tau^2))$ uniformly in $m,c$. This follows
by two integrations by parts since the transform and its
first two derivatives are bounded by moments of $|W_{m,c}|$.
These powers separate into factors in $k,m,c,e$. The factor
$HR/(mr)$ separates as well.

After dividing the discrepancy by $X$, it therefore suffices,
up to $O_\epsilon(X^{4\rho+\epsilon})$ in the bound, to estimate
$$
 \frac1{HR}\sum_{m\sim H}
 \left|\sum_{\substack{c\le R^{3/4},\ e\in J_{m,c}\\
                   e\equiv w\bmod M,\ (ce,q)=1}}
 \alpha_{m,c}\Lambda(e)(ce)^{-1+i\tau}R^{1-i\tau}
        \sum_{k\asymp K} d_k e_q(hk\overline{ce})\right| .      \tag{6}
$$
Here $|\alpha_{m,c}|,|d_k|\le1$ after absorbing absolute
constants. Changing the sign of $\tau$ if needed gives this
convention. It costs an additional factor $1+|\tau|$ to
remove the oscillating weight by partial summation on the
free variable below. To make that loss integrable, one may
instead integrate by parts **three** times, using the bound
$O(X^{6\rho}/(1+|\tau|^3))$. We use $X^{6\rho+\epsilon}$
for the separation cost throughout. The final estimates have
strict margins before choosing $\rho$.

## 4. A moment estimate averaged over the moduli

We give the key estimate before decomposing the prime weight.
Write $A\le B$, $AB\asymp R$ for two dyadic scales with
$$
               R^{1/4}\ll A\ll\sqrt R,\qquad B\ll H .
$$
Here $A,B$ are local factor sizes, unrelated to the log
parameters in the definition of the rows. For $j=2,3$ set
$$
 T_m=\sum_{\substack{y\sim B\\(y,q)=1}} b_{m,y}
        \sum_{\substack{d\sim A\\(d,q)=1}}\sum_{k\asymp K}
                 a_{m,d,k}\,e_q(hk\bar d\bar y).
$$
The coefficients may depend on $m$ and are bounded by one.
For $K\le k\le 2K<A$ we claim
$$
 \boxed{\quad
 \left(\frac{\sum_{m\sim H}|T_m|}{HR}\right)^{2j}
 \ll_\epsilon X^\epsilon
 \left(\frac{H}{B}\left(\frac K A\right)^j+
                              \frac{K^{2j}}B\right).\quad}       \tag{7}
$$
We can enlarge the $k$ interval by a fixed factor with the
corresponding change to $2K<A$. All uses below have a power
margin.

### 4.1 Exact rational equalities, including repetitions

Let $E_j$ count ordered tuples of $2j$ pairs $(k_i,d_i)$ in
the indicated ranges for which
$$
               \sum_{i\le j}\frac{k_i}{d_i}
                   =\sum_{j<i\le 2j}\frac{k_i}{d_i}
                      \quad\text{in }\mathbb Q .
$$
We have
$$
                       E_j\ll_\epsilon X^\epsilon(AK)^j .      \tag{8}
$$
Use [Bloom and Maynard, Theorem 2](https://arxiv.org/pdf/2011.13266#page=2).
For reduced fractions in $[0,1]$ with denominator at most $Q$
and at most $N$ fractions per denominator, their bound for
this energy is $(QN)^j$ times a power of $\log Q$ for fixed $j$.

The original list has repetitions. Group by
$G\le(k,d)<2G$ dyadically, where $(k,d)$ is the gcd.
The reduced denominators are $O(A/G)$, the number of possible
numerators per denominator is $O(K/G)$, and a given reduced
fraction occurs $O(G)$ times in this group. The energy of this group
is at most
$$
       O_\epsilon\left(X^\epsilon G^{2j}
                        ((A/G)(K/G))^j\right)
                 =O_\epsilon(X^\epsilon (AK)^j).
$$
To combine groups take a common denominator of all the
fractions. Each energy is the integral over a unit interval of
the $2j$-th power of the modulus of the exponential sum with
the fractions multiplied by that common denominator. The
triangle inequality in $L^{2j}$ costs only a power of $\log X$
for the union. There is no size loss from the common denominator.
This proves (8).

### 4.2 Modular equalities

Let $J_m$ count the tuples with $(d_i,q)=1$ for which
$$
        h\sum_{i\le j} k_i\bar d_i
               \equiv h\sum_{j<i\le 2j} k_i\bar d_i \pmod q .
$$
For each tuple multiply the rational difference by $h\prod_i d_i$,
obtaining an integer $N$. The exact equalities from (8) may
contribute to every $m$. Otherwise $0<|N|\ll_j K A^{2j-1}$
and the congruence implies $Mm\mid N$. Thus each remaining
tuple occurs for at most $O_\epsilon(X^\epsilon)$ different
$m$. This argument works for composite moduli, including when
$hk$ is a nonunit. Consequently
$$
   \sum_{m\sim H}J_m\ll_\epsilon X^\epsilon
                     \big(H(AK)^j+(AK)^{2j}\big).               \tag{9}
$$

For fixed $m$ apply Hölder in $y$. Its inverse classes have
bounded multiplicity because $B\ll H$. Complete that positive
moment to all classes $z\bmod q$ and expand. Orthogonality
leaves exactly the congruences defining $J_m$, with individual
coefficients of modulus at most one. Hence
$$
                    |T_m|^{2j}\ll B^{2j-1} q J_m .
$$
Apply Hölder once more to sum $|T_m|$ over $m$.
After division by $(HR)^{2j}$, (9) gives
$$
       \ll_\epsilon X^\epsilon
       \frac{H(AK)^j+(AK)^{2j}}{B A^{2j}},
$$
which is (7). No cancellation across the outer moduli has
been used.

## 5. Using the primality of the partner factor

Put $U=\lfloor R^{1/4}\rfloor$. We explain why the estimate
just proved can be used in (6) even when $c=1$ and $e$ is
required to be prime. There are two types of terms.

* A product $ce=dy$ with both factors $\gg R^{1/4}$, and
  separate coefficients bounded by $X^\epsilon$.
* A product $ce=dy$ with $d<U$ and a free factor $y$ of
  size $\gg R^{3/4}$, possibly carrying $\log y$.

If $c\ge U$ use the first type directly with $c,e$, since
$e>R/c\ge R^{1/4}$. For $c<U$ apply the
[Vaughan identity](SINGLE_TWIST.md#33-an-explicit-sum-over-the-factorizations)
to $\Lambda(e)$ at $U$. In Dirichlet convolution notation,
with $\mathbf1$ constant one, it reads
$$
 \Lambda=\mu_{\le U}*\log
 -\mu_{\le U}*\Lambda_{\le U}*\mathbf1+\Lambda_{\le U}
                 +(\mu_{>U}*\mathbf1)*\Lambda_{>U}.
$$
The isolated short term is absent since $e>R/c$. In the first
two convolutions let $d$ be $c$ times the product of the
truncated variables. Then $d\le U^3$ and $y=ce/d\ge R^{1/4}$.
If $d\ge U$ both are long enough for (7). Otherwise $y$ is
free as in the second type. In the last convolution attach $c$
to the first variable. Both factors are again at least $U$.

### 5.1 Separating the two factors

In the first type, the variable carrying $c$ may be a product
$cz$ made up of several terms. Before grouping, the condition
$e\in J_{m,c}$ is an interval condition on the other variable
$y$ with endpoints depending on $m,c,z$, since $e=zy$.
Expand each comparison of integer indices on a cyclic group
of polynomial size exceeding twice the range of the indices.
The geometric series gives a sum of absolute normalized Fourier
coefficients $O(\log X)$. This gives separate coefficients of
$y$ and of $m,c,z$, exactly as for
[the earlier cutoffs](SHORT_LINES.md#31-separation-of-the-cutoffs).
The class of $e\bmod M$ separates by splitting $z,y$ modulo $M$.
The coprimality condition separates on $cz$ and $y$.

Now group $cz$ into one variable. For fixed product there
are $O_\epsilon(X^\epsilon)$ representations, so an arbitrary
phase on $m,c$ causes no problem. On dyadic boxes the power
$(R/(ce))^{1-i\tau}$ also separates at bounded cost.
After interchanging the two factors if necessary, the
shorter one has scale $A$ with $R^{1/4}\ll A\ll R^{1/2}$,
and the longer one has scale $B\ll R^{3/4}\ll H$ in both
ranges of (1). In the uniform range this last inequality uses
$3(1/2+\delta+\xi)/4<1/2-\xi$. The first type is therefore
covered by (7).

### 5.2 The free factor

For the second type keep $m,c$ and the short variables fixed.
Only an interval and possibly a fixed residue class modulo $M$
restrict $y$, in addition to $(y,q)=1$. For any interval of
length at most $Y$, any $(d,q)=1$, and $k\asymp K$, the
unweighted reciprocal sum satisfies
$$
 \left|\sum_y e_q(hk\bar d\bar y)\right|
 \ll_\epsilon X^\epsilon
        \left(\frac YH K+\sqrt{HK}\right).                     \tag{10}
$$
In a full period without the fixed class the sum is a
Ramanujan sum. To include a fixed class, expand its indicator
in additive characters modulo $M$. A nonconstant frequency
adds a linear term with frequency a multiple of $q/M$.
The [Weil bound for Kloosterman sums](https://arxiv.org/pdf/1502.00769#page=1)
alone gives $O_\epsilon(X^\epsilon\sqrt{HK})$ per complete sum.
For the sharper complete-period term in (10), invert $y$
first. Its inverse also lies in one fixed unit class modulo
$M$ when a class was imposed. Expanding **this** restriction
gives Ramanujan sums at frequencies $hk\bar d+jq/M$.
Their gcds with $q$ divide $Mhk$ since $(d,q)=1$, so each
costs $O(K)$ up to a divisor factor.

On the remaining incomplete period use the original $y$
variable. Completing the interval costs $O(\log q)$ by the
geometric series, including a shift of the linear frequency
for a fixed class. The gcd in the Weil bound is at most
$(hk,q)\ll K$. This proves (10).

Partial summation handles $\log y$ and the imaginary power at
cost $O((1+|\tau|)L)$, with $Y\asymp R/d$ in (10).
Sum over $k$, over $d<U$ with at most $X^\epsilon$ multiplicity,
and over $m$. The normalized bound for this type in (6), up to
the already allowed losses, is
$$
                 \ll\frac{K^2}{H}
                       +\frac{K^{3/2} H^{1/2}}{R^{3/4}} .      \tag{11}
$$

## 6. Exponents and transfer back to the original rows

All the exponents below are computed before the
$X^{O(\rho)+\epsilon}$ losses. The inequalities are strict,
so one can take these losses small afterwards.

### 6.1 Comparable sizes

Write $\kappa=2\beta-1$, so $K\ll X^{\kappa+2\rho}$.
Here $\kappa<\beta/8$ is equivalent to $\beta<8/15$.
Use $j=2$ throughout (7). Its two terms are at most constant
multiples of
$$
                X^{2\kappa-\beta/4},\qquad
                X^{4\kappa-\beta/2}.
$$
In (11) the exponents are $2\kappa-\beta$ and
$3\kappa/2-\beta/4$. All four are negative, and $2K<A$
holds with room to spare. This explains the threshold $8/15$.

### 6.2 Unequal sizes

In the second range of (1) use $K\ll X^{\delta+2\rho}$.
To see the strict margins first put $\xi=0$ in the exponent
bounds. Then $H/R\ll X^\delta$ and $R\ge X^{1/2}$.

| Range | Moment | First term in (7) | Second term in (7) |
| --- | ---: | ---: | ---: |
| $A\ge X^{1/6}$ | $4$ | $X^{3\delta-1/6}$ | $X^{4\delta-1/4}$ |
| $A<X^{1/6}$ | $6$ | $X^{4\delta-1/4}$ | $X^{6\delta-1/3}$ |

In the second row $A\gg R^{1/4}$ and $B\gg R/X^{1/6}$.
The two terms in (11) are $O(X^{2\delta-1/2})$ and
$O(X^{2\delta-1/8})$. These exponents are negative for
$\delta<1/18$. Also $2K<A$ for large $X$.
Choose $\xi>0$ small enough to preserve the strict savings,
then $\rho>0$ small enough for (5), the Fourier separation and
the endpoint smoothing. Finally choose $\epsilon$ small enough
relative to $\rho$. The resulting power saving proves the
$\Lambda$ version of (1).

To restrict to primes, higher powers $e$ are at least $R^{1/4}$.
By dyadic counting,
$$
       \sum_{\substack{e=q_0^j>R^{1/4}\\ q_0\ {\rm prime},\
                              j\ge2,\ e\le 2R}}\frac1e
                      \ll L R^{-1/8}.
$$
On the counting side, for each such $e$ count all $x\le X$
with $e\mid x+h$. Each $x$ has $O_\epsilon(X^\epsilon)$ choices
of $m\mid x$ and $c\mid (x+h)/e$. The case $x+h=0$ is absent
since $m>|h|$. This costs $O_\epsilon(X^{1+\epsilon}R^{-1/8})$
including log factors. The same bound on the main term follows
by summing $1/(mc)$ harmonically. Partial summation over the
interval $J$ removes $\log e$. This proves (1).

### 6.3 The whole step range

Return to $D=p\ell r$ and
[the weights and notation of the short-line study](SHORT_LINES.md#1-statement).
For any fixed $0<\delta<1/18$ there is $\sigma'>0$ with
$$
 \boxed{\quad
     \sum_p |S_p(D\le X^{1+\delta},g)|\ll X^{1-\sigma'} .\quad} \tag{12}
$$
Here no restriction $p\ge X^{0.49}$ is needed. The bound also
holds separately on $D\le X$ and on $X<D\le X^{1+\delta}$.

Indeed $D\le X$ is already covered. On the second part we
have $m\gg X^{1/2}/L^{2B}$ and $r\ge X^{0.24}$, with $B$ now
the original log parameter. Thus $m\le X^{1+\delta-0.24}$
and $r\ll X^{1/2+\delta}L^{2B}$. Both divisors are proper by
a power margin in the retained rows. On dyadic boxes with
$R\ge X^{1/2-\xi}$ open the coefficient
$c_{Y_p}(r)=\sum_{ce=r,\ c\le Y_p}\mu(c)\Lambda(e)$.
Since $Y_p\le X^{0.285}\le R^{3/4}$, (1) applies.
The step restriction is an interval on $e$ for each $m,c$.
All the remaining coefficients on $\ell$, including the edge
term at $\ell=1$, are bounded up to reciprocal logarithms in
$x$. As in Section 1.1 partial summation handles those logs.
Every allowed $m=p\ell$ has only $O_\epsilon(X^\epsilon)$
representations. The comparison term disappears by centering
in $s$. This argument uses the $\Lambda$ version directly and
does not require the prime quotient to be unique.

On the other boxes use the
[earlier collision estimate (15)](SHORT_LINES.md#42-smaller-partner-moduli).
Its three terms after squaring and normalization, apart from
arbitrarily small power losses, are bounded by
$$
             X^{2\delta-0.24},\qquad X^{-\xi},\qquad X^{-2\xi},
$$
using $p\le\sqrt X$. The earlier argument separates the cutoffs
and preserves the absolute value in each row. This completes
(12). The stronger individual absolute values of (2) are
asserted only where (1) applies.

Combining (12) with
[the transfer including the edge](SHORT_LINES.md#21-transfer-including-the-edge)
gives for any fixed $J_0>0$, with the log parameter chosen
accordingly,
$$
      \sum_p|T_p(g)-S_p(D>X^{1+\delta},g)|\ll_{J_0} XL^{-J_0}.
$$
In the remaining region $st<X^{1-\delta}$. The further
removal for small $r$ in the previous study is still available
by the same estimate with its lower step cutoff raised.

## 7. Numerical check at $\beta=21/40$

The [counter](checks/distinguished_primes.py) uses the intervals
of Section 2, both signs of the gap and all three primes free
in their indicated ranges. It counts every representation.
Here $21/40=0.525$ is strictly between $14/27$ and $8/15$.
These windows are inside the original trial rule at $\alpha=0.9$
for the listed endpoints, without imposing the asymptotic
row-length and lower-product cutoffs.

Write $B_{pv}=X\sum_e(1/e)/(4pv)$, $B_*=\sum_{p,v}B_{pv}$,
and let $N_{pv}$ count all solutions for the specified $p,v$.
In the last column restrict to the legal solutions with
$(vs(pvs+h),1080)=1$. This has predicted total $B_*/10$.
The two error statistics shown are
$$
 E=\frac1{B_*}\sum_{p,v}|N_{pv}-B_{pv}|,\qquad
 C=\frac{10}{B_*}\sum_{p,v}
       \left|\sum_{\rm legal}\chi(v)\overline{\chi(e)}\right| .
$$
The last magnitude is taken with $v$ fixed. It measures the
conditional bias of $e$ and is insensitive to the single
rotation $\chi(v)$. The pooled version in the archive keeps
that rotation before taking the magnitude.

| $P$ | Sign | Representations | $B_*$ | $E$ | $C$ |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 3163 | $+$ | 2056 | 2081.65 | 0.25434 | 0.77772 |
| 3163 | $-$ | 2139 | 2081.65 | 0.25566 | 0.76013 |
| 9973 | $+$ | 16345 | 16164.71 | 0.14884 | 0.48247 |
| 9973 | $-$ | 16223 | 16164.71 | 0.14340 | 0.49880 |
| 31607 | $+$ | 172832 | 172957.99 | 0.09244 | 0.33089 |
| 31607 | $-$ | 172735 | 172957.99 | 0.08652 | 0.32167 |
| 100003 | $+$ | 771893 | 771617.36 | 0.05965 | 0.21755 |
| 100003 | $-$ | 772400 | 771617.36 | 0.05913 | 0.21362 |
| 200003 | $+$ | 2761425 | 2761311.43 | 0.04387 | 0.15534 |
| 200003 | $-$ | 2761761 | 2761311.43 | 0.04329 | 0.15536 |

At $P=200003$ there are 4257 row primes, only **two** choices
$v=11,13$, and 100924 choices of $e$. The pooled magnitudes
are $0.001743$ and $0.002432$. Replacing $\chi(v)$ in $C$
by $\chi(vs)$ gives $0.156165$ and $0.152599$.
The small number of $v$ values limits the interpretation.
The sum of absolute discrepancies across all 1080 classes of
$s$ separately, divided by $B_*$, still exceeds 1.46 for both
signs. Small aggregate errors do not establish equidistribution
in these finite samples.

The [archive](checks/distinguished_primes.csv) also gives the
error after subtracting the finite prediction for the pair
twist, namely $\chi(v)X\sum_e\overline{\chi(e)}/e$ divided by
$40pv$ in each group. To count the solutions, the counter
sieves $pvs+h$ by primes up to the largest possible cofactor
$t$. Any surviving prime in the required interval is the unique
possible $e$, since $e>P$ and $pvs+h<X$.

[Tests](checks/test_distinguished_primes.py) check the counter
against the inverse progression for individual primes $e$,
the phase and zero term in (4) on Gaussians, the fourth and
sixth moments on small composite and prime moduli, the
exact fraction split using rational arithmetic, and the
row-prime subtraction (13) with complex coefficients.

[MixedDistinguishedPrimes.lean](BitstringSieve/MixedDistinguishedPrimes.lean)
verifies the progression implication, clearing denominators,
the bound on the number of modular collisions in terms of exact
equalities and a divisor bound, the moment inequality, the
normalizations and exponent arithmetic, and removal of the
common mean. The analytic estimates and the assembly of the
theorem are outside Lean.

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/distinguished_primes.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. Where the estimate stops

At $\beta=8/15$ the upper frequency scale is
$K\asymp R^{1/8}$ before smoothing. For $A\asymp R^{1/4}$
the exact-equality term in the fourth moment loses its saving.
The second term of the sixth moment also reaches one there,
since $K^6/B\asymp R^{3/4}/R^{3/4}$. At $A\asymp B\asymp\sqrt R$,
however, $K^4/B$ reaches one. Higher moments worsen this term.
It comes from the nonzero numerators in (9).

In the exact completion used to prove (7) the variable
$z=\bar y$ is a **unit**. The upper bound completes its positive
moment to all $z\bmod Mm$, introducing $z=0$. With inner
coefficients one on units, this residue alone can contribute
order $(AK)^4$ when a positive fraction of $d$ are units.
This gives $K^4/B$ after normalization. Simply improving
the count of rational equalities cannot settle the balanced
case. It does not show that the nonzero frequencies are small.

A more selective fourth moment would keep only units for
$A\asymp B\asymp\sqrt R$, with the actual coefficients from
Section 5. For a prime modulus the omitted zero leads to
a subtraction from the congruence count. For general $Mm$ the
exact kernel is the Ramanujan sum
$$
 \sum_{z\bmod Mm,\ (z,Mm)=1}\mathrm e(zD/(Mm))=c_{Mm}(D)
$$
at the modular difference $D$ of the two pairs of fractions,
including $h$. This requires a signed estimate instead of
the positive divisor count in (9).

### 8.1 A more specific subtraction using the row prime

For $m=p\ell$ put $q=Mm$ as before. In the fourth moment write
$$
 F(z)=\sum_{d,k}a_{m,d,k} e_q(hk\bar d z),\qquad
 F(z)^2=\sum_{b\bmod q}N(b)e_q(bz).
$$
Thus $N(b)$ is the weighted count of ordered pairs with
$h(k_1\bar d_1+k_2\bar d_2)\equiv b\bmod q$. For each
$b_0\bmod q/p$ let $\bar N(b_0)$ be the mean of $N$ over
its $p$ lifts. Then
$$
 \boxed{\quad
   \sum_{\substack{z\bmod q\\p\nmid z}} |F(z)|^4
        =q\sum_{b\bmod q}|N(b)-\bar N(b\bmod q/p)|^2.\quad}      \tag{13}
$$
Indeed Parseval gives $q\sum_b|N(b)|^2$ for the complete
fourth moment. On $z=pz'$ the same calculation at modulus
$q/p$ gives $(q/p)\sum_{b_0}|p\bar N(b_0)|^2$. Subtract
and expand the variance. In (7) the actual $z$ are units,
so (13) is already a valid upper bound. Only the single
divisor $p$ has been used.

This cannot improve (7) for **arbitrary** joint coefficients.
Taking $a_{m,d,k}=e_q(-hk\bar d)$ moves the large value at
zero to the unit $z=1$. The coefficients arising in Section 5
have additional structure. After separation they are products
of a function of $m,d$ and a function of $k$, up to the
separate coefficient on $y$. The joint modulation above is
generally unavailable.

At $H\asymp R$, $A\asymp B\asymp R^{1/2}$ and $K\asymp R^{1/8}$,
a power saving below $R^{3/2}$ in the **mean over the moduli**
of the variance sum on the right of (13) before multiplication
by $q$ would beat the fourth-moment obstruction in this box.
Indeed $(AK)^4/q\asymp R^{3/2}$ there. This is a question
about the distribution of sums of two fractions across the
$p$ lifts of a class modulo $M\ell$. The full tail and the
Hardy–Littlewood problem remain open.

The [next study](LIFT_VARIANCE.md) obtains the requested
variance saving using a complementary divisor and a smooth
numerator weight. It also handles the sixth moment at the
shorter endpoint. The two ranges now include their former
endpoints and extend a small fixed power beyond them.
