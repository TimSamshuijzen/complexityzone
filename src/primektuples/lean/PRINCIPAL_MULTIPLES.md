# Removing the remaining principal character

The principal term in [the sum over denominators, equation (1)](CROSS_MODULI.md#1-statement)
satisfies $\mathcal P(F_1)=o(1)$. In fact it saves every fixed
power of $\log X$, even with absolute values around the two
Ramanujan sums. Consequently

$$
 \boxed{\Delta(G_H)=\mathcal B+o(1).} \tag{1}
$$

Here $\mathcal B$ is the sum in [equation (15) of the relative phase calculation](RELATIVE_PHASE.md#5-a-single-remaining-sum)
with only the **both large** row. Keep $X^{.465}<d\le 2\sqrt X$,
$k_F>dX^{-.057}$, $k_T>dX^{-.02}$ and tests (13)–(14) there
with $\epsilon=.001$. This includes the option to apply any
fixed finite list of the tests in (14).

There is an obstruction to cancellation in the proposed variable.
On the relevant multiples the second Ramanujan sum supplies
another copy of the Möbius sign. The gain comes instead from
summing progression discrepancies over the base moduli, using
the three independent factors $sr,\ell,ab$. This works for
**all** the left boxes, including $s=1$, and keeps the original
$pqjf$ with its exact $f$ interval. Section 4
uses the extra range to isolate the simultaneous conditions
$pq\mid n+2$ and $jf\mid n+2$. The signed upper bound $.094$
on $\mathcal B$ remains open.

## 1. What happens to the signs

Use $Q=\sqrt X$, $L=\log X$, $e(y)=\exp(2\pi i y)$ and the
[original products and coefficients](JOINT_SPECTRUM.md#1-statements-and-conventions).
Write $h$ for the odd base modulus called $l$ in
[Section 5](CROSS_MODULI.md#5-what-remains), to distinguish it
from the prime $\ell$. Fix $B_0,C_1>0$. Put

$$
 \mathcal D=[Q/L^{B_0},2Q]\cap\mathbb N,\qquad
 V_h=\{v\ge1:hv\in\mathcal D\}.
$$

For $Q/L^{C_1}<h\le 2Q$ we have $v\le 2L^{C_1}$.
Every $t=pqjf$ has all prime factors at least $X^{.205}$.
Hence $(t,v)=1$ for large $X$, even when $(t,h)>1$.

For $c_d(t)=\sum_{a'\in U_d}e(a't/d)$, reducing all fractions
to lowest terms gives $\sum_{e\mid d}c_e(t)=d\mathbf1_{d\mid t}$.
Möbius inversion gives

$$
 c_d(t)=\sum_{e\mid(d,t)}e\,\mu(d/e).
$$

Since $(hv,t)=(h,t)$, if $(h,v)=1$ we can factor $\mu(v)$
out of every summand for $c_{hv}(t)$. If a prime divides both
$h$ and $v$, it cannot divide $e$. Its square divides $hv/e$,
so every summand vanishes. Thus

$$
 c_{hv}(t)=
 \begin{cases}
  \mu(v)c_h(t)&(h,v)=1,\\
  0&(h,v)>1 .
 \end{cases}
$$

Write $R_d(T;\beta)=\sum_t b_t e(t\beta)c_d(t)$ with the original
right coefficients $b_t$. In the exact weight of Section 5 this gives

$$
 \begin{aligned}
 K_h(\beta)
 &=h\sum_{v\in V_h}
 \frac{\mu(v)}{\varphi(hv)}W(hv/Q,X\beta)
                   \overline{R_{hv}(T;\beta)}\\
 &=\frac{h}{\varphi(h)}\overline{R_h(T;\beta)}
   \sum_{\substack{v\in V_h,\ (h,v)=1\\v\ {\rm squarefree}}}
      \frac{W(hv/Q,X\beta)}{\varphi(v)} .
 \end{aligned} \tag{2}
$$

In particular the multiplier is $\mu(v)^2$ on coprime pairs.
There can still be oscillation in $W$. We will allow its absolute
value separately at every multiple.

## 2. Distribution of the left product

Let $a_F$ count $n=ab\ell sr$ with the multiplicities of $F_1$,
or of the full $F$. For odd $h$ put

$$
 E_h(\beta)=\sum_n a_F(n)e(n\beta)
 \left(\mathbf1_{n\equiv-2\bmod h}
          -\frac{\mathbf1_{(n,h)=1}}{\varphi(h)}\right).
$$

**Claim.** For any fixed $A,C>0$ and $1/2<u<.58525$,

$$
 \boxed{\sup_{|X\beta|\le L^C}
 \sum_{\substack{Q/L^C<h\le X^u\\h\ {\rm odd}}}
      |E_h(\beta)|\ll_{A,C,u} X L^{-A}.} \tag{3}
$$

For example $u=.585$ covers every modulus required in (2).
The lower limit and the frequency width may use different fixed
powers of $L$, by increasing $C$. The supremum is outside
the sum.

### The input from arithmetic progressions

Use James Maynard, *Primes in arithmetic progressions to large
moduli I. Fixed residue classes*,
[Proposition 8.3, pp. 17–18](https://arxiv.org/pdf/2006.06572#page=17).
Here is the bounded-coefficient specialization with $J$ denoting
his length $L$ and $D$ denoting his modulus scale $Q$. The third
sequence is denoted by $\rho_m$ throughout, resolving the change
of letter for it in the displayed definition of the discrepancy.

Take three independent sequences $\eta_k,\gamma_\ell,\rho_m$
bounded by 1, on dyadic intervals of scales $K,J,M$, respectively.
Require $KJM\asymp X$, $\min(K,J,M)>X^\varepsilon$, the
[Siegel–Walfisz condition (6.1)](https://arxiv.org/pdf/2006.06572#page=12)
for $\eta$, and all prime factors in the supports of $\eta,\gamma$
above $z_0=X^{1/(\log\log X)^3}$. For a fixed saving $H>0$ require

$$
 \begin{gathered}
 Q/L^H<D<X^{7/10-\varepsilon},\qquad
 DX^\varepsilon<KJ,\qquad DK<X^{1-2\varepsilon},\\
 KJ D^{1/7}<X^{153/224-10\varepsilon},\qquad
 KJ^4 D<X^{57/32-10\varepsilon}.
 \end{gathered} \tag{4}
$$

Then for a fixed nonzero residue $a_0$,

$$
 \sum_{\substack{h\sim D\\(h,a_0)=1}}
 \left|\sum_{k,\ell,m}\eta_k\gamma_\ell\rho_m
 \left(\mathbf1_{k\ell m\equiv a_0\bmod h}
       -\frac{\mathbf1_{(k\ell m,h)=1}}{\varphi(h)}\right)\right|
 \ll_H XL^{-H}. \tag{5}
$$

We take $a_0=-2$. The proposition states $a_0\ne0$. To clarify
the positive-residue convention in the paper's notation, in the
[proof on pp. 85–86](https://arxiv.org/pdf/2006.06572#page=85)
the sign change in the phases is absorbed by reversing the
nonzero Fourier index in the symmetric range. The bounds on the
index weights are unchanged. Divisors and size bounds involving
the fixed residue use $|a_0|$ and coprimality is unchanged.

### Checking the actual coefficients

Work in one of the [retained dyadic boxes](FORCED_PRIME.md#2-a-frequency-reduction-for-the-full-count).
If necessary split the $s$ interval at the two endpoints defining
$F_1$. Set

$$
 (k,\ell,m)=(sr,\ell,ab).
$$

Split $k,m$ into a bounded number of dyadic intervals each.
This preserves independence of the three groups. Let $\eta_k$
count the allowed representations as $sr$, let $\gamma_\ell$
indicate the prime interval, and let $\rho_m$ count the allowed
representations as $ab$. Within this box, $\eta_k\le1$ because
$s=1$ or $s<r$ with both prime. Likewise $a<b$ gives $\rho_m\le1$.
It does not matter that $r$ can equal $a$ or $b$. We still sum
over each ordered choice of the three groups. Every prime factor
of $k$ or $\ell$ exceeds $X^{11/150}>z_0$ eventually.

We verify (6.1) even with an arbitrary extra upper cutoff on $k$.
For $(c,q)=1$, $d_0,q\ge1$ and any $G>1$ we need

$$
 \left|\sum_{\substack{k\equiv c\bmod q\\(k,d_0)=1}}\eta_k
  -\frac1{\varphi(q)}\sum_{(k,d_0q)=1}\eta_k\right|
 \ll_G K\,\tau(d_0)(\log K)^{-G}. \tag{6}
$$

For $q>L^{2G+4}$ the trivial bound $O(K/q+1+K/\varphi(q))$
suffices since $\varphi(q)\gg\sqrt q$. Otherwise fix $s$ with
$(s,d_0 q)=1$. All other $s$ give zero on both sides. The prime
$r$ ranges over a subinterval at scale $R\gg X^{.2}$, since
both the dyadic constraints and the extra cutoff give intervals
when $s$ is fixed. The required class is $c\bar s\bmod q$.
The prime Siegel–Walfisz theorem applied at its two endpoints
gives error $O_G(RL^{-G-2})$ before deleting primes dividing
$d_0$. Their deletion costs $O(\tau(d_0))$ per $s$. There are
$O(K/R)$ choices of $s$, also for the singleton $s=1$.
This proves (6) uniformly. Extra upper cutoffs on $\ell,m$
preserve every other coefficient hypothesis.

### The length inequalities

The retained boxes meet a fixed product interval comparable to
$X$. Consequently $KJM\asymp X$. Write $A_1,A_2,E$ for the
length exponents of $a,b,\ell$, ignoring bounded factors. Then

$$
 .201\le A_1\le.202,\qquad .203\le A_2\le.204,\qquad
 .1929\le E\le.2.
$$

The exponents of $M,K,J$ are $A_1+A_2,1-A_1-A_2-E,E$.
In particular $K$ has exponent in $[.394,.4031]$ whether or
not $s=1$. The crucial upper bound is
$KJ^4\ll X^{.596+3(.2)}=X^{1.196}$.

For $D\le X^u$, here are the margins for (4) before inserting
$\varepsilon$, evaluated at $u=.585$.

| Quantity | Worst exponent | Required comparison |
|---|---:|---:|
| $KJ$ | at least $.594$ | $>.585$ |
| $DK$ | at most $.9881$ | $<1$ |
| $KJD^{1/7}$ | at most $.596+.585/7$ | $<153/224$ |
| $KJ^4 D$ | at most $1.781$ | $<57/32=1.78125$ |

In general take $0<\varepsilon\le10^{-5}$ sufficiently small
that $u+10\varepsilon<.58525$. All inequalities are strict with
room for the bounded factors. The last line determines the
endpoint $.58525=57/32-1.196$ for this argument. The dyadic
blocks meeting (3) can start at $D\ge Q/(2L^C)$, so take
$H>C+1$ to meet the lower bound in (4).

### Inserting the additive phase

Estimate (5) holds uniformly for each rectangular partial sum,
by (6) and the upper cutoffs just discussed. Apply partial
summation in all three variables with $g(k,\ell,m)=e(\beta k\ell m)$.
For each subset of the variables, its mixed derivative taken
once in each selected variable, multiplied by the product of
their interval lengths, is $O((1+X|\beta|)^3)$. This follows
by scaling the three intervals to bounded size and using
$KJM\asymp X$. In each of the eight terms of partial summation,
sum the absolute values over $h$ *inside* the integral, where
all upper cutoffs are common to the moduli. Thus (5) costs at
most $O((1+X|\beta|)^3)$ extra. No estimate for a sum of
separate maxima over cutoffs is needed.

There are $O(L^5)$ original boxes and $O(L)$ modulus blocks.
Taking $H>A+4C+10$ absorbs all these losses and proves (3).

## 3. From discrepancies to the principal term

We first apply (3) directly to the expression in Section 5.
For $d\le2Q$ and all $\beta$ we have

$$
 |R_d(T;\beta)|\ll X. \tag{7}
$$

Indeed $|c_d(t)|\le(d,t)$ by the prime power formula and
multiplicativity. Bound the gcd by $\sum_{g\mid d,\ g\mid t}g$.
Only $O(1)$ divisors $g$ can occur because their prime factors
exceed or equal $X^{.205}$ and $d\le2Q$. Each occurs for
$O(X/g)$ integers $t$ of bounded multiplicity.

In (2), even summing absolute values over $v$ gives a bound
$O_{C_1}(X(\log L)^2)$ by (7), boundedness of $W$ and
$hv/\varphi(hv)\ll\log L$ for $hv\in\mathcal D$. Indeed
$h/\varphi(hv)\ll(\log L)/v$ and $v\le2L^{C_1}$.
Taking $C\ge\max(C_1,B_0+2)$ in (3) proves that the displayed
integral of Section 5 is $O_A(L^{-A})$ after normalization for
every $A>0$. The integration length is $2L^{B_0+2}/X$ and
$\lambda/C_Q\asymp L^2/X$, so it suffices to ask for a
saving greater than $A+B_0+6$ in (3). This already proves (1)
using the $o(1)$ remainder there.

### An absolute estimate for the entire projection

We can strengthen the result to

$$
 \boxed{\frac{\lambda}{|C_Q|}
 \sum_{d\in\mathcal D}\frac1{\varphi(d)}
 \int_{\mathbb R}|W(d/Q,X\beta)|
  |C_d(F_1,-2;\beta)|\,|R_d(T;\beta)|\,d\beta
 \ll_{A,B_0} L^{-A}.} \tag{8}
$$

This also holds for $F$ in place of $F_1$.
To see it, first combine (3) with the small-modulus estimate
in [Section 4 of the previous note](CROSS_MODULI.md#4-inserting-the-progression-estimate-into-the-mixed-terms).
For any fixed $N>0$ this gives

$$
 \sup_{|X\beta|\le L^{B_0+2}}
 \sum_{\substack{h\le 2Q\\h\ {\rm odd}}}|E_h(\beta)|
 \ll_{N,B_0} XL^{-N}. \tag{9}
$$

Here is the order of choices. For $h\sim D'\le Q/L^{C_1}$
split off the prime $r$ from the other factors, at scales
$M',N'$ with $M'N'\asymp X$. Both are at least fixed powers
of $X$. Expanding in nonprincipal characters, conductors
$k\le L^{B'}$ give arbitrary logarithmic saving by Siegel–Walfisz
on $r$, removing at most $O(L)$ prime divisors of $h$.
There are at most $O(L^{2B'})$ such characters per modulus
and the normalization is $1/\varphi(h)$. For larger conductors,
fix $v=h/k$, restricting both coefficients to inputs coprime
to $v$. Cauchy–Schwarz and the multiplicative large sieve on
the two primitive character sums bound this part by

$$
 \frac{L^{O(1)}\sqrt X}{D'}
 \sum_{v\ll D'/L^{B'}}
 \sqrt{(M'+(D'/v)^2)(N'+(D'/v)^2)}
 \ll XL^{O(1)}
 \left(L^{-B'}+(M')^{-1/2}+(N')^{-1/2}+D'/Q\right).
$$

The logarithmic losses here include all boxes, dyadic blocks
and two partial summations, independently of $B',C_1$.
Choose $B',C_1$ sufficiently large in terms of $N,B_0$,
then the prime saving for the small conductors. Finally apply
(3) above $Q/L^{C_1}$, with $C\ge\max(C_1,B_0+2)$.

For the central frequencies expand the left Ramanujan sum
by divisors, using oddness of the product $n$,

$$
 C_d(F_1,-2;\beta)=\sum_{\substack{h\mid d\\h\ {\rm odd}}}
 \mu(d/h)h\left(E_h(\beta)+
 \frac1{\varphi(h)}\sum_{(n,h)=1} a_F(n)e(n\beta)\right).
$$

After summing absolute values with weight $1/\varphi(d)$
the discrepancies in this expression cost $O(XL^{2-N})$ by
(9), since $h\sum_{v\le2Q/h}1/\varphi(hv)\ll L^2$.

For the means, removing $(n,h)=1$ costs
$O(X^{1-11/150+o(1)})$ per $d$, including the weights inside
the divisor sum. Indeed every prime dividing $n$ exceeds
$X^{11/150}$, only boundedly many such primes divide $d$,
the multiplicity is bounded, and $\tau(d)=X^{o(1)}$.
The remaining coefficient of $\sum_n a_F(n)e(n\beta)$ is

$$
 \sum_{\substack{h\mid d\\h\ {\rm odd}}}
         \mu(d/h)h/\varphi(h).
$$

It is multiplicative, with values $-1$ at 2, $1/(p-1)$ at
odd primes $p$, and zero on higher prime powers. Consequently
the means together cost at most

$$
 X^{1-11/150+o(1)}\sum_{d\in\mathcal D}\frac1{\varphi(d)}
  +O\left(X\sum_{d\in\mathcal D}\frac1{\varphi(d)^2}\right)
 \ll X^{1-11/150+o(1)}+X L^{B_0+2}/Q .
$$

This step keeps the divisor signs *within the comparison term*
until after the sum over $h\mid d$. Together with (7) and the
integration length above, choosing $N>A+B_0+7$ proves (8)
on the central frequencies.

For the tail use [the weight bound (8) and spacing argument](RELATIVE_PHASE.md#2-a-complete-numerator-sum-for-the-original-count).
On $d\sim D$, split $D Q|\beta|$ into dyadic bands of size $U$.
Outside $|X\beta|\le L^{B_0+2}$ these have $U\gg L^2$.
The weight is $O_J(U^{-J})$ for every $J$. By Cauchy–Schwarz,

$$
 \frac{|C_d(F_1,-2;\beta)R_d(T;\beta)|}{\varphi(d)}
 \le
 \left(\sum_{a'\in U_d}|F_1(a'/d+\beta)|^2\right)^{1/2}
 \left(\sum_{a'\in U_d}|T(a'/d+\beta)|^2\right)^{1/2}.
$$

The translated intervals have overlap $O(1+U)$ by reduced
fraction spacing and $D\le2Q$. Another Cauchy–Schwarz inequality,
now over $d,\beta$, and Plancherel bound the unweighted integral
summed over the block by $O((1+U)X)$. Sum the weighted bands
and the $O(L)$ denominator blocks, taking $J$ sufficiently large.
This proves (8) and completes the removal of the principal term.

## 4. A consequence for the exact four primes

There is a use for the extra range in (3). For the prescribed
$t=pqjf$, **every product of two positions** has exponent
between $.435$ and $.575$ up to bounded factors. In particular
$jf\asymp X/(pq)$ can be larger than $\sqrt X$. We can control
both $pq\mid n+2$ and $jf\mid n+2$ separately, averaged with
arbitrary bounded weights on the chosen pair. This gives another
expression for the remaining $\mathcal B$.

### A reference weight

Use the full coefficients $a_F(n)$ from $F$. From now on restrict $n+2$ to
the integer interval
$I=[.5X,.6(1.01)^3X)\cap\mathbb N$, which contains every
product in the original sample. Put

$$
 c_X=\frac1{|I|}\sum_{n+2\in I} a_F(n),\qquad
 Z=\prod_{p'\le \sqrt{\log L}}p',\qquad
 g_X(n)=c_X\frac Z{\varphi(Z)}\mathbf1_{(n,Z)=1},\qquad
 D_X(n)=a_F(n)-g_X(n),
$$

where the product is over primes. Thus $Z\le L$ eventually.
We will use two facts,

$$
 \lambda\sum_{t\in\mathcal T}g_X(t-2)=M_H+o(1), \tag{10}
$$

$$
 \sum_{\substack{h\le X^{.585}\\
   p'\mid h\Rightarrow p'\ge X^{.205}}}
 \left|\sum_{\substack{n+2\in I\\h\mid n+2}}D_X(n)\right|
 \ll_A XL^{-A}\qquad(A>0). \tag{11}
$$

The restriction in (11) concerns prime divisors and includes
$h=1$. The small primes in $Z$ are important for (10). A
constant weight would miss the singular series at shift two.

For (10), write $B_X=\sum_{a,b}1/((a-1)(b-1))$ from the
[original normalization](FORCED_PRIME.md#1-the-count-and-its-comparison-mean).
Then $B_X\asymp1$ and

$$
 Lc_X=B_X\mathcal M+o(1).
$$

Indeed $I-2$ lies inside $[.45X,.65X]$ for large $X$, so all
boxes needed on this interval are present. Fix $a,b,\ell,s$.
The prime $r$ runs over $(I-2)/(ab\ell s)$, with exponent
in $[.2001,.4031]$ up to $O(1/L)$. The prime number theorem
gives its count, uniformly, as

$$
 (1+o(1))\frac{|I|}{ab\ell s\,L(1-\log_X(ab\ell s))}.
$$

Summing the reciprocal prime weights gives exactly the
integral for $\mathcal M$ in (1) of the cited calculation,
with $s=1$ contributing its separate term. Replacing $ab$ by
$(a-1)(b-1)$ in the reciprocal weights costs $o(1)$ in $Lc_X$.

Next fix $p,q,j$ in a mesh cell. Siegel–Walfisz in the original
interval for the prime at the fourth position distributes
$t=pqjf$ among the units modulo $Z$ with arbitrary logarithmic
saving. The other three primes are units and the interval has
length comparable to its scale, a fixed positive power of $X$.
At each odd $p'\mid Z$ exactly one of the $p'-1$ unit classes
is forbidden by $t\equiv2\bmod p'$, and at 2 none is forbidden.
Multiplying the surviving fraction by $Z/\varphi(Z)$ gives

$$
 2\prod_{\substack{p'\mid Z\\p'>2}}(1-(p'-1)^{-2})
       =\mathfrak S+o(1).
$$

Now $\lambda=L/(\mathfrak S|\mathcal T|B_X)$ and
$M_H=\mathcal M+o(1)$, proving (10).

For (11), we may restrict (3) and (9) at $\beta=0$ to
$n+2\in I$. Here are details for the sharp endpoints. Replace
the indicator by a smooth cutoff with transition widths
$X/L^B$, where $B>A+5$. The scaled derivatives through order
three cost $O(L^{3B})$, absorbed by choosing the logarithmic
savings in the partial summations larger. For each boundary
strip the difference costs
$O(X/(hL^B)+1+X/(\varphi(h)L^B))$ per modulus by bounded
multiplicity. Summing through $X^{.585}$ gives the required
saving. The two ranges overlap since (9) runs to $2Q$.

For $h$ in (11), the coprime comparison for this interval
equals
$c_X|I|/h+O(X^{1-.205}/h)$ since only boundedly many primes
divide $h$ and $h/\varphi(h)=1+O(X^{-.205})$. On the other
hand $(h,Z)=1$, so by the Chinese remainder theorem the sum
of $g_X$ in the progression equals
$c_X|I|/h+O(c_X Z)$. Both error sums save a power of $X$.
This proves (11).

### The simultaneous conditions

For a mesh cell $i$ let $U_i$ be the set of its products $pq$
and $V_i$ the set of its products $jf$, with the exact fourth
interval for this cell. Define

$$
 A_i(t)=\sum_{u\in U_i} \mathbf1_{u\mid t},\qquad
 B_i(t)=\sum_{v\in V_i} \mathbf1_{v\mid t},\qquad
 \alpha_i=\sum_{u\in U_i}1/u,\qquad
 \delta_i=\sum_{v\in V_i}1/v .
$$

For $t\in I$, $\sum_i A_i(t)B_i(t)=\mathbf1_{t\in\mathcal T}$
exactly. Indeed the four prime intervals are disjoint, so
$u\mid t,v\mid t$ imply $uv\mid t$. Both $uv$ and $t$ belong
to $I$, whose endpoint ratio is less than two. Thus $uv=t$
and the representation is unique. By (1), (10) and (11),

$$
 \boxed{\mathcal B=
 \lambda\sum_{n+2\in I}D_X(n)
 \sum_i (A_i(n+2)-\alpha_i)(B_i(n+2)-\delta_i)+o(1).} \tag{12}
$$

Indeed (10) allows subtraction of $g_X$ on the exact sample.
After expanding the centered product, each of the three extra
terms is negligible by (11), applied separately to the two
sets of moduli and to $h=1$. There are $O(L^3)$ cells and the
centering constants are bounded by reciprocal sums on intervals
of bounded ratio. Thus arbitrary logarithmic savings suffice
even after normalization. The same proof allows either of the
other two partitions of the four positions into pairs.

This identifies the remaining issue as a difference between two
counts of **simultaneous** divisibility, with both individual
counts already controlled. Applying (11) to $uv$ itself would
require moduli of size $X$.

The [subsequent study of the three pairings](THREE_PAIRINGS.md)
uses intersections from different pairings to leave one prime
free. It bounds a family with simultaneous congruences and
shows why the six separate estimates alone cannot control (12).

## 5. Scope and verification

In (1) the only remaining estimate needed for the signed target
is $\limsup\operatorname{Re}\mathcal B\le .094$. At a prime denominator even two
nonprincipal characters of full conductor can pass the relative
tests. The distribution result (3) controls a **fixed** residue.
The two-character pairing still depends on both products, so
(3) does not give that last inequality.

[PrincipalMultiples.lean](BitstringSieve/PrincipalMultiples.lean)
proves 15 finite results. These include the Möbius inversion
from the complete-sum identity, the exact kernel (2), the
shifted decomposition, all exponent inequalities in (4) and
the finite transfer of an absolute discrepancy bound to the
weighted sum. The analytic input (5), the prime and large
sieve estimates, partial summation and the limiting argument
are mathematical proofs or cited results here, outside Lean.

[The arithmetic checks](checks/test_principal_multiples.py)
compare the shifted sums computed directly over reduced
numerators with the regrouped sums over odd divisors at three
frequencies. They cover 459 weighted multiples, including 36
cases with $(h,v)>1$, and test the eight exponent corners
in exact rational arithmetic. A separate check verifies the
simultaneous-divisibility identity and the centering expansion
for all three pairings on 12,321 integers.
