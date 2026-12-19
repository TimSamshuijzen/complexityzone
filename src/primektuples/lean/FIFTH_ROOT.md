# Both least primes above the fifth root

Set $L=\log X$, $Z=X^{1/5}$, $T_X=2C_2X/L^2$ and
$\tau_X=\pi_2(X)/T_X$. Use the definitions of
[the simultaneous-factor calculation](SIMULTANEOUS_FACTORS.md),
especially the split in (2). Keep only starts with both least
prime factors above $Z$. In units of $T_X$, $U_>$ sums $1-w_p$
when just one member is active, and $D_>$ sums $w_p+w_q-1$
when both are active. Write $B=U_>-D_>$.

**The proposed $\liminf B\le 1.0535$ remains open.** There is
reason to change the target. A direct estimate in this range gives
$$
 \boxed{1.4266-o(1)\le B+\tau_X\le 2.8093+o(1).}                 \tag{1}
$$
Thus $\liminf B\le 1.426$ would already give infinitely many
twins. Section 5 gives an even more restricted sufficient test
in which every remaining double-composite term involves a
semiprime. Section 6 shows why $1.0535$ looks too low. Under an
additional distribution assumption and the Hardy–Littlewood
upper prediction for twins, it is false.

In units of $T_X$ we obtain the following **unconditional**
lower bounds on simultaneous factorizations $pr-qs=\pm2$
with $p=P^-(pr)$ and $q=P^-(qs)$ both exceeding $Z$.
Each start is counted once, with $p>q$ and either sign.

| Population | Count | Weight on the subregion $\max(u,v)\ge4$ |
|---|---:|---:|
| Both composite | $\ge 0.9750+\tau_X-o(1)$ | $\ge 0.03694-o(1)$ |
| Both have two or three prime factors | $\ge 0.8914+\tau_X-o(1)$ | $\ge 0.02585-o(1)$ |

Here $u=L/\log p$ and $v=L/\log q$. The weight column applies
only on the indicated subregion. We include the negative weights
outside it in (1).

## 1. The factor lists and their measures

Work with $\sqrt X<n<n+2\le X$ and with both members free of all
prime divisors through $Z$. The changes at the ends cost $o(T_X)$.
Now a member is either prime or active. In the latter case the least
prime $p$ satisfies $2\le u<5$. Count prime factors **with**
multiplicity. Five factors would give a product greater than $X$.
Three imply $p^3\le X$, hence $u\ge3$, and four imply $u\ge4$.

The original normalization still uses $Y=X^{1/6}$. The weight
$w_p=V(p)/V_Y$ is $u/6+o(1)$ uniformly, so
$\xi_p=2w_p-1$ tends uniformly to $g(u)=u/3-1$. The upper
estimate in Section 2 bounds the total population, allowing these
replacements with $o(1)$ error in normalized sums.

Before the neighbor test, measure individual integers in units
of $X/L$. Prime mass is 1. For composites the densities per $du$
are
$$
 \begin{aligned}
 o(u)&=\omega(u-1),\\
 s_2(u)&=1/(u-1),\\
 s_3(u)&=\log(\max(1,u-2))/(u-1),\\
 s(u)&=s_2(u)+s_3(u),\qquad f_4(u)=o(u)-s(u).
 \end{aligned}                                                  \tag{2}
$$
Here $\omega$ is Buchstab's function. The first line is the
[least-factor measure](LARGEST_PRIME.md#3-a-weight-that-changes-sign-at-the-cube-root).
For the second, count the prime cofactor by the prime number
theorem. For the third, at $p=X^{1/u}$ the cofactor is a product
of two primes, each at least $p$. Integrate the exponent $y$ of
the smaller of the two relative to $X/p$ from $1/(u-1)$ to $1/2$.
The prime number theorem and partial summation give
$\int dy/(y(1-y))=\log(u-2)$ on this interval for $u\ge3$.
The common factor $1/(u-1)$ follows from
$d\log\log p$ in absolute value and $L/\log(X/p)$.
Interior boxes followed by endpoint limits suffice. Repeated
factors cost $O(X\sum_{d>Z}d^{-2})=O(X^{4/5})$.
The fourth density is exact by exhaustion and vanishes below 4.

Here and below integrals without limits are over $[2,5]$. Write
$M=\int o$, $M_S=\int s$, $M_4=\int f_4$ and
$m_\pm=\int(\pm g)_+o$. The outward bounds are

| Integral | Lower | Upper |
|---|---:|---:|
| $\int s_2$ | 1.3862906 | 1.3862982 |
| $\int s_3$ | 0.4060872 | 0.4060961 |
| $M_4$ | 0.0148809 | 0.0148918 |
| $M_S$ | 1.7923778 | 1.7923942 |
| $M$ | 1.8072636 | 1.8072811 |
| $m_+$ | 0.3743141 | 0.3743220 |
| $m_-$ | 0.1287631 | 0.1287665 |

## 2. Sieve the neighbor through the fifth root

For either shift of two take as anchors the primes or the composites
in a fixed least-factor band of (2), optionally prescribing the
number of factors. If the anchor mass is $m$, the count $N$ of
anchors with neighbor free of primes through $Z$ satisfies
$$
 \boxed{L_5 m-o(1)\le N/T_X\le H_5 m+o(1),\qquad
 L_5=2.34734,\quad H_5=3.26721.}                              \tag{3}
$$
The bounds extend to nonnegative piecewise continuous weights by
step approximation. They are estimates on fixed intervals in the
limit. They do not assert distribution for every individual $p$.

Here are the changes to the earlier proof.
Use [the distribution argument](LARGEST_PRIME.md#2-cancellation-on-larger-families)
for either sign. With anchor $pr$ and $p\le X^{1/3}$ the prime
$p$ is the Siegel–Walfisz sequence. An exact factor count merely
restricts the coefficient on $r$ by $\Omega(r)=j-1$ after
separating the cutoff $P^-(r)\ge p$ in boxes. This coefficient
is still bounded by 1. For $p>X^{1/3}$ only two factors are
possible, the existing
[two-prime argument](INVERSE_PROJECTION.md#4-reaching-the-same-level-with-two-large-prime-factors).
Prime anchors are unchanged. Every anchor in the restricted
range is a unit at the odd sieving primes through $Z$.

Start with [the sixth-root bounds (7)](SIMULTANEOUS_FACTORS.md#3-improved-sieve-constants-for-the-anchor-populations).
Subtract the losses for a least prime on the neighbor with
exponent $1/6<a\le1/5$. Use the same Buchstab identity twice more,
first on $1/18<b<a$, then on $1/24<h<b$. These exponents describe
**sieving primes on the same neighbor**. Put
$$
 \theta(z)=\min((1+z)/2,1-3z/2),\quad t=a+b,\quad
 \ell_-=(1+a)/2,\quad \ell_+=3/5,\quad
 k_\pm=\max(\ell_\pm,\theta(t)).
$$
The signs index the lower and upper estimates on $N$. Put
$c=e^{-\gamma}$ and use the linear sieve functions $F,f$.
At the original levels $\ell_\pm$ the losses on the two sides
are respectively
$$
 E_-=\int_5^6\frac{4\,dx}{x-1},\qquad
 E_+=\int_5^6 cf(3x/5-1)\,dx .
$$
Indeed $x=1/a$ and $cF((x-1)/2)=4/(x-1)$. The gain from the
second prescription is, with $y=1/b$, $z_d=y(d-a)-1$,
$$
 \begin{aligned}
 J_-&=\int_5^6\int_x^{18} c(f(z_{k_-})-f(z_{\ell_-}))\,dy\,dx/x,\\
 J_+&=\int_5^6\int_x^{18} c(F(z_{\ell_+})-F(z_{k_+}))\,dy\,dx/x.
 \end{aligned}
$$
This is [the earlier two-removal computation](LARGEST_PRIME.md#two-removals-by-least-prime)
on the new interval. The first prefix still satisfies $3a<3/5$
on the interior for the upper calculation. For the other square
tests $2a<(1+a)/2$ and $a+2b\le3a\le(1+a)/2\le3/5$.
If $\theta(t)$ improves a baseline then $t<1/3$.

Use [the third-prescription gains (9)](SIMULTANEOUS_FACTORS.md#3-improved-sieve-constants-for-the-anchor-populations)
on the new domain. More explicitly let $K_\pm$ be the maximum of
$k_\pm$ and the applicable choices
$$
 \begin{array}{ll}
 \theta(t+h),\\
 \theta(a+h)&\text{if } a+2b+h<\theta(a+h),\\
 \theta(b+h)&\text{if } 2a+b+h<\theta(b+h),\\
 \min((5-3h)/8,\ 1-2b).
 \end{array}
$$
The last cap matters now that $b$ can exceed $1/6$. For an
improving level $d$ just below this last choice we have
$a<2d-1$, $2b<1-d$ and $h<(5-8d)/3$, as required by
[case (iv) in Pascadi's proof of Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).
The other three choices use cases (i)–(iii). Here $a<1/4$.
Use $r_d=(d-t)/h-1$. The two gains are
$$
 \begin{aligned}
 I_-&=\iiint c(F(r_{k_-})-F(r_{K_-}))\,\frac{da\,db\,dh}{ab h^2},
       &&k_->a+3b,\\
 I_+&=\iiint c(f(r_{K_+})-f(r_{k_+}))\,\frac{da\,db\,dh}{ab h^2}.
 \end{aligned}
$$
For $I_-$ the indicated restriction gives $t+2h<k_-$, so the
upper sieve on the loss is available. For $I_+$ a positive
lower sieve on the loss requires $t+3h<K_+$. At the baseline
$3/5$ the full upper support has $3a<3/5$ and requires
$t+3h<3/5$ for a nonzero lower term. This verifies the extra
prefix tests. All uses of the distribution bounds take fixed
interior cells and level margins first, then pass to the limit.
The delay equations recover the old main terms before adding
these gains, as in the cited proof.

The computed lower bounds for $(J_-,J_+,I_-,I_+)$ are
$(0.0027378,0.0007533,0.0272924,0.0300848)$. Using the
unrounded enclosures gives
$$
 3.20989-E_-+J_-+I_->2.347345,\qquad
 3.51065-E_+-J_+-I_+<3.267205.
$$
This proves (3).

## 3. Simultaneous factorizations by subtraction

Use the letters $P,S,Q$ for prime, two-or-three-factor and
four-factor members. As numbers they denote **half** the
normalized count of members of each type in retained pairs.
Thus $P$ averages the two prime-anchor orientations in (3).
Write $N_{ij}$ for the normalized count of starts with the
unordered pair of types $i,j$, including both orientations when
different. Up to the negligible endpoint change $N_{PP}=\tau_X$.

The total double-composite count is
$S+Q-P+N_{PP}$. For the smaller population the exact cancellation is
$$
 N_{SS}=S-P-Q+N_{PP}+N_{PQ}+N_{QQ}.
$$
Indeed $2S=2N_{SS}+N_{PS}+N_{SQ}$, and likewise for $P,Q$.
Using (3) on each side gives
$$
 \begin{aligned}
 N_{SS}+N_{SQ}+N_{QQ}
    &\ge L_5 M-H_5+\tau_X-o(1)\ge0.9750+\tau_X-o(1),\\
 N_{SS}&\ge L_5 M_S-H_5(1+M_4)+\tau_X-o(1)
                  \ge0.8914+\tau_X-o(1).                       \tag{4}
 \end{aligned}
$$
This argument retains $pr-qs=\pm2$ with both cofactor restrictions
because the subtraction takes place on the **same starts**.
It does not give a lower bound for individual fixed $p,q$.

### Positive weight with at least one small least prime

For $4\le u\le5$, hence $Z\le p\le X^{1/4}$, put
$$
 b(u)=4/(u-1),\quad r(u)=[L_5 o(u)-b(u)]_+,\quad
 r_S(u)=[L_5 s(u)-(1+M_4)b(u)]_+ .
$$
In the sense of lower bounds on fixed intervals, $r$ is a lower
density for **half the members** of double-composite starts in
this band. The corresponding density for $SS$ is at least $r_S$.

To see this, start with the row of composite anchors in (3).
Subtract the instances with prime neighbor by reversing the
orientation and using [the upper density (11)](SIMULTANEOUS_FACTORS.md#4-a-bound-on-the-single-composite-contribution).
For the second assertion start with $S$ anchors and also
subtract instances with a $Q$ neighbor. The same reversed
upper bound applies with $Q$ as anchor and main term multiplied
by $M_4$. In detail, prescribe $p$ on the shifted member,
sieve below it and use total level $(1+1/u)/2$. The full
modulus satisfies the square tests since $2/u<(1+1/u)/2$.
The prime slot of a $Q$ anchor is available as in Section 2.
The remaining sieve parameter $(u-1)/2$ gives $b(u)$.

For this last application a $Q$ anchor need not be a unit at
every sieving prime below $p$. Keep the unit indicator in the
principal term of the progression estimate. Removing it in the
summed main term costs at most
$$
 \ll L^{O(1)}\sum_{d\mid n,\ d\ {\rm prime}}\frac1{d-1}
 \ll L^{O(1)}/Z
$$
per anchor $n$ by absolute values. Indeed each squarefree
modulus has a unique largest prime $p$, and summing the other
reciprocal totients costs at most a power of $L$. This error
is negligible even after summing the anchors. Thus the same
linear sieve main term is valid. Taking the positive part is
justified by partitioning the band before summing.

Whenever $\max(u,v)\ge4$ and $\min(u,v)\ge2$,
$$
 \frac{u+v-6}{6}\ge \frac{(u-4)_++(v-4)_+}{6}.                 \tag{5}
$$
Both members can therefore be used at once. The lower bounds
for $\int_4^5 r$ and $\int_4^5 r_S$ are 0.16724 and 0.11610.
The corresponding lower bounds for the contribution **on this
subregion** are
$$
 \int_4^5\frac{u-4}{3}r(u)\,du>0.03694,\qquad
 \int_4^5\frac{u-4}{3}r_S(u)\,du>0.02585,
$$
up to vanishing errors. The factor 2 in passing from half
members to members is included here.

For the full signed sums write $D_{ij}$ for the part of $D_>$
of type $ij$. With all the negative member weights paid for by
(3), we get
$$
 D_>\ge\int_4^5 g(u)r(u)\,du-H_5m_--o(1)\ge-0.3281-o(1),
 \qquad D_{SS}\ge-0.3562-o(1)
$$
using $r_S$ in the second calculation. In particular (4) and
(5) alone do not prove a positive lower bound for the full
signed $D_>$.

## 4. Bounding the signed difference

Let $A_\pm$ be half the normalized sum of $(\pm \xi_p)_+$
over all composite members of retained starts. On each pair
assign weight 1 to a twin start and use the exact $w_p$.
Summing the resulting identity gives
$$
 B+N_{PP}=P+A_--A_+.                                         \tag{6}
$$
A prime and a composite give $(1-\xi_p)/2=1-w_p$.
Two composites give $-(\xi_p+\xi_q)/2=1-w_p-w_q$.
Thus **no joint moment** is required to estimate the sum on
the left. The difficulty is separating its two terms.

By (3),
$$
 (1+m_-)L_5-m_+H_5-o(1)\le B+\tau_X
             \le (1+m_-)H_5-m_+L_5+o(1).
$$
The endpoints lie above 1.426602 and below 2.809275,
respectively. This proves (1), hence the unconditional
$\limsup B\le 2.8093$. The original target would imply
$\limsup\tau_X\ge0.3731$.

## 5. A sufficient test involving only semiprimes on the double side

Write $U_S$ for the part of $U_>$ with a two- or three-factor
composite. The cost of the other singles satisfies
$$
 U_>-U_S\le H_5\int_4^5 (6-u)f_4(u)\,du/3+o(1)
             \le 0.02078+o(1).
$$
We used the upper bound on all four-factor members and allowed
each to have a prime neighbor. Every double with a four-factor
member has nonnegative limiting weight by (5). Two three-factor
members also have nonnegative limiting weight by $u,v\ge3$.
Let $D_{22},D_{23}$ index exact numbers of factors, still
counting both orientations together and keeping either sign of
the weight. Then
$$
 B\le U_S-D_{SS}+0.02078+o(1)
    \le U_S-D_{22}-D_{23}+0.02078+o(1).                       \tag{7}
$$
Either one of the following **open** estimates would suffice
for infinitely many twins.
$$
 \liminf B\le 1.426,\qquad
 \boxed{\liminf (U_S-D_{22}-D_{23})\le 1.405.}                \tag{8}
$$
The two tests would give $\limsup\tau_X\ge0.0006$ and
$\limsup\tau_X\ge0.00082$ respectively. The second keeps
all adverse pairs, but only needs double counts for two
semiprimes or a semiprime adjacent to a three-prime product.
In every negative pair some member has $u<3$, hence is a
semiprime with **both** primes above $X^{1/3}$.

## 6. Is the old target plausible?

### A conditional obstruction at level 0.85

For this paragraph only, suppose the following distribution
estimate holds for the prime and composite anchor populations
of Section 2, for every fixed band and both signs. With
$P_{\rm odd}(Z)$ the product of odd primes through $Z$, suppose
$$
 \sum_{\substack{d\le X^{17/20}\\d\mid P_{\rm odd}(Z)}}
 \left|\#\{n\in\mathcal B:n\equiv\pm2\bmod d\}
                   -\frac{\#\mathcal B}{\varphi(d)}\right|
       =o(T_X).                                               \tag{9}
$$
Remove the short initial segment as in Section 1. This is a
hypothesis of Elliott–Halberstam type, in the spirit of
[Polymath8b, Claim 2.6](https://arxiv.org/pdf/1407.4897#page=6).
We assume (9) explicitly. No assertion about a particular
version of that conjecture implying (9) is needed.

Now apply the ordinary linear sieve directly at $Z$. The
parameter is $17/4$, and (9) controls the absolute remainder.
We have $5cf(17/4)>2.77415$ and $5cF(17/4)<2.84106$.
Consequently (6) implies
$$
 B+\tau_X\ge 2.77415(1+m_-)-2.84106\,m_+-o(1)
            \ge 2.0678-o(1).
$$
Under (9) the requested bound forces
$\limsup \tau_X\ge1.0143$. In particular **(9) together with
$\limsup\tau_X\le1$ implies $\liminf B\ge1.0678$**, contradicting
the proposed $1.0535$. Neither input is established here.
The Hardy–Littlewood prediction for twins by itself does not
give this conclusion.

### A model and a change of pairing

As a separate check, give a single member the measure $\nu$
consisting of a prime atom of mass 1 and the three composite
densities in (2), keeping the factor count as a label. For the
product measure $\nu\otimes\nu$ the predicted value is
$$
 B_{\rm model}=(1+M)(1+m_--m_+)-1\in(1.11791,1.11796).
$$
For the second test in (8) write $a_S=\int gs$, $a_3=\int gs_3$
and $M_3=\int s_3$. The model gives
$$
 M_S-a_S-M_Sa_S+M_3a_3\in(1.19596,1.19604).
$$
Thus the revised test has room under the same heuristic.

There is a specific limitation to using only member counts here.
Let $\lambda$ be the semiprime part of $\nu$ on $2\le u\le1+e$,
where $e=\exp(1)$. Its mass is exactly
$\int_2^{1+e}du/(u-1)=1$. With $\delta_P$ the prime atom, put
$$
 \mu=\nu\otimes\nu-
       (\delta_P-\lambda)\otimes(\delta_P-\lambda).             \tag{10}
$$
This nonnegative symmetric measure removes the prime-prime
block and the $\lambda$-by-$\lambda$ block, doubling just the
two mixed blocks between them. The correction has zero marginals.
Even every individual least-factor band with its exact number of
factors therefore gives the same anchor counts as before. In
particular (3) still holds since $1+M$ is inside its interval.
All pairs with a member of $u\ge4$ are unchanged. The twin mass
drops from 1 to 0 and $B$ increases by 1. The second test in (8)
also increases by 1, since all the omitted terms stay fixed.

This example even respects the
[prime-neighbor upper densities (11)](SIMULTANEOUS_FACTORS.md#4-a-bound-on-the-single-composite-contribution)
on this range. The new density is at most $2o(u)$ below 4.
Below 3.55 use $2<10/3$, and from 3.55 to 4 use
$o(u)\le2/(u-1)$ and $4/(u-1)\le2/(u-5/2)$.
On $[4,5]$ the density is unchanged and $o(u)\le1\le4/(u-1)$.
Also the [positive determinant strip (6)](SIMULTANEOUS_FACTORS.md#consequences)
is untouched. On that strip the sieve factor $cf(vd)$ in (5)
of the previous note is at most $\log(9/8)$ since $vd\le17/8$,
whereas $o(v)\ge1/(v-1)\ge1/4$. The same comparison holds
when requiring the other cofactor to be prime.

Equation (10) only concerns aggregate constraints. Realizing
these frequencies on integers at gap two is a separate issue.
The example singles out an
arithmetic problem left by those constraints. Can the actual
gap support this much depletion of two-semiprime pairs with
both least factors at least $X^{1/(1+e)}$ in favor of the
mixed pairs with a prime? Any use of that block must control
the complementary terms of (8) too.

[The pairing analysis](SEMIPRIME_PAIRING.md) shows that the
change in (10) would require a compensating excess outside the
fifth-root sample. It gives an exact signed correlation carrying
the change, and proves a conditional upper bound of 1.3924 on
the second expression in (8) under a progression estimate that
also separates even and odd factor counts.

## 7. Verification

[The bounds script](checks/fifth_root_bound.py) uses the delayed
integer tables for $t\omega(t),ctF(t),ctf(t)$ on the earlier
$10^{-5}$ grid at scale $10^{11}$. For $E_-$ use left endpoints
of a decreasing function, and for $E_+$ left endpoints of an
increasing one. Use the complete squares of side $1/1500$ for
$J_\pm$ and the complete ordered cubes of side $1/3240$ for
$I_\pm$, with [the same outward estimates](SIMULTANEOUS_FACTORS.md#7-numerical-enclosures-and-verification)
and the additional cap in Section 2. For (2) enclose the log by
integrating $1/x$ with rectangles. Bound increasing numerators
and denominators at opposite ends of each cell, and subtract
upper bounds from lower ones for a lower difference. For $r_S$
round $1+M_4$ up to the next millionth. The decisions use integers
and fractions. Floating point is used only for display.

[The Lean file](BitstringSieve/FifthRoot.lean) checks the
four-factor bound on the actual prime factor list, (5), the
pair identity (6), the count comparison for $SS$, the numerical
implication in (1), the short test with explicit errors, and
the conditional numerical implication in Section 6. The analytic
sieve arguments, limits and numerical enclosures are outside Lean.

[The finite experiment](checks/fifth_root.py) sieves in blocks
and counts the remaining factors of the cofactor with multiplicity.
On small inputs it checks every retained start by trial division
and the weights by exact fractions. For the
following larger inputs the scale is the finite singular series
$S(\sqrt X)X/L^2$, as in the previous note. Weights here are
computed from the finite products, with floating point for the
table. The final column is the second expression in (8).
Here $\tau$ counts twins only in the interval of Section 1.
These cutoffs are too small to decide a limiting inequality.

| $X$ | All doubles | $SS$ | $U_>$ | $D_>$ | $B$ | $B+\tau$ | $U_S-D_{22}-D_{23}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 2.482822 | 2.455937 | 1.423808 | 0.409456 | 1.014351 | 2.190067 | 1.050581 |
| $10^7$ | 2.474129 | 2.455890 | 1.346138 | 0.477500 | 0.868638 | 2.027482 | 0.908816 |
| $10^8$ | 2.832126 | 2.801580 | 1.412089 | 0.580872 | 0.831217 | 1.962275 | 0.890934 |
| $10^9$ | 2.808319 | 2.782368 | 1.415981 | 0.547947 | 0.868034 | 1.981741 | 0.924727 |

Run from this directory with Python and NumPy.

~~~sh
python checks/largest_prime_bound.py
python checks/simultaneous_bounds.py
python checks/fifth_root_bound.py
python checks/fifth_root.py 1000000 10000000 100000000 1000000000
~~~
