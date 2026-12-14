# A gap-two test with at least three prime factors on each side

Can one remove the semiprime pairs from the
[direct even-factor comparison](EVEN_PAIRS.md)?
Here is a second test which does so, including pairs with
a semiprime on just **one** side. The price is a weight
depending on a shrinking interval near the square root.
I give an absolute estimate for removing the semiprimes.

For $0<w<1/2$ put
$$
 \psi_w(t)=\min(1,(1/2-t)_+/w),\qquad
 A_w(m)=\sum_{d\mid m}\mu(d)\psi_w(\log d/\log m)
$$
on odd squarefree $m>1$. Set $A_w(2)=1$ and set $A_w=0$
on the remaining integers. Define
$$
 B_w(m)=-\mathbf1_{\omega(m)\ge3} A_w(m),\qquad
 T_w=P-B_w ,
$$
where $P$ is the prime indicator. The support of $B_w$
is contained in the odd squarefree composites with
**at least three factors**, all below $m^{1/2+w}$.

Use the [same notation](EVEN_PAIRS.md#1-the-transfer) for
sums at the prescribed gap two and put $L=\log X$.
With $w=10^{-3}L^{-1/2000}$, I obtain
$$
 \boxed{[B_w,B_w]_X=[P,P]_X+
                   O(X/L^{2+1/200000}).}                        \tag{1}
$$
In particular the twin asymptotic is equivalent to
$[B_w,B_w]_X\sim\mathfrak S X/L^2$. No assumption about
the distribution of products of three primes enters this
transfer. It leaves an open signed estimate.

The width tends to zero extremely slowly. Its numerical
prefactor is convenient for keeping the two factors in
the boxes of the earlier proof. The result is a mathematical
argument for review. The [Lean file](BitstringSieve/ThreeOrMore.lean)
checks the finite formulas and the limit transfer under three
moment estimates. The estimates are proved below outside Lean.

## 1. The weight

For a prime, $A_w=1$. For $m=pq$ with $p<q$ primes it is
$$
           \left(1-\frac{1/2-\log p/\log m}{w}\right)_+ .       \tag{2}
$$
For $m$ with at least three factors, if one is at least
$m^{1/2+w}$, all divisors containing it have coefficient
zero, and all others have coefficient one before the Möbius
sign. The latter sum to zero. For exactly three factors
below $m^{1/2-w}$, all singletons and the empty subset
have coefficient one and all larger subsets have coefficient
zero. Thus **$B_w=2$** throughout that interior.

To relate this to Lean, put $x_p=\log p$ on the squarefree
support. Write $D(t)$ for the [centered difference](COMPLEMENT.md#2-why-the-odd-terms-vanish)
with these steps. With $u=2w\log m$ one has
$A_w=(D(0)-D(-u))/u$. The Lean weight uses whole block
logs, which equal $x_p$ on this support.

Since $P-T_w=B_w$, we have the exact identity
$$
 [B_w,B_w]_X-[P,P]_X=[T_w,T_w]_X-[P,T_w]_X-[T_w,P]_X.          \tag{3}
$$
I bound **each** term on the right by the error in (1).

## 2. First keep the semiprime strip

We work on $X<n\le2X$ and use brackets without a subscript
there. The argument allows $w\asymp L^{-1/2000}$ with fixed
constants and $w\le0.001$ for sufficiently large $X$.
In particular $wL$ tends to infinity.

For $c=1/2$ or $1/2-w$ define
$$
 H_c(m)=\sum_{d\mid m}\mu(d)
           (1-\log d/(c\log m))_+
$$
with the same support conventions as $A_w$. Let $G_c$ use
$\log D_c=cL-C\log L$ in place of $c\log m$, on **all**
odd integers here, with a sufficiently large fixed $C$.
The earlier [short divisor calculation](EVEN_PAIRS.md#11-a-slightly-shorter-weight)
gives, for either choice of $c,c'$,
$$
 \begin{aligned}
 [G_c,G_{c'}]&=\frac{\mathfrak S X}{cc'L^2}
                      +O(X\log L/L^3),\\
 [P,G_c],\ [G_c,P]&=\frac{\mathfrak S X}{cL^2}
                      +O(X\log L/L^3).
 \end{aligned}                                                   \tag{4}
$$
The divisor cutoffs may differ in the two-variable
convolution, since both exceed $X^{0.49}$ for large $X$.

The [absolute bound](EVEN_PAIRS.md#2-split-off-the-small-primes-on-both-sides)
and [change of weight](EVEN_PAIRS.md#12-returning-to-the-exact-midpoint)
apply uniformly to these two values of $c$. Indeed the first
bin now starts at log height $cL$ or $cL-C\log L$, the
variation from using $\log m$ is still at most one, and
$w\le0.001$ keeps the split factors in $[X^{0.49},X^{0.51}]$.
The normalized coefficient change is $O(\log L/L)$.
In particular
$$
 \sum_{X<n\le2X}|H_c(n)H_{c'}(n+2)-G_c(n)G_{c'}(n+2)|
             \ll X/L^{2+1/500}.                                \tag{5}
$$
The same holds with a prime indicator in either position.
The absolute values allow an arbitrary further restriction
on starts.

Use the linear combination
$$
 A_w=\frac{\tfrac12 H_{1/2}-(\tfrac12-w)H_{1/2-w}}{w}
$$
and let $\widetilde A_w$ use $G$ instead. Each main term
in (4) cancels since the coefficient times $1/c$ has
opposite values for the two cutoffs. The error in (5)
is amplified by at most $O(w^{-2})$. Consequently
$$
   |[A_w,A_w]|+|[A_w,P]|+|[P,A_w]|
       \ll w^{-2} X/L^{2+1/500}.                               \tag{6}
$$
For later use the sum of absolute changes in products
when replacing $A_w$ by $\widetilde A_w$ satisfies this
same bound.

## 3. The strip against a second ramp

Deleting (2) from $A_w$ gives $T_w$. There is an elementary
saving from restricting one member to the strip, but the
crude $w^{-1}$ bound for the other ramp would spend it all.
Keeping a Fourier difference yields the following estimate
for either ordering:
$$
 \sum_{\substack{X<n\le2X\\ n=pq,\ p<q\ \rm primes\\
                  \log p/\log n\ge1/2-w}}
        |\widetilde A_w(n+2)|
           \ll w^{1/100}X/L^2.                                 \tag{7}
$$
Reversing the ordering means requiring $n+2=pq$ and
testing $n$. We can use $P$ in place of the second weight
as well. The estimate for the actual semiprime deletion
uses $|A_w(pq)|\le1$ and (5) for changing the *other*
weight on this sublist. To be explicit, (5) remains true
with the first $G_c$ replaced by $H_c$ on the right,
by the same proof with one weight held fixed. This gives
the error $O(w^{-2}X/L^{2+1/500})$ for that change.

### 3.1. Retain the difference in the small part

Use $j,T,Y,z,q_a,F_a$ from [Sections 2–4 of the earlier note](EVEN_PAIRS.md#2-split-off-the-small-primes-on-both-sides).
Here $T$ denotes a log scale, distinct from the test $T_w$.
Set $h=L/2-C\log L$ and $v=wL$. In $\widetilde A_w$ the
two coefficients $c/\log D_c$ differ from $1/L$ by
$O_C(\log L/L^2)$. We may first replace the two multipliers
by $1/L$. The resulting error in (7) is
$O((\log L)/(wL)\cdot X/L^2)$, as follows also from the
strip count in Section 3.2 with either individual $G_c$.

After this replacement the summand at $m=a u$ on the
other side of the strip, before summing over $d\mid u$,
is
$$
       \frac{\mu(d)}{wL}\,
       \big(F_a(h-\log d)-F_a(h-v-\log d)\big).                 \tag{8}
$$
For $\omega(a)\le1$ we can use the unsplit bound
$O(w^{-1}2^{\omega(u)} b_a)$ from the two individual terms.
Here one needs a small improvement. For $a=1$ the
positive part is Lipschitz, giving $O(2^{\omega(u)})$.
For $a=\ell^j$ with one distinct prime the difference of
the truncated linear function is bounded by both $v$ and
$\log\ell$. Thus its quotient by $wL$ is bounded by
$$
 \min(1,\log\ell/(wL))
    \le w^{-1+1/100} u_\ell^{\,1-1/100},\qquad
                   u_\ell=\log\ell/T .
$$
The weighted sum over $a$ of this last power of $u_\ell$
converges uniformly as in the first estimate of (9) in
the earlier note.

For $\omega(a)\ge2$ replace $F_a(x)$ in the
[sum of suprema](EVEN_PAIRS.md#4-a-summable-bound-for-the-small-parts)
by $F_a(x)-F_a(x-v)$. Its support is contained in
$[0,jT+v]$. Since $v/T=w(j+1)/10^{-4}\le10(j+1)$,
this still costs $O((j+1)T)$ unit bins, and all the
split variables remain in the stated boxes. After scaling
by $T$ the Fourier transform acquires the factor
$1-\exp(-iw'v/T)$ at frequency $w'$. On a band $R$ this
is at most
$$
 C\big(w(j+1)R\big)^{1/100}.
$$
The same estimate holds with $R=1$ at low frequencies.
In [the dyadic bound](EVEN_PAIRS.md#42-the-strict-exponent)
the added power $R^{1/100}$ is affordable on both ranges,
since
$$
 \sqrt2(1.03)+1/40+1/100<3/2,\qquad 1/100<3/8.
$$
Thus the bound in (9) there becomes
$O((j+1)^{1/2+1/100}w^{1/100}T^2)$.
After the division in (8) and the two roughness factors
in the counting lemma, this side costs at most
$(j+1)^{O(1)}w^{-1+1/100}/L$.
The unsplit estimate gives the same bound.

### 3.2. Supply the short interval on the other side

On the specified semiprime side the small part is 1.
Both primes are above $Y$. Count them as two rough
variables in [the counting lemma](EVEN_PAIRS.md#3-counting-pairs-with-two-factorizations).
The first lies in $O(1+wL)=O(wL)$ unit log bins by (2).
This gives a factor $O(wL/T^2)$, at most
$(j+1)^{O(1)}w/L$. For the other side use Section 3.1.
For the individual $G_c$ needed there, that side costs
only $(j+1)^{O(1)}/L$, by the original estimate.
The same is true for a prime on that side by the unsplit
bound.

As in [the earlier summation](EVEN_PAIRS.md#5-finish-the-absolute-estimate),
one can include the weight $z^j$ at fixed $j$, using
$z^2$ on the specified side and the small-divisor
majorant for the large primes on the other side.
The error terms remain negligible since $w^{-1}$ is
a log power. Sum with $z^{-j}$ to get (7), in either
orientation. This is an absolute estimate on the actual
strip, with no hypothesis about the number of prime
partners.

Finally the cost of the union of the two strips is
bounded by the sum of these estimates. Thus (6) holds
with $T_w$ in place of $A_w$ and the additional term
$O(w^{1/100}X/L^2)$. This proves (3) at the claimed
precision. In passing from dyadic intervals to the
prefix, keep the same $w$ determined by the final
endpoint. It is comparable to the indicated power of
the local log down to $\sqrt X$. The smaller starts
cost $X^{1/2+o(1)}$. This proves (1).

## 4. Every fixed pair of factor counts

One can sharpen the description of the remaining sum.
For odd squarefree $m$ with at least three factors write
$$
 B_0(m)=-\sum_{\substack{d\mid m\\d<\sqrt m}}\mu(d),
$$
and set it to zero elsewhere. For **fixed** $r,s\ge3$
the cost of replacing $B_w$ by $B_0$ in the product on
$\omega(n)=r,\ \omega(n+2)=s$ is, in absolute mass,
$$
       \ll_{r,s} w(1+\log L)^{r+s} X/L^2=o(X/L^2).               \tag{9}
$$

To see this on the dyadic interval, the two weights agree
unless one side has a divisor $d$ between $m^{1/2-w}$
and $\sqrt m$. The absolute weights are bounded in terms
of $r,s$. Fix the small squarefree parts $a,b$ through
$Y$ as before with $j=r+s$. On the specified side fix
also the divisor of the small part contained in $d$.
The remaining part of $d$ lies in $O(1+wL)$ unit log
bins after this fixed translation. It and its cofactor
after removing the small part are rough and between
$X^{0.49}$ and $X^{0.51}$. Apply (6) of the
[counting lemma](EVEN_PAIRS.md#3-counting-pairs-with-two-factorizations)
with one split and one unsplit side. This gives
$\ll X(1+wL)V(a)V(b)/(abT^3)$ plus a negligible
error. There are at most $2^j$ subset choices, and the
sum of $V(a)V(b)/(ab)$ for these bounded counts costs
$O_{r,s}((1+\log L)^{r+s})$ by the prime harmonic sum.
Here $T\asymp_{r,s} L$. This proves (9) including the
reversed choice of the side with a divisor in the strip.
The usual dyadic summation gives the prefix estimate.

For every even factor count $B_0=0$ by complementing
divisors, which preserves the Möbius sign. At three
factors $p<q<r$, $B_0=2$ if $r<pq$ and zero otherwise.
Thus the contribution with exactly three factors on
both sides is
$$
 \boxed{4\,\#\{pqr\le X,\ abc-pqr=2,\ p<q<r<pq,\ a<b<c<ab\}
                  +o(X/L^2),}                                  \tag{10}
$$
where all six variables are odd primes. They are
automatically distinct across the sides. There is no
remaining logarithmic weight in this term.

For comparison only, the single-integer coefficient of
$B_0$ at three factors is $\pi^2/6$. On the simplex
$x+y+z=1$ the integral is
$$
 \frac{2}{3!}\int_{\max(x,y,z)<1/2}\frac{dx\,dy}{xyz}
   =\int_0^1\frac{-\log(1-t)}{t}\,dt=\frac{\pi^2}{6}.
$$
Indeed use $1=x+y+z$ to reduce to the integral of
$1/(xy)$, then scale both variables by two. The last
equality follows by integrating the log series. For the
single-integer asymptotic use the prime number theorem
on compact subregions as in the
[single-side integral](COMPLEMENT.md#6-an-exactly-solvable-comparison).
At the edge, a smallest prime $p\le X^\epsilon$ forces
$\sqrt X/(\sqrt2 p)\le q\le\sqrt{2X}$ on $X<pqr\le2X$,
since $r<pq$ and $q<r$. For $0<\epsilon<1/10$ the
reciprocal sum over these $q$ is $O((1+\log p)/L)$
by dyadic prime counting. Summing the upper bound
$O(X/(pqL))$ on the number of $r$ gives
$O((\epsilon+\log L/L)X/L)$ as needed. A product model
would give $\pi^4/36$ for (10) in units of
$\mathfrak S X/L^2$. The single-side calculation cannot
supply that two-side estimate.

### 4.1. A limitation of the sharp cutoff

The weighted absolute bound for $H$ has a constant
independent of $X$. For $B_w$, the two individual weights
only give a bound with an extra $O(w^{-2})$. In particular
the cost of $j>m$ is
$$
 \ll w^{-2}(1.01)^{-m}X/L^2.
$$
This suffices for $m= \lceil(\log L)/8\rceil$ with the
chosen width, since $\log(1.01)/8>2/2000$. It does
**not** allow summing (9) over all factor counts after
passing to the limit at fixed $r,s$. The constants in
(9) depend on both counts. In particular (1) does not
assert that the three-factor term alone suffices.
The original even-factor test retains its stronger
uniform truncation in exchange for keeping semiprimes.

For the [two weights paired together](HYBRID_SIGNS.md)
the signed tail does vanish in the iterated limit.
The absolute tail above every fixed cutoff diverges.

## 5. Checks

The [calculation](checks/three_or_more.py) uses the exact
piecewise linear coefficient on each squarefree divisor.
The [archive](checks/three_or_more.csv) compares two fixed
widths. These are diagnostics, without the asymptotically
shrinking width in (1). All sums are in units of
$\mathfrak S X/L^2$, with the same numerical truncation
of the singular series as in the earlier study. The last
column is the absolute product mass of $A_w$ on the union
of the two semiprime strips.

| $X$ | $w$ | $[P,P]$ | $[B_w,B_w]$ | Three each | Absolute $B_w$ products | Strip |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^5$ | 0.001 | 1.228775 | 0.891761 | 0.915048 | 0.949350 | 0.005977 |
| $10^6$ | 0.001 | 1.180925 | 1.115645 | 1.356099 | 1.715026 | 0.007424 |
| $10^7$ | 0.001 | 1.160518 | 1.161017 | 1.659200 | 2.576791 | 0.010381 |
| $10^8$ | 0.001 | 1.131596 | 1.144883 | 1.855799 | 3.530223 | 0.013253 |
| $10^8$ | 0.010 | 1.131596 | 1.183511 | 1.853740 | 3.944091 | 0.140810 |

At $10^8$ and $w=0.001$ all terms outside the three-by-three
count contribute about $-0.710917$. The discrepancy between
the signed sum and the twin count is much smaller. By (3)
it equals $0.005757-(-0.002554)-(-0.004975)$ up to rounding.

Run from the Lean directory.

```text
python -B checks/three_or_more.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_three_or_more.py) check the ramp,
the support, the interior and two-prime formulas, the
finite transfer and the archive against direct divisors
and small literal pairs. [ThreeOrMore.lean](BitstringSieve/ThreeOrMore.lean)
also verifies the vanishing for a large block and the
transfer to `HardyLittlewood {0,2}` given the three zero
moments. The estimations and limits of the individual
factor classes are outside Lean.
