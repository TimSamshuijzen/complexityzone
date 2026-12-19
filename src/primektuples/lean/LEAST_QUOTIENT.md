# Least prime of the composite quotient

For the **original** signed excess in the
[common-divisor comparison](LONG_COFACTOR.md), I obtain
$$
 \boxed{C\ \ge\ P_{3,-}+P_{4,+}-0.63614-o(1).}                 \tag{1}
$$
In particular $\liminf C\ge-0.63614$. Here $P_{j,\pm}=\sum_h P_{h,j,\pm}$
are nonnegative prime-quotient counts. Using just the two upper
constants in [SHORT_PAIRS, (7)](SHORT_PAIRS.md#5-bound-a-nonnegative-error-on-each-anchor-sign)
in this comparison would give a loss of about $0.673$.

There is also a sign change inside the composite count. For a condition
$A$ on $p,k$ write $C[A]$ for the same signed sum restricted by $A$,
where $k=P^-(q)$ is the least prime divisor of $q$. Then
$$
\begin{aligned}
 C[k\le X^{1/200}] &\ge 0.5384-o(1),\\
 -0.8226-o(1)\ \le C[pk^5\le\sqrt X] &\le -0.8019+o(1),\\
 C[pk^5>\sqrt X] &\ge 0.1658+P_{3,-}+P_{4,+}-o(1).
\end{aligned}                                                  \tag{2}
$$
Only the last two rows partition $C$. The first row uses a different
cut and overlaps them. In particular these positive lower bounds
cannot be added to (1).

## 1. Which factors are counted

Keep both orientations, the endpoints and the normalization $2T_X$
of [the preceding note](LONG_COFACTOR.md#1-exact-populations).
In brief, $L=\log X$, $T_X=2C_2X/L^2$, $n=hr$ is squarefree,
$h=ab$ with $a<b$ prime and $b^2<n<h^2$. The cofactor $r$ is prime
in column 3 and semiprime in column 4. With $w(ab)=\log a\log b/L^2$
for any two primes, the column weights are $2w(h)$ and $2w(r)$,
respectively. The anchor $m=pq=n\pm2$ has prime $p$, weight
$\log p\log q/L^2$ and exponent $v=\log p/L$ in
$$
 I_+=(1000/3501,0.495],\qquad I_-=(L^{-0.7},0.2].
$$
The four signs, in order $3+,3-,4+,4-$, are $+,-,-,+$.
Write $\Delta$ for this linear combination after summing over $h$.
Thus $D=\Delta P$ uses prime $q$ and $C=\Delta B$ uses composite $q$
with $P^-(q)>X^{(1/2-v)/s_\pm}$, where $s_+=12$ and $s_-$ is
[calibrated by (6)](LONG_COFACTOR.md#2-choose-the-two-sieve-cutoffs).

On every term of $B$ we have exactly
$$
             pk\ell-hr=\pm2,\qquad k\le\ell,\quad P^-(\ell)\ge k.
                                                               \tag{3}
$$
Conversely if $k$ is prime and these last two tests hold then
$k=P^-(k\ell)$. A repeated least prime gives one term. The same $m$
can have several distinguished primes $p$, each with its own quotient.
There is no requirement that $p<k$.

Put $I_3=1/2$, $I_4=\pi^2/12-1/2$ for the limiting reference masses,
$M=0.295-1000/3501$ and $A_\pm=\int_{I_\pm}(1-v)/(1/2-v)\,dv$
with lower limit zero on the negative row. By
[the calibrated comparison (1)](LONG_COFACTOR.md),
$$
 0.001662954-o(1)\le C+D\le0.001663063+o(1).                   \tag{4}
$$
This is where the signs matter. For (1) we need upper estimates on
$P_{3,+}$ and $P_{4,-}$. Sections 3–5 lower the latter by subtracting
the losses (3) from a sifted count. Those losses already enter $C$
and are used only once.

## 2. Two cuts on the least prime

Write $U=e^{-\gamma}F$ and $V=e^{-\gamma}f$ for the scaled upper and
lower linear sieve functions. $U$ is decreasing, $V$ increasing
in the weak sense, with $U(s)=2/s$ for $1\le s\le3$ and $V=0$
through 2. For a sieve on $q$ through $X^z$ and $s=(1/2-v)/z\ge1$,
[the ordinary level argument](LONG_COFACTOR.md#sieve-the-specified-quotient)
puts the density in $dv$, per unit reference mass, between
$$
          (1-v)V(s)/z\quad\text{and}\quad(1-v)U(s)/z .
$$
Here and below density inequalities mean integrated inequalities
on fixed intervals with an $o(1)$ error. One may use the bounds
on an arbitrary subset of the long divisors in this section.
For a varying cutoff, bracket $v,z$ on small boxes, then send
the mesh and level loss to zero.

**Absolute cut.** In fact $s_-<60$. The tangent to $\log t$ at
$1/0.57$ gives $1+\log(s-1)\le0.57s$ for $2\le s\le3$ since
$\log(1/0.57)<0.57$. Propagation by the Buchstab equation gives
$\omega(s)\le0.57$ for $s\ge2$. The earlier lower bound $0.548$
for $s\ge3$ and $12(2.1)(0.57)<60(0.45)(0.548)$ prove the claim
by calibration. Hence $(1/2-v)/s_->1/200$ on $I_-$.

On $I_+$ subtract the count sifted through $X^{1/200}$ from the
original enlarged count wherever the new cut is higher. This
difference is exactly the required composite band since prime
quotients pass both cuts. Here $0.44<v\le0.495$. Set
$t=200(1/2-v)$, running from 12 down to 1. The lower and upper
coefficients for the band in either column are
$$
\begin{aligned}
 b_l&=\int_1^{12}(1/2+t/200)(12V(12)/t-U(t))\,dt>4.88172,\\
 b_u&=\int_1^{12}(1/2+t/200)(12U(12)/t-V(t))\,dt<5.89968 .
\end{aligned}
$$
At $t=1$ the upper estimate is understood by a limit, or one
may sieve through a slightly smaller power there. Thus the
signed lower bound is $b_l I_3-b_u I_4>0.5384$. More locally,
for any selection of $h$ the same comparison holds with $I_j$
replaced by the sums of $N_{h,j}$ on that selection, up to $o(1)$.

**A cut using both primes.** Use $s=5$ on both rows. Denote the
signed count including primes by $Y_5$. By (3) and nesting of the
cuts, the following are exact for sufficiently large $X$,
$$
     C[pk^5\le\sqrt X]=C+D-Y_5,\qquad
     C[pk^5>\sqrt X]=Y_5-D.                                  \tag{5}
$$
Put $A=I_3 A_++I_4 A_-$, $B'=I_3 A_-+I_4 A_+$. The level
$1/2$ bounds give
$$
 0.8036 < 5V(5)A-5U(5)B'\ \le\ Y_5+o(1),\qquad
 Y_5\le 5U(5)A-5V(5)B'+o(1)<0.8242+o(1).
$$
Together with (4) this proves the middle row of (2). The last
row will follow from the same bound on $D$ as (1).

## 3. Remove the composite quotients in the negative row

We will prove, for $j=3,4$,
$$
             P_{j,-}\le (0.8-G_1-G_2) I_j+o(1)
                        \le 0.7115 I_j+o(1).                   \tag{6}
$$
This part sums over $h$ before the distribution step. It does
not require a level beyond $1/2$ for arbitrary subsets of $h$.

Write $w=\log k/L$ from here on and use $d$ for an exponent of
the **total** level, including the prescribed factors of $m$.
Start at $d_0=(1+v)/2$. For the given $p$ count $q$ free of
primes through $X^{1/16}$. Remove the terms in (3) for
$$
                  1/16<w\le 5/24.
$$
This gives an upper bound on the prime count. All the removed
terms are in the original composite sample on this row. We have
$q\ge X^{4/5-o(1)}$, so $\ell>k$ throughout. A lower bound for
each removal is obtained by prescribing $p,k$ and sieving $\ell$
through primes below $k$.

The sieve principal terms here are per unit $I_j$. Prescribing
$p$ contributes $dv/v$, the weight supplies $v(1-v)$, prescribing
$k$ gives $dw/w$, and the sieve product through $X^w$ gives
the remaining $1/w$ with the exponential constant already in $U,V$.
The common singular series cancels against the normalization.
For $a=d_0-v$, the delay equation gives
$$
 \frac{d}{dt}\frac{U(a/t)}{t}=-\frac{V(a/t-1)}{t^2}.
$$
The baseline contributions thus give exactly
$$
 16U(16a)-\int_{1/16}^{5/24} V(a/w-1)\frac{dw}{w^2}
       =\frac{2}{a}.
$$
Indeed $1<a/(5/24)<3$. Integration of $(1-v)2/a$ over
$0<v<1/5$ gives the old constant $0.8$.

**First improvement.** Put $t=v+w$, $b=\max(v,w)$, $c=\min(v,w)$,
$\theta(x)=\min((1+x)/2,1-3x/2)$. The extra levels available on
prescribing $k$ give
$$
 d=\max\left\{
 (1+b)/2,\ \theta(t),\ (3/5)\mathbf1_{t\le1/5},\
 \min\left(1-2w,\frac{5-3c}{8},\frac{20+3t}{35}\right)
 \right\}.                                                    \tag{7}
$$
Now $d\ge d_0$. With integration over the displayed $v,w$ ranges,
the additional amount removed is at least
$$
 G_1=\iint (1-v)
 \left[V\left(\frac{d-t}{w}\right)-
       V\left(\frac{d_0-t}{w}\right)\right]\frac{dv\,dw}{w^2}
        >0.07711.                                             \tag{8}
$$
Where the new parameter is at most 2 the zero lower bound suffices.

**Second improvement.** On $d>v+3w$ start the lower sieve on
$\ell$ through $X^{1/24}$. Subtract the cases in which its least
prime $j'$ has exponent $1/24<z<w$. These cases have $j'<k$,
so **$k$ is only a candidate** for the least prime of $q$ until
this subtraction is made. The gap condition is still
$p k j'(\ell/j')-hr=\pm2$. We need an upper sieve on $\ell/j'$
through primes below $j'$.

Let $T(x,y)$ be $\theta(x)$ if
$\max(x,y)+2\min(x,y)<\theta(x)$ and zero otherwise. Use the level
$$
 D'=\max\left\{d,\ \theta(t+z),\ T(v+z,w),\ T(w+z,v),\
                   \min((5-3z)/8,1-2w)\right\}.               \tag{9}
$$
At $d$ alone, differentiating $V((d-t)/z)/z$ gives
$-U((d-t)/z-1)/z^2$, recovering the lower bound used in (8).
Here $d-t>2w$. Raising the level of the upper sieve reduces the
subtraction. The further gain is at least
$$
 G_2=\iiint_{\substack{d>v+3w\\1/24<z<w}}(1-v)
 \left[U\left(\frac{d-t-z}{z}\right)-
       U\left(\frac{D'-t-z}{z}\right)\right]
       \frac{dv\,dw\,dz}{w z^2}
       >0.01140.                                              \tag{10}
$$
In this formula $1/w$ comes from prescribing $k$ alone. The
sieve product on the last quotient now has exponent $z$.
This proves (6) subject to the level checks and the enclosures below.

## 4. Checking the levels on the exact shifts

Use [the distribution proof](LARGEST_PRIME.md#proof-of-the-distribution-claim)
and the [weighted columns of SHORT_PAIRS](SHORT_PAIRS.md#5-bound-a-nonnegative-error-on-each-anchor-sign).
First restrict $v$ and each prime exponent of $n$ away from zero,
and work inside fixed small boxes of the ordered prime coordinates.
The least prime of $n$ is the Siegel–Walfisz variable, with exponent
at most $1/3$. The bounded complementary coefficient records the
other two or three primes. The summed column weight is treated by
step approximation, including the comparisons deciding which
semiprime divisors are long. Sieving moduli impose $hr\equiv\mp2$
on the same $n$, hence every divisibility test is on $m=hr\pm2$.

Omit prescribed primes from residual sieve products. Repeated
prescribed factors or further occurrences of one of them in $m$
cost $o(1)$ by summing $X/p^2$ over primes above a fixed power,
even with divisor multiplicities $X^{o(1)}$. Similarly we can
remove the principal unit restrictions with loss bounded by
logarithmic powers times the sum of reciprocals of the at most
four large prime factors of $n$. The residual sieve density at an
odd prime $l$ is $1/(l-1)$. The ordinary linear sieve is applied
with its standard Rosser supports.

Here are the combinatorial checks for
[Pascadi, Propositions 4.4, 5.2 and 5.5](https://arxiv.org/pdf/2505.00653#page=24).
All levels denote limits from below. Take fixed margins on
interior cells before letting $X$ tend to infinity. Boundaries
of the piecewise choices have measure zero, and near ties one
can keep the old estimates or pass to the limit from the open
pieces. In particular use a new choice only for a strict improvement.

For descending exponents $e_i$ the square tests bound
$\sum_{i<j}e_i+2e_j$ by the available level exponent.
Upper support uses a cube at odd positions, lower support a cube
at even positions and a square at the first. Both imply all
square tests. Sorting preserves the square tests since swapping
$a<b$ reduces the maximum of the two local expressions from
$a+2b$ to $\max(2b,b+2a)$. A list passing the square tests
with largest exponent $x$ permits level $\theta(x)$.
For the starting upper sieve put $p$ before the residual list
and sort. Its square test is $2v<d_0$. The largest exponent is
between $v$ and $1/5$, so this gives $d_0$.

For (7) only $d>v+3w$ needs a proof. The residual descending
lower list $e_1,e_2,\ldots$ has $e_1\le w$. Prefix $v,w$ before
sorting. The tests $2v<d$, $v+2w<d$ hold, and the remaining tests
follow from residual support at $d-t$.

* The largest slot is $b\le5/24$, giving $\theta(b)=(1+b)/2$.
* Group $pk$ as one slot. If $\theta(t)$ improves on $(1+b)/2$,
  then $t<2/7$, since for $t\ge2/7$ we have
  $1-3t/2\le(1+t/2)/2\le(1+b)/2$. Thus $2t<\theta(t)$.
  The grouped slot is largest. For $t<1/5$ its cube also fits
  at $3/5$ and the even residual cubes become odd cubes,
  giving the separate option from Proposition 5.2.
* For the last choice use
  [case (iv) in the proof of Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=31).
  For the sorted individual slots $t_1,t_2,t_3,\ldots$ we have
  $t_1=b$, $t_2\le w$ and $t_3\le\max(c,(d-t)/4)$. Indeed
  $4e_2\le e_1+3e_2\le d-t$ if $e_2$ exists. Thus
  $t_1<2d-1$ on a strict gain, $2t_2\le1-d$ and
  $8d+3t_3\le5$. The latter follows from both caps on $d$,
  since $8d+3(d-t)/4\le5$ is $35d\le20+3t$.
  If there are only two slots, $t\le1/5+5/24<1/2$ and ordinary
  distribution suffices.

For (9) the baseline is still valid. Prefixing $z$ to the
remaining upper list gives a lower list for (7) because $2z<d-t$
and the odd residual cubes move to even positions. Each higher
choice keeps the pertinent square tests.

* For a single group of exponent $x=t+z$ an improvement requires
  $x<2/7$. Otherwise $t\ge x/2$ and $\theta(t)\ge\theta(x)$.
  For either two-slot choice with grouped exponent $x=v+z$
  or $w+z$, use $b\ge x/2$ as in (7). Thus the group passes its
  square test. The individual ungrouped slot is at most $1/4$,
  and in a strict improvement $x$ exceeds it, since
  $\theta(x)>(1+b)/2$. The test in $T$ handles the second
  position. Sort in the remaining factors of exponent at most $z$.
* For the last option $t_1=b$, $t_2\le w$, $t_3\le z$. The two
  caps and a strict gain over $(1+b)/2$ give case (iv) again.

Grouping a prescribed product here concerns only the assignment
of factors to the three modulus groups. For a literal application
of the prime-slot lemmas one can replace the grouped product
temporarily by a prime between that product and twice its size.
The grouped slot is largest in each application. The constant
factor fits inside the fixed margins. Return the entire product
to the group receiving the temporary prime. This uses no estimate
on a progression with the temporary prime.

For separated coefficients use the
[small-prime block argument](LARGEST_PRIME.md#keeping-an-unbounded-number-of-factors)
with the small-slot threshold below all prescribed exponents.
Keep $p,k,j'$ distinguished when present, check residual support
after deleting them and retain the ordering inequalities in the
box comparisons. A grouped product has bounded multiplicity,
since its constituents have fixed positive exponents. The finitely
many extra comparisons are products of fixed powers and separate
by the same Fourier interval argument. This supplies coefficients
for Proposition 4.4 with only fixed logarithmic losses.
Finally let the small exponent cutoff on $p$ and then that on
the factors of $n$ tend to zero by the
[boundary majorants](LONG_COFACTOR.md#removing-the-interior-restriction).
One can do all subtractions on the interior first and use those
majorants only on the original counts.

## 5. The other prime count and the remaining gap

In $P_{3,+}$ the integer $m=pq$ has no prime divisor through
$X^{1/5}$ and has just one eligible choice of $p$. Also
$\log p\log q/L^2\le v(1-v)\le0.249975$. Apply the
[fifth-root upper bound (3)](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root)
with distribution variable $n$ and sieve on $m$. The original
statement there restricts the least prime of the distribution
variable. To apply its proof here first keep every prime of the
triple above $X^\delta$. The least of the three is still a
Siegel–Walfisz slot of exponent at most $1/3$. Take the distribution
margins smaller than $\delta$, freezing the column weight on
ordered boxes as in Section 4. In all three removals in that proof
the prescribed and sieve primes are on $m$. The only change for
small factors of $n$ in the principal sums is the unit restriction,
costing $O(X^{-\delta}L^{O(1)})$ in normalized units on these boxes.
The same reasoning applies to the starting sixth-root bounds.
Use the estimate on the interior, then remove the small-coordinate
restriction on the original $P_{3,+}$ by the preceding boundary
argument. This gives
$$
                 P_{3,+}\le 0.249975\,(3.26721) I_3+o(1).
$$
Hence, with $I_4<0.322468$,
$$
 D\le 0.249975\,(3.26721)/2+0.7115\,(0.322468)
             -P_{3,-}-P_{4,+}+o(1).
$$
Substitution in (4) and (5) proves (1) and (2).

The estimated cost of the positive prime row alone is $0.40836\ldots$.
One can retain a concrete correction here. Let $R$ be the column-3
mass, with the usual normalization and **without** the anchor log
weight, of $m$ free of primes through $X^{1/5}$ for which there
is no representation $m=pq$ with $v\in I_+$ and $q$ prime. The
same proof adds $0.249975R$ to the right of (1). For this version
one can remove the boundary restriction on the rough count by
sieving the two forms in the largest prime of $n$ through
$X^{1/3000}$, exactly as for the positive row in
[the boundary estimate](LONG_COFACTOR.md#removing-the-interior-restriction).
For instance $R$ includes every such $m$ with at least three
prime factors. A direct lower sieve prescribing its least prime
of exponent $u>1/5$ at level $(1+u)/2$ has residual parameter
$(1-u)/(2u)<2$ at the cut $u$. Its lower coefficient vanishes.
A gain here would need information beyond that single prescription.

For [the outstanding estimate](BALANCED_TRANSFER.md#7-the-estimate-still-needed)
the sufficient lower bound from [the previous comparison](LONG_COFACTOR.md)
is still
$$
 C\ \ge\ Z_{\ge5}+(J-2H_0-16K-S-1.33452899)/16-o(1)
$$
along an unbounded sequence. The second row of (2) shows why even
proving positivity on the whole $pk^5>\sqrt X$ part does not settle
this. For example, a sufficient estimate on that part alone would
replace $C$ on the left by $C[pk^5>\sqrt X]$ and add $0.8226$ on
the right. No bound of that strength is obtained here.

## 6. Checks

[LeastQuotient.lean](BitstringSieve/LeastQuotient.lean) proves
the finite extraction and identification of the least factor,
preservation of the gap, the nested indicator identity, several
level inequalities and the numerical implications given the
stated bounds. The analytic estimates and integral enclosures
are outside Lean.

[The bounds script](checks/least_quotient_bound.py) uses the
[directed delay tables](checks/largest_prime_bound.py) for $U,V$
at spacing $10^{-5}$. For the absolute band integrate the two
summands separately, using that $(1/2+t/200)/t$ decreases and
bounding the other two factors at their respective endpoints.
The fifth-power split uses rational bounds on the two logarithms
in $A_\pm$ and on $\pi$.

For (8) and (10) the meshes are $1/48000$ and $1/3360$ in the
original exponent coordinates. On cells with lower indices $i,j,k$
for $v,w,z$ at mesh $1/g$, the level tests use integer units
$1/(280g)$. Each linear branch takes its own extremal corners
before applying the minima and maxima. For (8) round the new
argument of $V$ down and the old one up. For (10) round the old
argument of $U$ up and the new one down. Count only cells satisfying
the strict improvement tests throughout, ignoring uncertain gains,
cells crossing the domain boundary and arguments outside the
table in (10). The differences are nonnegative. Including cell
volume, lower weights for the two integrals are respectively
$$
 \frac{g-i-1}{g(j+1)^2},\qquad \frac{g-i-1}{g(j+1)(k+1)^2}.
$$
Each contribution rounds down at scale $10^{12}$. The largest
numerator after multiplying a table difference by $10(g-i-1)$
is at most $10\cdot48000\cdot2\cdot10^{11}$. Row sums fit in
signed 64-bit integers too, since the first integrand is at most
$2\cdot16^2$ and the second at most $2\cdot16\cdot24^2$, even
before division by the grid volumes. The final accumulation uses
Python integers. The lower sums are $0.077113359638$ and
$0.011406420666$.

[The direct check](checks/long_cofactor.py) tries each distinct
prime of $q$ as $k$, removes candidates with a smaller prime in
$\ell$ and verifies uniqueness against a least-factor table.
It checks both identities (5) against the original grouped
calculation. With the finite endpoints and finite singular series
of [the preceding check](LONG_COFACTOR.md#6-verification) the
values are

| $X$ | $C$ | $C[pk^5\le\sqrt X]$ | $C[pk^5>\sqrt X]$ | $Y_5$ |
|---:|---:|---:|---:|---:|
| $10^6$ | 0.12774286 | 0.00000000 | 0.12774286 | 0.15647936 |
| $10^7$ | 0.13398383 | −0.02815799 | 0.16214182 | 0.18882084 |
| $10^8$ | 0.14263061 | −0.08585870 | 0.22848932 | 0.25399387 |

At these sizes $X^{1/200}<3$ and the absolute band is empty.
These are tests of the identities only. None of the asymptotic
errors has been estimated at these finite endpoints.

~~~sh
python checks/least_quotient_bound.py
python checks/long_cofactor.py --split 1000000 10000000 100000000
~~~
