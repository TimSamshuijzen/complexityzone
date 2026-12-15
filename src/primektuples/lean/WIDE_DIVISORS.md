# Missing divisors below the previous reflection threshold

The [earlier estimate](ABSENT_DIVISORS.md) removes a charge from the
signed prime-pair test for every missing split above $X^{7/15}$.
Below that threshold the other orientation can use the same charge.
We identify exactly when this happens, bound its frequency at full
size, and prove a lower bound for removable misses throughout

$$
 W=(X^{2/5},X^{7/15}].
$$

Keep $X=x+2$, $L=\log X$, $u=\lfloor X^{1/5}\rfloor$, $v=u+1$,
$\mathfrak S=2\prod_{\ell>2}(1-1/(\ell-1)^2)$ and
$\mathcal N=\mathfrak S X/L^2$. Both members are squarefree integers
in $[2,X]$ with every prime factor above $u$. Count each ordered split

$$
 t=m+\epsilon=cde,\qquad \epsilon\in\{2,-2\},\qquad 1<c<d<e<cd=k .
$$

The [small-parts lemma](BitstringSieve/SwitchedSemiprimes.lean)
makes $c,d$ primes. A member can have several splits. In $W$ the
neighboring divisor count is

$$
 \nu(m,k)=\#\{a\mid m:\ \max(X^{2/5},X/k)<a<\sqrt m\}.
$$

Since $X/k\ge e>X^{2/5}$, every long hit $m=ab$, $a<b$, $ak>X$
counts here. A **miss** has $\nu=0$. We always use the original
$X$ in this test, even when restricting the sizes of the members.

## 1. Results and sizes

* **Full range of member sizes.** Let $T_W,D_W$ count eligible splits
  and misses with $e\in W$. Exactly $D_W-B$ units can be taken off
  the earlier signed bound by deleting zero-hit charges and retaining
  the ones needed for reverse double hits. Section 2 specifies this
  rule. For either sign separately, eventually $B<T_W/8$.
  This compares $B$ with all eligible splits. It gives no positive
  lower bound on $D_W$ by itself.
* **For almost every largest part.** Fix either sign. For a rough
  squarefree $e\in W$, put
  $Y_e=(Xe)^{2/3}X^{1/4500}$. Write $T_e,D_e$ for counts at this
  $e$ restricted to $Y_e/L^{10}<t\le Y_e$. For any fixed $A>0$,
  outside $O_A(R/L^A)$ exceptions in each $(R,2R]\cap W$, eventually

$$
 \boxed{D_e>0.18\,\frac{\mathfrak S Y_e}{eL^2},\qquad
        D_e>0.14\,T_e.} \tag{1}
$$

* **Summed over the wider range.** For both signs combined, eventually

$$
 \boxed{D_W-B>0.00002\,\frac{\mathfrak S X^{0.9781}}{L^2}.} \tag{2}
$$

All misses used for (1) and (2) are removable. Their divisor intervals
have ratios of upper to lower endpoint tending to infinity. The
first inequality of (1) is also a lower bound on the number of such
misses with no size restriction. The percentage in (1) is local to
the displayed range of $t$. The exceptional-set estimate permits us
to restrict to prime $e$ or composite $e$ by intersecting the good
set with that class.

The exponent in (2) is below one. This proves an additional saving
in the finite inequality, without improving the previous asymptotic
constant $2.887$ on the $\mathcal N$ scale. The positive-proportion
problem for the entire band at $t\asymp X$ remains open here.

## 2. Which misses can be removed?

Use the notation of [the signed test](ABSENT_DIVISORS.md#7-consequences-for-the-signed-prime-pair-test).
Over both orientations $T$ counts all balanced splits, $S$ all long
hits, $D^+$ the misses above $X^{7/15}$, and a subscript 3 imposes
three prime factors on $t$. With $r_{ij}$ the number of starts of
unordered prime-factor counts $(i,j)$, put
$E=r_{13}+6r_{34}+36r_{44}$. The prime-pair count is
$N=C_{\le X}-S+E$.

Let $B$ count the following configurations with $e\in W$,

$$
 t=cde,\qquad m=pqr,\qquad p<q<r<pq,\qquad d\,pq>X,
 \tag{3}
$$

where all six factors are prime. The inequalities already imply
$r\le X/(pq)<d<e$. Thus the smaller divisors $p,q,r$ of $m$ all
fail the forward test. In the reverse direction $d,e$ both hit.
The least prime $c$ cannot hit since $c^3<t\le X$ and
$(pq)^3<m^2\le X^2$.

Pointwise, and hence on summing,

$$
 \boxed{\begin{aligned}
 S &\le T-D^+_3-D_{W,3}+B+3r_{44},\\
 S-E &\le T-D^+-D_W+B .
 \end{aligned}} \tag{4}
$$

To see this, begin with the four cases in the proof of
[(12) of the previous note](ABSENT_DIVISORS.md#pairing-the-two-orientations).
Whenever only one member has balanced splits, each of its splits
pays at most once and a miss pays nothing. With two balanced triples
only one direction can work, by comparison of the largest primes.
A single hit is paid for by its own split. A second hit needs the
opposite split's charge, and requires precisely (3) if that split
is in $W$. In fact $d>X^{1/3}$ then implies
$e\le X/(cd)<X^{7/15}$, so it cannot use a charge from $D^+$.

With one balanced triple and one four-prime member, if the triple's
split is removed it has no forward hit. Each of the three reverse
splits can use only the largest prime of the triple, since the
middle prime is below $X^{2/5}$. Otherwise the old bound of four
hits still applies. The signed inequality holds even with all charges
removed because $6>4$. For two four-prime members the raw bound
still allows nine hits and the signed slack is 36. This proves (4)
with simultaneous removals. The rule concerns these particular
unit charges. Other ways of bounding the total cost may save more.

A convenient sufficient condition for deleting a miss is

$$
 e\text{ composite}\quad\text{or}\quad d^3m^2\le X^3. \tag{5}
$$

Indeed (3) gives $X^3<d^3(pq)^3<d^3m^2$. In particular, if
$t,m\le Y'$ and $(Y')^5\le(ve)^3 X^3$, then $d\le Y'/(ve)$
proves (5). This size test works without factoring the neighbor.

For example, at $x=10^6$ take

$$
 996493=19\cdot179\cdot293,\qquad 996491=67\cdot107\cdot139.
$$

Here $X=1000002$ and $e=293\in W$. The largest smaller divisor
of the second member is 139, below $X/(19\cdot179)$. Both 179
and 293 exceed $X/(67\cdot107)$. Deleting the first charge would
leave one unit to pay for two hits, with no signed slack.

## 3. Bounding the reverse doubles at full size

In this section count one sign at a time. Write

$$
 P(s)=\frac{\log(5s-1)}s,\qquad
 \rho(z)=\frac{1+\log(5z-1)}z,\qquad
 C(\lambda)=\frac4\lambda\log(5\lambda/2-1).
$$

Here $P$ takes the exponent of $cd$ as its argument, whereas the
preceding note used the displacement from $1/2$. Integrating the
reciprocal prime sums for $c,d$ with $\log(cd)/L=s$ gives
$\int_{1/5}^{s/2}dy/(y(s-y))=P(s)$.
The prime and two-prime contributions to rough $e$ give $\rho$
for $2/5\le z\le 7/15$. The supply proof in
[Section 3 of the earlier estimate](ABSENT_DIVISORS.md#3-supply-of-eligible-splits)
therefore gives

$$
 \liminf T_W/\mathcal N\ \ge\
 C(1)\int_{2/5}^{7/15}P(1-z)\rho(z)\,dz>0.304 . \tag{6}
$$

Indeed after discarding $t<X/L^{20}$, the inequalities $d<e<cd$
hold throughout the interior of this exponent region. One can
first shorten the region by a fixed small amount at each end and
then pass to the full integral. The lower sieve is on $m$.

For a reverse double put $\beta=\log d/L$. We have
$1/3<\beta<2/5$ and all three primes of $m$ are in $(X/d^2,d)$,
since $pq>X/d$ and $q<r<d$. Set $h=\beta-1/3$ and
$a=1/3-h$. Mark a prime divisor $\ell$ of $m$ with weight

$$
 A_\beta(w)=\frac{(w-a)_+}{1-3a}\,\mathbf 1_{w\le\beta},
 \qquad w=\log\ell/L.
$$

On (3), for $h\ge\delta>0$ and $t\ge X/L^{20}$, these marks
sum to at least $(\log m/L-3a)/(1-3a)=1-o_\delta(1)$.
Only prime marks above $X^a$ are needed. To bound their total,
discard the factor count and ordering conditions on $m$, keeping
roughness of $m/\ell$ and $\ell\mid m$. For each mark the
[switched sieve bound (9)](SWITCHED_SEMIPRIMES.md#what-this-gives-for-the-last-factor)
costs at most

$$
 \frac{\mathfrak S}{L}\,
 \frac{2+o(1)}{(\ell-1)(1/2-w)}
$$

per unsieved triple in the main term. Its summed error is negligible.
That proof was given for marks above $X^{1/3}$. To use it here,
take a dyadic mark block $[A_0,2A_0]$ and again set
$Z^2=\sqrt X/(2A_0 L^F)$. Since $4/15\le w\le2/5$,
$Z\ll X^{7/60}<u$ and $Z^2<\ell$. The auxiliary modulus is
the least common multiple of two integers at most $Z$. It may
exceed $u$, but all its prime factors are below $u$. Thus $\ell$
and the auxiliary modulus are recovered uniquely from their
product, and the same weighted discrepancy bound applies.
Nonnegative weights are allowed by the absolute discrepancy sum
there. Alternatively, partition the $\beta,w$ region into fixed
small cells, use the supremum of the weight on each, apply (9)
on dyadic mark intervals inside each cell and then refine the mesh.
The reciprocal prime sums give the multiplier

$$
 \begin{aligned}
 G(\beta)&=\int_a^\beta \frac{2(w-a)}{w(1/2-w)(1-3a)}\,dw\\
 &=\frac4{1-3a}\left[
 (1/2-a)\log\frac{1/2-a}{1/2-\beta}-a\log\frac{\beta}{a}\right].
 \end{aligned}
$$

On the $t$ side all three factors are prime. For fixed $\beta$ the
largest exponent $z$ runs from $2/5$ to $4/5-\beta$, with $c$
of exponent $1-\beta-z$ up to $o(1)$. This already ensures $c<d$,
and $4/5-\beta\le 7/15$. Counting $c$ last by the prime number
theorem and summing $d,e$ reciprocally gives the unsieved density
in units of $X/L$,

$$
 f(\beta)=\int_{2/5}^{4/5-\beta}\frac{dz}{\beta z(1-\beta-z)}
 =\frac{\log((4/5-\beta)(3/5-\beta)/(2/25))}{\beta(1-\beta)} .
$$

At $0<h<\delta$ the ordinary upper linear sieve on $m$ costs
at most $(4\int_{1/3}^{1/3+\delta} f+o(1))\mathcal N$,
which tends to zero on this scale as $\delta\downarrow0$.
Small products cost $O(X/L^{20})$ by bounded multiplicity.
Consequently

$$
 \limsup B/\mathcal N\le\int_{1/3}^{2/5}f(\beta)G(\beta)\,d\beta
 <0.038 . \tag{7}
$$

Together (6) and (7) prove the claimed one-eighth bound.
The prime marks use the simultaneous reverse hits. Merely knowing
that there is a divisor in the reverse interval would not put
all three primes below $d$.

### How quickly the obstruction disappears near the upper endpoint

There is a local form of (7) for **full-size** counts. For prime
$e\in W$ let $T_e^*,B_e^*$ count all eligible splits and the
configurations (3) at that $e$, for one sign, with $t\le X$.
Write $\Delta=7/15-\log e/L$. For each fixed $\tau,A>0$, outside
$O_{\tau,A}(R/L^A)$ primes in each $(R,2R]\cap W$, eventually

$$
 \boxed{B_e^*/T_e^*\le 116\Delta^2+\tau.}
$$

For instance on the portion $e\ge X^{0.46}$ the quadratic term
is at most $116/150^2<0.00516$. Composite $e$ never require
reverse compensation.

Here are the details. Put $s=1-\log e/L=8/15+\Delta$ and use
units $M^*_e=\mathfrak S X/(eL^2)$. The arbitrary-subset proof
in Section 4 with $Y_e=X$ gives lower coefficient $C(1)P(s)$
for $T_e^*$. For a fixed $e$ one has $d\le X^s/v<X^{2/5}<e$,
and $e<cd$ above the lower product cutoff. The upper coefficient
for $B_e^*$ by the same marking argument as (7) is

$$
 K(s)=\int_{1/3}^{1/3+\Delta}
       \frac{G(\beta)}{\beta(s-\beta)}\,d\beta .
$$

Indeed $d>X^{1/3}$ and $c>u$ give exactly these limiting bounds
on $\beta$. Counting $c$ last for each $d$ up to $X/(ed)$ gives
the stated density. Here $c<d$ follows from $s\le3/5$ and
$\beta>1/3$. For the upper estimate one can discard the lower
bound on $c$ in the prime count after imposing the upper bound
on $d$.

For precision, both coefficients are valid up to any fixed
additive tolerance outside the stated exceptional set. In applying
the upper sieve take an arbitrary subset of prime $e$ as in (9),
retaining its indicator in each box. The weighted version of (9)
used for marks follows by the same Cauchy–Schwarz step as in
the [mean discrepancy proof](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior).
For each $e$, products below $X/L^{20}$ cost $O(X/(eL^{20}))$.
The strip $h<\delta$ costs $O(\delta)$ in the upper main coefficient
by the unmarked upper sieve. Away from this strip, finite meshes
in $\beta,w$ and outer product boxes give the integral above with
an arbitrarily small error in the coefficient, uniformly in $e$.
This follows from the uniform prime sums and bounded integrands
for fixed $\delta$, including the two end cells. The total extra
error for any subset is $O_J(X/L^J)$. Choose the subset where
the upper bound fails by a fixed tolerance and use
$M_e^*\asymp X/(RL^2)$ as in Section 4. The lower coefficient is
uniformly positive, so taking the tolerances sufficiently small
justifies division.

To see the quadratic dependence, let $H(h)=G(1/3+h)/h$ with its
continuous value at zero. It is increasing. In the representation
in Section 7, $1/(w(1/2-w))=2/w+2/(1/2-w)$ is convex in $w$,
so $H$ is convex in $h$, and its derivative at zero is positive
because $\int_0^1 y(2y-1)\,dy>0$ and $w=1/3>1/4$ there.
The product $\beta(s-\beta)$ is decreasing over the integration
interval. It is at least $(1/3+\Delta)/5$. Therefore

$$
 \frac{K(s)}{C(1)P(s)}
 \le \frac{H(\Delta)\Delta^2}{2(1/3+\Delta)(1/5)C(1)P(s)}
 \le 116\Delta^2 .
$$

The last inequality is checked on the same rational mesh as (7).
One factor of $\Delta$ is the range of possible middle primes.
The other comes from the restriction on the three opposite primes.

## 4. Supply for almost every fixed largest part

Put $z=\log e/L$, $\lambda=2(1+z)/3+1/4500$,
$\kappa=\lambda-z$, $Y=Y_e=X^\lambda$ and
$M_e=\mathfrak S Y/(eL^2)$. Uniformly for $e\in W$,
$0.51<\kappa<0.54$, $\kappa-1/5<z<\kappa$, and
$5\lambda<3(1+1/5+z)$. Thus $d<e<k$ on the section of (1)
for large $X$, and (5) holds there with $Y'=Y+2$.
The ratio of endpoints of the divisor interval is

$$
 \frac{k\sqrt m}{X}\gg \frac{X^{3\lambda/2-1-z}}{L^{15}}
 =\frac{X^{1/3000}}{L^{15}}.
$$

The objective here is to establish, for each fixed $\tau>0$,

$$
 T_e\ge \big(C(\lambda)P(\kappa)-\tau\big)M_e \tag{8}
$$

outside the exceptional set in (1). Before testing the neighbor,
the count of prime pairs $u<c<d$ with $Y/(eL^{10})<cd\le Y/e$
is $(P(\kappa)+o(1))Y/(eL)$. This follows by the prime number
theorem for $d$ and the reciprocal sum for $c$ above. The boundary
$d>c$ costs $O((Y/e)/L^2)$ when subtracting the lower endpoint
$c$ in the prime count, and the lower product cutoff costs
$O(Y/(eL^{10}))$. Removing primes dividing $e$ costs
$O(Y/(eu))$ since $e$ has at most two prime factors.

It would be insufficient to sieve after fixing a single $e$.
Instead take **any subset** $\mathcal A$ of the allowed $e$ in
$(R,2R]$, and put $Y_0=(XR)^{2/3}X^{1/4500}$.
On boxes in $c,d,e$ use the
[mean discrepancy estimate (8) for triples](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior)
at scale $Y_0$, inserting $\mathbf 1_{\mathcal A}(e)$ in the third
variable. Explicitly, with $U$ the unsieved box count and $U_q$
the portion with $cde\equiv\epsilon\bmod q$, for fixed $\xi,J>0$,

$$
 \sum_{\substack{q\le Y_0^{1/2-\xi}\\q\ {\rm odd}}}
 \left|U_q-U/\varphi(q)\right|\ll_{\xi,J}Y_0/L^J . \tag{9}
$$

Here are the uniformity details. The box products are between
constant multiples of $Y_0/L^{10}$ and $Y_0$. All variables exceed
$u\gg Y_0^{1/5}$. The principal character error before division by
$\varphi(q)$ is $O(Y_0 L/u)$ by dropping the subset restriction
when bounding triples with a factor dividing $q$.
The small-conductor character estimate still uses the prime $c$.
In the large-conductor estimate the squared norm of the third
sequence is at most $2R$ regardless of the subset. The bound for
the coefficients of $cd$ is unchanged. The proof of the cited
estimate therefore applies with arbitrary logarithmic saving
uniformly in $\mathcal A$. Repeated factors can be removed at cost
$O(Y_0 X^{o(1)}/u)$ summed over moduli by the divisor bound for
$t-\epsilon$. This also explains why $u$ can stay at its original
value.

Use inner boxes of small fixed ratio $1+\eta$ for the two curved
product cutoffs and $c<d$. Intersect the coordinate intervals
with the fixed one-variable conditions. For each $e$, the product
boundary strips cost $O(\eta Y/(eL))+o_\eta(Y/(eL))$ by the same
prime count, since varying $e$ inside its box changes $Y_e/e$
by a factor $1+O(\eta)$. Pairs with $d/c$ within $1+O(\eta)$ of
one cost $O(Y/(eL^2))$ by bounding both primes by $O(\sqrt{Y/e})$.
Thus the loss is small even for a sparse choice of $\mathcal A$.

Apply the [linear sieve, Theorem 2 and (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)
to $m$ on each box. The density is $1/(\ell-1)$ for odd primes,
with no loss at two. The local product through $u$ is asymptotic
to $5\mathfrak S e^{-\gamma}/L$. The parameter approaches
$5\lambda/2>2$ as $\xi\downarrow0$, since
$\log Y_0/L=\lambda+O(1/L)$. The lower function
$2e^\gamma\log(s-1)/s$ yields $C(\lambda)\mathfrak S/L$ in the
limit. For uniformity one can take a finite mesh of fixed sieve
parameters just below the available values on this compact range.
The $O_\eta(L^3)$ boxes are absorbed by increasing $J$ in (9).
Squareful surviving neighbors cost $O(Y_0/u)$ by bounded multiplicity.

Choosing the fixed losses small relative to $\tau$ gives

$$
 \sum_{e\in\mathcal A}T_e\ge
 \sum_{e\in\mathcal A}(C(\lambda)P(\kappa)-\tau/2)M_e
 -O_{\tau,J}(Y_0/L^J).
$$

Take $\mathcal A$ to consist of the failures of (8). Each failure
costs at least $\tau M_e/2\gg_\tau Y_0/(RL^2)$, proving (8)
by taking $J>A+2$. No distribution assertion for an individual
fixed modulus was used in this lower bound.

## 5. Upper bound on hits with the largest part fixed

For $e$ as in Section 4, let $H_e$ sum $\nu$ over the same section.
We prove uniformly, with no exceptional $e$,

$$
 H_e\le (V(z)+o(1))M_e,\qquad
 V(z)=\frac{9(3\lambda/2-1-z)}{(\lambda/2-3z/4)^3}.
 \tag{10}
$$

This time use $e$ as the modulus. A hit gives

$$
 ab\equiv-\epsilon\bmod e,\qquad k=(ab+\epsilon)/e,\qquad
 Xe/Y<a<\sqrt{Y+2},\qquad b\le(Y+2)Y/(Xe).
$$

The point $(a,b)$ determines $k$ and hence its ordered prime pair.
For an upper bound keep only roughness of $a,b,k$ within the
covering rectangles. Testing $s\mid k$ lifts the congruence to
modulus $es$.

Here the sides can exceed the modulus. For arbitrary intervals of
lengths $A,B'$ in a unit product class modulo $q$, the main term
is $AB'\varphi(q)/q^2$ with error

$$
 O\big(q^{1/2+o(1)}+(A+B')q^{-1+o(1)}\big).
$$

Split each interval into full periods and one remainder. Two full
periods give the exact main term. For a full period against a
remainder count integers coprime to $q$ by inclusion-exclusion
with error $O(2^{\omega(q)})$. For two remainders use the
[rectangle bound (10) of Shparlinski](https://arxiv.org/pdf/1103.2879#page=14).
Both side lengths here are $O(e^{3/2})$ since
$\lambda/2<3z/2$ and $2\lambda-1-z<3z/2$. Consequently for
$q=es$ the first error term absorbs the second, including the
rounding errors after dividing out factors of $a,b$.

The rest is the [two-test square estimate (7)–(9)](ABSENT_DIVISORS.md#4-counting-hits-by-a-modular-hyperbola)
with $e$ and $k$ interchanged. For clarity, at each small prime
$\ell$ test $\ell\mid ab$ with density $2/\ell-1/\ell^2$ and,
for odd $\ell$, $\ell\mid k$ with density $(1-1/\ell)/\ell$.
These events are disjoint. With coprime squarefree indices $r,s$
for the two tests and $s$ odd, the rectangle error is
$O(3^{\omega(r)}(es)^{1/2+o(1)})$ by expanding $\ell\mid ab$.
All the prime tests below are coprime to $e$. The orthogonal square
on $rs^{3/2}\le Z$ bounds surviving points by

$$
 \frac{AB'\varphi(e)}{e^2 G_0(Z)}
 +O\left(\frac{X^{o(1)}\sqrt e\, Z^2}{G_0(Z)^2}\right),
 \qquad G_0(Z)\sim\frac{\log^3 Z}{9\mathfrak S}.
$$

Take $Z=X^{\lambda/2-3z/4-\xi}$ for fixed small $\xi>0$. Its
exponent lies strictly between 0 and $1/5$, and
$\sqrt e\,Z^2=(Y/e)X^{-2\xi}$. Cover $a$ by disjoint intervals
of ratio at most $1+\eta$, using $1\le b\le(Y+2)/A_0$ when
$A_0$ is the lower endpoint. The sum of areas is at most

$$
 (1+\eta)(Y+2)\sum_{Xe/Y<a<\sqrt{Y+2}}\frac1a
 \le (1+\eta)YL(3\lambda/2-1-z+o(1)).
$$

The $O_\eta(L)$ errors are negligible. Letting $\xi,\eta$ decrease
to zero proves (10).

Since each nonempty interval contributes at least once,
$D_e\ge T_e-H_e$. By the [rational calculation](checks/test_wide_divisors.py),
throughout the closed exponent range,

$$
 C(\lambda)P(\kappa)-V(z)>0.185,\qquad
 1-\frac{V(z)}{C(\lambda)P(\kappa)}>0.142.
$$

Use (8) with $\tau$ sufficiently small and divide the hit bound
by the lower bound on $T_e$ to get (1).

The same proof with $Y_e=(Xe)^{2/3}L^{12}$ yields
$D_e/T_e\to1$ outside $O_A(R/L^A)$ exceptions per block.
Indeed $3\lambda/2-1-z=18\log L/L$ tends to zero, the denominator
in (10) stays bounded away from zero, and (8) with a fixed small
$\tau$ still gives $T_e\gg M_e$. The ratio of divisor endpoints
is then $\gg L^3$.

## 6. A stronger aggregate estimate near the top of the band

For the larger exponent in (2), return to using $k$ as modulus
and take a common size ceiling. Set

$$
 \lambda=0.9781,\quad Y=X^\lambda,\quad
 \kappa=\log k/L,\quad z=\lambda-\kappa,\quad
 I=[7/15-1/20000,7/15].
$$

Here $z$ is the exponent of $Y/k$. Restrict to $z\in I$ and
$Y/L^{10}<t\le Y$. Then $X^z/L^{10}<e\le X^z$ lies in $W$,
$d<e<k$, and $5\lambda<3(1+1/5+z)$ with uniform slack.
Thus (5) holds even allowing the logarithmic factor and replacing
$Y$ by $Y+2$. The divisor interval has endpoint ratio
$\gg X^{3\lambda/2-1-z}/L^5\gg X^{0.00048}/L^5$.

For one sign use units $\mathfrak S Y/L^2$. The lower bound
for the supply is

$$
 C(\lambda)\int_I P(\kappa)\rho(z)\,dz+o(1).
$$

In fact the number of rough squarefree $e$ per $k$ before testing
$m$ is $(\rho(z)+o(1))Y/(kL)$ by summing primes and products of
two primes. Repeated factors in $t$ cost $O(Y/u)$ in total.
Sum over the prime pairs $c<d$ using the measure
$P(\kappa)\,d\kappa$ for $1/(cd)$ and apply (9) with $Y_0=Y$
and the lower sieve of Section 4. Inner boxes at the two fixed
exponent boundaries suffice by the continuity of the integral.

In the rectangle estimate now $X/k<a<\sqrt{Y+2}$, $b<k$, and
the two tests are on $ab$ and $e$. Use
$Z=X^{\lambda/2-3\kappa/4-\xi}$, with $\sqrt k Z^2=(Y/k)X^{-2\xi}$.
The harmonic length in the area bound is
$(\lambda/2-1+\kappa+o(1))L$. Sum over $k$ with the same
reciprocal measure. The errors remain negligible even summing
$1/k$ over all integers in range. Subtracting these hits and
adding the two signs gives

$$
 \liminf\frac{D_W-B}{\mathfrak S Y/L^2}\ge
 2\int_I P(\lambda-z)
 \left[C(\lambda)\rho(z)-
 \frac{9(3\lambda/2-1-z)}{(\lambda/2-3(\lambda-z)/4)^3}\right]dz
 >0.000022 .
$$

This proves (2). The $B$ in this formula is the full exception
count. Every exception is a miss, so every miss from this safe
subregion contributes to the difference. There is no subtraction
of an error of order $\mathcal N$ from a smaller main term.

## 7. Verification and remaining gap

[WideDivisors.lean](BitstringSieve/WideDivisors.lean) checks the
modulus lift, the interval geometry, the middle-prime and least-prime
tests, the equivalence in (3) for the two reverse hits, their
prime interval and simultaneous charge removal for two balanced
triples. It proves the sufficient scale test in (5) as well. It also checks the finite exceptional-set and proportion
arguments. The other factor-count cases in (4), the distribution
estimates and the asymptotic arguments are on paper.

The [certificate](checks/test_wide_divisors.py) uses 400 rational
cells in each of (1) and (2) and 1,000 in (6) and (7). It bounds
each positive numerator and denominator separately at the endpoints
and uses the [earlier logarithm bounds](checks/test_switched_semiprimes.py).
For (7), $f$ decreases and $G$ increases. To check the latter put
$w=1/3+h(2y-1)$, so
$G=(8h/3)\int_0^1 y/(w(1/2-w))\,dy$.
The derivative of $h/(w(1/2-w))$ has numerator
$(w-1/3)^2+1/18>0$ over the squared denominator.

The [scan](checks/scan_wide_divisors.py) and [data](checks/wide_divisors.csv)
use the whole range $t\le X$ and both signs. The column `safe`
uses only (5), whereas `credit` excludes just (3). The `room`
condition means that the open interval contains at least one integer.

| $x$ | Eligible | Misses | Misses with room | Reverse doubles | Removable |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 48 | 44 | 25 | 0 | 44 |
| $10^5$ | 444 | 417 | 253 | 0 | 417 |
| $10^6$ | 3,349 | 3,158 | 1,948 | 1 | 3,157 |
| $10^7$ | 26,455 | 24,552 | 16,048 | 6 | 24,546 |
| $10^8$ | 266,484 | 247,033 | 163,761 | 103 | 246,930 |

Run from `checks`. The test also independently factors the two
neighbors and checks (4) start by start at the first three cutoffs.

```sh
python3 -B test_wide_divisors.py
python3 -B scan_wide_divisors.py > reproduced.csv
diff wide_divisors.csv reproduced.csv
```

At full size $\lambda=1$ the width in (10) becomes $1/2-z$,
at least $1/30$ throughout $W$. Already at $z=7/15$ the upper
coefficient is $9/(30\cdot0.15^3)>88$, far above the lower
coefficient $C(1)P(8/15)$. The reverse-double estimate controls
the cost of sharing a charge, but gives no upper bound for
**single** hits.

### A sufficient target at full size

Let $Q_W=T_W-D_W$ count splits with at least one hit, once per
split, and let $J_W$ denote the integral in (6) before multiplication
by $C(1)$. Per sign, the old signed bound used $4J_W$ in this
region. Indeed the earlier narrow band $k\le X^{0.50233}$ meets
$W$ only at $t\le X^{0.50233+7/15}$, negligible on the
$\mathcal N$ scale. Thus the complement can retain the earlier
bound, with the upper linear sieve applied there directly. By
(4) the replacement is $Q_W+B$. The certificate gives
$4J_W>0.752$ and (7) costs less than $0.038$. In particular,

$$
 \left(\limsup Q_W/\mathcal N\le0.710\ \text{for each sign}\right)
 \quad\Longrightarrow\quad
 \limsup (S-E)/\mathcal N<2.879 ,
$$

where the right side combines signs. This would save more than
$2(0.752-0.710-0.038)=0.008$ in the
[earlier upper constant](ABSENT_DIVISORS.md#final-constants).
The premise remains to be proved. A possible next step is to
retain the condition that $(ab+\epsilon)/e$ is a product of two
primes in (10). The proof there drops this condition after
identifying the point.
