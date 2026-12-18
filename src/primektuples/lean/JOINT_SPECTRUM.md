# Common denominators in the shifted Gauss matrix

The [previous Gauss sum estimate](GAUSS_PAIR.md) treated the
sizes of the two coefficient vectors separately after splitting
off small coefficients. A large pairing requires both vectors
to concentrate on **the same denominators**. Counting how many
characters can be large on each such denominator gives two new
results.

* At shift two the rational arcs can be evaluated through
  **$X^{39/80}=X^{.4875}$** for the entire sample, including the
  original conditions on both $j$ and $f$.
* At **$d\asymp\sqrt X$** there is a power saving for the signed
  pairing if the primitive conductor on the $pqjf$ side lies in
  $[X^\epsilon,X^{.48}]$ or the one on the $ab\ell sr$ side lies
  in $[X^\epsilon,X^{.443}]$, for any fixed $\epsilon>0$.

The second result concerns parts of the character expansion on
complete sets of reduced numerators. It leaves the case of two
full conductors open. **The signed bound $.094$ remains open.**

The [subsequent relative phase calculation](RELATIVE_PHASE.md)
applies a complete numerator sum to the whole count and saves
a power on some families with both conductors equal to $d$.

## 1. Statements and conventions

Use the [original boxes and normalization](FORCED_PRIME.md#2-a-frequency-reduction-for-the-full-count).
Write $e(x)=\exp(2\pi i x)$, $L=\log X$ and

$$
 F(\alpha)=\sum_{ab\ell sr} e(\alpha ab\ell sr),\qquad
 T(\alpha)=\sum_{pqjf} e(\alpha pqjf),\qquad
 H_h=\lambda\int_{\mathbb R/\mathbb Z}
 F(\alpha)\overline{T(\alpha)}e(h\alpha)\,d\alpha ,
 \qquad \lambda=\frac L{\mathfrak S Y}\asymp L^2/X .
$$

All factors are prime except for the option $s=1$. The retained
dyadic boxes on the left have product range meeting
$[.45X,.65X]$. On the right keep the full $1.01$ mesh cells
with left endpoints $p_0,q_0,j_0$ and use the exact interval
$[.5X,.6X)/(p_0q_0j_0)$ for $f$. There are $L^{O(1)}$ boxes,
with independent factors in each, and bounded multiplicities.
The limiting length exponents to base $X$ satisfy

| Side | Variables | Exponents | Ranges |
|---|---|---|---|
| Left | $a,b,\ell$ | $A,B,E$ | $[.201,.202],[.203,.204],[.1929,.2]$ |
| Left | $s,r$ | $U,R$ | $\{0\}\cup[11/150,.1929],[.2,.404]$ |
| Right | $p,q,j$ | $P,Q,J$ | $[.205,.206],[.23,.24],[.25,.26]$ |
| Right | $f$ | $F_0$ | $[.294,.315]$ |

In particular $A+B+E+U+R=P+Q+J+F_0=1$. Taking closed
intervals here allows cells approaching their endpoints.

**Rational arcs.** Put $\theta=39/80$, $P_*=X^\theta$ and
take the arcs $|\alpha-a'/d|\le P_* /(dX)$ at reduced fractions
of denominator $d\le P_*$. They are disjoint for large $X$.
Write $\mathfrak m(P_*)$ for their complement. Then

$$
 \boxed{H_h-M_H=\lambda\int_{\mathfrak m(P_*)}
    F(\alpha)\overline{T(\alpha)}e(h\alpha)\,d\alpha+o(1).}
 \tag{1}
$$

This holds uniformly for even $|h|\le X^{1-\epsilon}$ with
$(h,d)\le2$ for all $d\le P_*$. At $h=2$ the left hand side
is exactly $\Delta(G_H)$. The [comparison mean](FORCED_PRIME.md#1-the-count-and-its-comparison-mean)
$M_H$ has limit between $.2199$ and $.2201$.

**Square-root denominators.** Take any subset of $d\asymp\sqrt X$.
On each denominator take an interval $I_d\subset[-C/X,C/X]$
independent of the numerator, for fixed $C$. Use the character
expansions in Section 2, writing $F_d',T_d'$ for selected parts.
For some $\delta>0$,

$$
 \sum_d\sum_{a'\bmod d}^{*}\int_{I_d}
 F_d'(a',\beta)\overline{T_d'(a',\beta)}
                e(2a'/d+2\beta)\,d\beta
       \ll X^{1-\delta} \tag{2}
$$

if either of the following restrictions holds throughout the pairing.

* The right conductor $k_T$ satisfies $X^\epsilon\le k_T\le X^{.48}$.
* The left conductor $k_F$ satisfies $X^\epsilon\le k_F\le X^{.443}$.

The opposite vector can be taken in full. Additional selections
on each side may depend on the denominator, box, removed primes
and character, independently of $a',\beta$. The union of the two
cases follows by splitting it disjointly. We sum over the arcs
with multiplicity if they overlap. For instance one can use
$\sqrt X\le d<2\sqrt X$ and $|\beta|\le1/(10X)$ without overlap.
An arbitrary cutoff in the numerator could destroy the final
Gauss sum. Equation (2) makes no such assertion.

## 2. Two counts for the same level of coefficients

Work with one pair of boxes and $D\le d<2D$. In (1) we first
treat $X^{.05}\le D\le P_*$. In (2) take $\theta=1/2$.
Put $V=\max(1,X^\theta/D)$, so $|\beta|\ll V/X$ in both
applications. Write $u$ for the limiting exponent of $D$.
We have $u\le\theta$ and $u+\theta\le1$.

### Removing factors of the denominator

Mark each prime position whose prime divides $d$. On the left,
first put aside terms with a repeated marked prime. Only $r=a$
or $r=b$ can cause this. In the squared norm summed over the arcs
the cost is at most

$$
 O(1)\sum_{\pi\ge X^{.2}\ {\rm prime}}
   \int_{\mathbb R/\mathbb Z}\left|
       \sum_{\pi^2\mid w} c_{w,\pi} e(w\alpha)\right|^2d\alpha
 \ll X\sum_{n\ge X^{.2}} n^{-2}\ll X^{.8}.
$$

Indeed $d$ has boundedly many such prime divisors. For each
$\pi$ use just the tuples with the specified repetition,
independent of $d$ once $\pi\mid d$. The coefficients are
bounded and the arcs have bounded overlap by fraction spacing.
This error can be paired with the whole right vector or any
selection in (2), of squared norm at most $X^{1+o(1)}$ by
Section 3. Use the left conductor restriction after putting
aside this error. Repetitions coprime to $d$ stay in the product.

Now the product $g$ of the marks is the gcd of the integer
with $d$. This includes $g=1$. Fixing $g$ determines the
marked primes up to boundedly many assignments. Expand the
phase of the remaining product $w$ on the units modulo $d/g$.
For a primitive character $\chi$ of conductor $k$ put $d=gkv$.
As in [the character expansion](GAUSS_PAIR.md#2-two-bounds-with-the-phase-intact),
the term has a lifted character in $a'$ and scalar of size

$$
 \frac{|\tau_{kv}|}{\varphi(kv)}
 \le\frac{\sqrt k}{\varphi(kv)}
 \le X^{o(1)}d^{-1/2}\sqrt{g/v}.
$$

Its remaining sum is $\sum_w c_w\chi(w)e(\beta gw)$.
The unmarked primes must be coprime to $gv$, a condition
independent of $k$ at fixed $g,v$. The character itself excludes
primes dividing $k$. Conversely these conditions reconstruct
the marked positions exactly. Write $G$ for the exponent of $g$
and $H$ for that of $gv$ on the left. On the right use $K$
in place of $H$. Thus the primitive conductor exponents are
$u-H$ and $u-K$.

### Simultaneous values in Mellin inversion

For an unmarked factor on scale $N_i=X^{a_i+o(1)}$ put

$$
 A_i(\chi,\tau)=\frac1{N_i}
       \sum_{\substack{\pi\ \text{in its prime interval}\\(\pi,gv)=1}}
                      \chi(\pi)\pi^{i\tau}.
$$

Use the factor 1 for $s=1$. Insert the smooth cutoff equal to
one on the product support as in [Mellin transfer](GAUSS_PAIR.md#mellin-transfer-without-a-power-loss).
For any measurable subset $B$ of the $\tau$ line the contribution
from that subset to the sum before the scalar has norm

$$
 \ll \frac{\sqrt X}{g}
        \left(\int_B \left|\prod_i A_i(\chi,\tau)\right|^2
                         d\tau\right)^{1/2}
 \quad\text{in } L^2(d\beta). \tag{3}
$$

Indeed the Mellin input is multiplied by $\mathbf1_B$ before
applying Plancherel first in $X\beta$ and then in $\log y$,
where $y=gw/X$ in the cutoff. The factor $(g/X)^{i\tau}$
has modulus one and $\prod N_i\asymp X/g$.

We describe the power saving argument by taking limits.
If there is no uniform power saving, take a sequence of
pairings of size at least $X^{1-o(1)}$. Subdivision into
$L^{O(1)}$ classes at any fixed number of steps preserves
this lower bound in some class by the triangle inequality.
Take subsequences so the finitely many bounded exponents
converge. All inequalities between exponents below refer
to these limits.

Truncate at $|\tau|\le X^2$ and split $1+|\tau|/V$ dyadically.
Beyond $C_1 V$ the kernel is $O_N(|\tau|^{-N})$ by integration
by parts for any $N$, with $C_1$ sufficiently large. Thus the
tail is negligible, and any class contributing at the indicated
size has $|\tau|\le V X^{o(1)}$. A fixed positive excess in the
exponent would save any power even after summing trivially over
all labels. Subdivide by the marks, dyadic $g,v$ and the dyadic
sizes of the individual $|A_i|$ **at the same $\tau$**. Values
below $X^{-100}$ in any factor are negligible by (3) and trivial
summation. Denote the selected sizes by $X^{-x_i/2+o(1)}$,
with $x_i\ge0$. Give a mark or the constant 1 the value $x_i=0$.
Use $S=\sum x_i$ on the left, and $T_0=\sum x_i$ on the right.

For one fixed class and denominator count one item for each
choice of $g,v$, assignment, primitive character and integer
unit interval in $\tau$ on which the class occurs. Merge all
pieces of the class in that interval into one measurable set.
The class may occupy a tiny part of the interval. Nonemptiness
suffices for the counting bound. For each $d$, there are at most
$X^{o(1)}$ choices of the divisor and assignment labels.

Finally group the common denominators dyadically by **both**
item counts. On a contributing group write the counts per
denominator as $X^{m+o(1)}$ on the left and $X^{n+o(1)}$ on
the right. Let $X^{z+o(1)}$ be the number of denominators
in this same group.

### Bounds for one modulus and for all moduli

For any fixed vector $b$ of nonnegative integer powers on
the unmarked factors, put $l_b=\sum b_i a_i$ and $q_b=\sum b_i x_i$.
Then on the left, with $y^+=\max(0,y)$,

$$
 \begin{aligned}
 m &\le q_b+(\theta-H-l_b)^+,\\
 z+m &\le H+q_b+(u+\theta-2H-l_b)^+ .
 \end{aligned} \tag{4}
$$

The same holds for $n,K$ on the right.

To prove this fix $g,v$ and an assignment. The monomial
$\prod A_i^{b_i}$ has length $N=X^{l_b+o(1)}$ and normalized
squared coefficient sum at most $X^{o(1)}/N$ by the divisor
bound. Its derivative has the same bound up to logarithms.
At a point of the selected class the **squared monomial** is
at least $X^{-q_b+o(1)}$. Taking separate suprema at different
points would not justify this step.

Sum the squared suprema of the monomial on unit intervals
by the one-dimensional Sobolev inequality applied to the
polynomial and its derivative. For time length $W=VX^{o(1)}$
the resulting bound over characters of one modulus is
$X^{o(1)}(1+kW/N)$. Indeed extend to all characters and use
orthogonality. Off-diagonal indices differ by a nonzero
multiple of $k$, and the integral for indices $i,j\asymp N$
is $O(N/|i-j|)$. Summing by differences costs at most
$O(N\log(2N))$ times the squared coefficient norm after the
character sum. For all primitive conductors $k\asymp D/(gv)$
the [hybrid large sieve in Bui and Heath-Brown, Section 3.3](https://arxiv.org/pdf/1302.5018#page=8)
gives $X^{o(1)}(1+(D/(gv))^2 W/N)$. The case $k=1$ also
follows from the single modulus calculation. For fixed $g,v$
a conductor specifies $d$. Summing over $g,v$ costs at most
$X^{H+o(1)}$ globally and $X^{o(1)}$ locally. This proves (4).

## 3. What a large pairing would require

Taking every unmarked factor once gives length exponent $1-G$.
Since $G\le H$ and $u+\theta\le1$, both positive parts in
(4) vanish. Hence

$$
 m\le S,\quad n\le T_0,\qquad
 z+m\le S+H,\quad z+n\le T_0+K. \tag{5}
$$

By (3) and the Gauss scalar the $L^2(d\beta)$ norm per left item
is at most $X^{(1-S-H-u)/2+o(1)}$. For a fixed character (3)
also bounds the squared norm for the union of its pieces by
this squared bound times the number of its items. The input
sets are disjoint. Orthogonality in $a'$ for fixed $g,v$ and
Cauchy–Schwarz over the divisor labels now bound the squared
norm over the entire group by

$$
 X^{1+z+m-S-H+o(1)}\le X^{1+o(1)}.
$$

This proves the asserted norm bound also for a selection on
one side alone, by grouping denominators using only that side.
For this upper bound the tail argument of Section 2 applies
to a sequence violating it. Applying Cauchy–Schwarz to the
pairing, both inequalities in the second pair of (5) must
therefore be equalities to avoid a power saving.

There is a second necessary condition. For each item pair
keep the sum over reduced numerators intact. It has absolute
value at most $\sqrt{2d}$ by [the shifted Gauss bound](GAUSS_PAIR.md#2-two-bounds-with-the-phase-intact),
since $(h,d)\le2$. Cauchy–Schwarz in $\beta$ for each pair and
absolute summation over pairs give the upper bound

$$
 X^{1+z+m+n-(S+T_0+H+K)/2-u/2+o(1)}.
$$

Substitution of the two equalities makes this
$X^{1+(m+n-u)/2+o(1)}$. In particular a failure of power saving
requires all three conditions

$$
 \boxed{z+m=S+H,\qquad z+n=T_0+K,\qquad m+n\ge u.} \tag{6}
$$

The common $z$ is essential. For example, from $m\le 2S/5+c$
and $n\le2x_f$ the first two conditions give

$$
 m+n\le\frac53 c+\frac23(T_0+x_f+K). \tag{7}
$$

Indeed express $m+n$ first as $2m+T_0+K-S-H$ and then as
$2n+S+H-T_0-K$. Weight these identities by $5/6$ and $1/6$,
respectively, and drop $-2H/3$.

## 4. Restrictions from the two products

After (6) the global inequality in (4) becomes

$$
 S\le q_b+(u+\theta-2H-l_b)^+ . \tag{8}
$$

There is a corresponding inequality for $T_0,K$.

### Exchanging factors on the left

Start with the full product. Replace one block $I$ by a second
copy of a disjoint block $J'$. Put $a_I=\sum_{i\in I}a_i$ and
$x_I=\sum_{i\in I}x_i$. Omitting the marked positions from
the new monomial costs at most $2G$ in its length, while the
marked $x_i$ are zero. Thus (8) implies

$$
 x_I-x_{J'}\le (u+\theta-1+a_I-a_{J'})^+ . \tag{9}
$$

For unmarked products one may also keep the $-2H$ inside
the positive part. The length differences satisfy

$$
 0<A+B-(U+R)\le.012,\qquad
 B-A\le.003,\qquad B-E\le.0111 .
$$

At $u+\theta\le.975$ applying (9) in both directions gives

$$
 x_a=x_b=x_\ell=x,\qquad x_s+x_r=2x,\qquad S=5x .
 \tag{10}
$$

Use the fourth power of $b$ in (8) and its square in the
local inequality (4). At $\theta=.4875$ this gives

$$
 x\le(u+.4875-.812)^+,\qquad
 m\le2x+.0815=\tfrac25 S+.0815,\qquad m<u . \tag{11}
$$

If $b$ is marked then $S=m=0$. Otherwise the last inequality
follows from $m\le5x$ for $u\le.3245$ and
$m\le2u-.5675$ for $.3245<u\le.4875$.

At $u=\theta=.5$ we still have, with $x=x_b$,

$$
 x-x_a\le.003,\quad x-x_\ell\le.0111,\quad
 2x-x_s-x_r\le 2B-(U+R)\le.014 .
$$

For the third inequality add $x-x_a\le B-A$ to the exchange
of $ab$ for $sr$. If $b$ is marked, (9) gives
$x_a=x_\ell=0$ and $x_s+x_r\le x_a+x_b=0$. Thus in every case

$$
 5x\le S+.0281,\qquad
 m\le2x+.094\le\tfrac25 S+.11. \tag{12}
$$

### Overlapping powers on the right

Set $y=u+\theta-2K$. We will use the following bounds for
$y\le.975$.

$$
 n\le2x_f,\qquad
 .093(T_0+x_f)\le.513(y-.882)^+. \tag{13}
$$

First deal with marked primes, even allowing $u+\theta=1$.
If one is marked, let its exponent be $G_T$ and order the
other three by increasing length. The two shorter cubes
have length exponent at least $.615>1-2G_T$. The largest
square has exponent at least $1-2G_T$ because the two shorter
exponents sum to at most $.5$. Applying (8) gives
$T_0\le 3x_i,3x_j,2x_k$ for these three positions respectively.
The sum of reciprocal powers exceeds one, forcing $T_0=0$.
With two marks, $1-2G_T\le.13$, so each remaining single factor
suffices and again $T_0=0$. Three marks cannot fit. In either
case $n=0$ by (5).

With no marks the local bound for $f^2$ gives $n\le2x_f$.
For the second bound, use the following nonnegative linear
combinations of the right-hand version of (8). Each four-digit
word denotes powers in order $p,q,j,f$.

| Range | Monomials with weights | Maximum cost at $y=.975$ |
|---|---|---:|
| $J\le.2535$ | $5(0003),12(0220),8(1201),16(2011)$ | $.5125$ |
| $J\ge.2535$ | $5(0003),16(1030),24(1201),4(2002)$ | $.5045$ |

In both rows $\sum_b w_b(T_0-q_b)=T_0+x_f$. The cost
$\sum_b w_b(y-l_b)^+$ is zero through $.882$. At $.975$ it is
convex in $(P,Q,J)$ after substituting $F_0=1-P-Q-J$, so the
eight corners of each box suffice for the displayed maxima.
Interpolation in $y$ with the common upper bound $.513$ proves
(13).

## 5. Evaluating the arcs through $X^{39/80}$

Take $\theta=.4875$ and $.05\le u\le\theta$. If $y\le.882$,
(13) implies $n=0$, so (11) contradicts (6). Otherwise combine
(7), (11) and (13) to obtain

$$
 m+n-u\le
 \frac53(.0815)+\frac23
 \left(\frac{.513}{.093}(u+.4875-2K-.882)+K\right)-u .
$$

This decreases with $K$ and increases with $u$. Its maximum
at $K=0,u=.4875$ is $-29/3000$. This again contradicts (6).
The subsequence argument therefore gives a uniform power saving
on these blocks. The margin here is for the limiting constraints
under equality of both energies. It is not a claimed exponent
of saving in the integral.

For completeness the two shorter ranges are as follows.

* For $d\le L^{K_1}$ use [the small denominator calculation](FORCED_PRIME.md#3-small-denominators-and-the-main-term).
  On the centers $X|\beta|\le L^{B_1}$ the main term is
  unchanged. On the rest take the Mellin cutoff $X^{.51}$,
  larger by a power than $X^\theta$ and smaller by a power
  than the remaining lengths $\gg X^{.596}$ after extracting
  $r$ or $f$. The same twisted prime estimate and mean square
  give arbitrary logarithmic saving for large enough $B_1$.
* For $L^{K_1}<d<X^{.05}$ every prime exceeds the denominator.
  Use [the moment estimate and split](GAUSS_PAIR.md#3-a-moment-below-two-for-the-normalized-norms)
  on **both** sides with the four separate cubes of $a,b,\ell,r$
  and $p,q,j,f$, bounding $s$ trivially. Each cube has exponent
  at least $.5787>.05+.4875$, so the hybrid length $DP_*$
  fits. The moment order is $3/2$ with only logarithmic loss.
  For the normalized norms there, splitting at $D^{-1/27}$
  bounds the small square sum by $L^{O(1)}D^{-1/54}$ and the
  large absolute sum by $L^{O(1)}D^{1/54}$ for each $g,v$.
  The small parts save a power of $D$ in norm by orthogonality.
  For the two large parts the shifted matrix entries cost
  $X L^{O(1)}D^{-1/2+2/54+\xi}$ in total, by equations (4)
  and (12) of that calculation. The divisor loss $\xi>0$
  can be taken arbitrarily small.

Choose $K_1$ large, then $B_1$ large depending on it. Summing
over blocks and boxes leaves $o(X/L^2)$ outside the centers
within the rational arcs. This proves (1).

## 6. The actual square-root scale

Here $u=\theta=.5$. We prove (2) by excluding (6) in each
asserted conductor range.

### Restricting the right conductor

We have $.02\le K\le.5-\epsilon$. For $K\le.47$,
$y=1-2K\le.96$ and (13) gives

$$
 T_0+x_f+K\le K+\frac{.513}{.093}(1-2K-.882)^+\le.47
$$

by convexity and the two endpoints. Thus (7) and (12) give
$m+n\le 5(.11)/3+2(.47)/3=149/300<1/2$.

For $.47<K<.5$ we have $T_0=n=0$. Hence $m\ge.5$ would be
necessary. Counting characters and unit intervals directly
gives $m\le.5-H$ since $V=X^{o(1)}$. This forces $H=0$,
so there are no marks on the left. Apply (4) to each prime
separately, counting $s=1$ as length exponent zero if present.
The sum gives $5m\le S+1.5$, hence $S\ge1$. But $z=K<.5$
and $m=.5$, contradicting $z+m=S+H$.

### Restricting the left conductor

Now $.057\le H\le.5-\epsilon$. On the right the four local
single-factor bounds and the four local square bounds in (4)
give two different estimates,

$$
 3n\le1+z-K,\qquad n\le z+.065. \tag{14}
$$

Indeed $4n\le T_0+1$ from the singles, and
$4n\le2T_0+.09+.04$ from the squares. Use $T_0=z+n-K$.
Both estimates also hold for marked products since then $n=0$.
The second inequality and (6) would require $S+H\ge.435$.

Suppose first $H\le.407$. If no prime is marked, the extra
$-2H$ in (9) gives (10) even at the center. The fourth power
of $b$ gives $x\le(.188-2H)^+$. Hence
$S+H\le5(.188-2H)^++H<.435$ on $[.057,.407]$.

With a mark we have $H\ge11/150>.073$. For $x=x_b$ use (12)
and the fourth and second powers of $b$ in (8). This gives

$$
 5x\le S+.0281,\qquad
 S\le4x+(.188-2H)^+,\qquad S\le2x+(.594-2H)^+.
$$

These hold also when $b$ is marked since then $S=0$. On
$[.073,.32]$ the first two imply
$S+H\le4(.0281)+5(.188-2H)^++H<.435$ by the endpoints.
On $[.32,.407]$ the first and third give
$S+H\le2(.0281)/3+H<.435$.

Finally if $.407<H<.5$, then $1-2H<.186$. At least two of
$a,b,\ell,r$ are unmarked since any three have total exponent
above $.5$. Each of these two alone has length exponent above
$.186$. Applying (8) to each forces $S=0$. Now $m=0,z=H$
and the first inequality of (14) gives $n<.5$. This completes
the proof of (2).

## 7. The remaining correlation

Every frequency left in (1) has a reduced approximant with

$$
 X^{39/80}<d\le\lceil X^{41/80}\rceil,\qquad
 |\alpha-a'/d|\le1/d^2 ,
$$

by Dirichlet approximation at $\lceil X^{41/80}\rceil$.
The bound still needed is

$$
 \limsup_{X\to\infty}\lambda\operatorname{Re}
     \int_{\mathfrak m(P_*)}F(\alpha)\overline{T(\alpha)}
                             e(2\alpha)\,d\alpha\le.094 .
$$

Equation (2) applies inside this integral. For example take
the disjoint arcs specified after (2). All lie in the complement
in (1), since their distances from a reduced center with
$d_0\le P_*$ are at least $1/(d d_0)$ before allowing for the
widths, and $dP_*/X+d d_0/(10X)=o(1)$. On these arcs discard
both conductor ranges of (2) at normalized cost $o(1)$.
Also discard pairs with both conductors below $X^\epsilon$
for $\epsilon<.1$, since then $m+n\le2\epsilon$ by direct
counting. Thus one need only keep

* $k_F>X^{.443}$ and $k_T>X^{.48}$, or
* one conductor below $X^\epsilon$ and the other above
  $X^{.5-2\epsilon}$.

For the second line the omitted mixed pairs have
$m+n\le.5-\epsilon$. These cuts can all be made by finitely
many separate restrictions on the two vectors. The rest of
the complementary integral outside the selected arcs remains.

There is a specific limitation to the argument. At full
conductors, set $H=K=0$, $z=m=n=.5$ and $x_i=a_i$ on both
sides. Then $S=T_0=1$, and **every** monomial inequality (4)
holds since $q_b=l_b$. Both energies saturate and (6) is
consistent. This is the scale of square-root cancellation in
each prime polynomial separately. Further progress here needs
information beyond these size estimates, for instance on the
phases of the paired character products at full conductor.

### Other shifts

In the [bilinear estimate on the complement](FORCED_PRIME.md#5-what-can-be-proved-on-the-complement)
use $(qj)(pf)$ on the right. The two length exponents lie in
$[.48,.52]$, so $\sup_{\mathfrak m(P_*)}|T|^2\ll X^{2-.48}L^{O(1)}$.
The shorter product can have exponent $.48$, which limits the
gain from the new denominator range. Bessel with
$\int |F|^2\ll X$ bounds the sum of squares of the normalized
complementary coefficients by $X^{.52}L^{O(1)}$. In particular
for any fixed $.52<\sigma<1$ and $\delta_0>0$, all but
$O_{\delta_0}(X^{.52}L^{O(1)})$ of the primes
$p'\in[X^\sigma,2X^\sigma]$ satisfy $|H_{2p'}-M_H|\le\delta_0$
by (1). This gives no individual bound at shift two.

## 8. Verification

[JointSpectrum.lean](BitstringSieve/JointSpectrum.lean) contains
24 proofs of finite inequalities, including the two moment
combinations, endpoint bounds, the shared-denominator
calculation and the contradictions for both conductor ranges.
The character estimates, Mellin decomposition, passage to
limiting exponents and asymptotic conclusions are mathematical
arguments in this note. They have not been formalized in Lean.

[The independent checks](checks/test_joint_spectrum.py) use
rational arithmetic for the length ranges, marked subsets,
weighted inequalities and margins. They also compare two
finite constructions of the character components grouped by
primitive conductor, including repeated prime factors.
