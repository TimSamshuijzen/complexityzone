# Removing large prime factors from the largest divisor

This argument applies to the **full signed remainder**
for every fixed admissible pattern. It handles very unequal
ranges even if both divisors are far beyond the
[central square](ROUGH_INVERSE.md#1-what-is-left-at-gap-two).
It gives two possible replacements of the coefficient at
the largest divisor. For gap two, order the Möbius
arguments as $d>e$ in either orientation. One may
make the following replacement on **the entire sum**.
$$
         \mu(d)\mu(e)\quad\longmapsto\quad
          2\mathbf1_{\mu(d)=1}\mu(e).                            \tag{1}
$$
Thus the larger argument can always be taken composite.
Alternatively, the second replacement excludes both
a prime $d$ and every prime factor of $d$ exceeding
$\sqrt X\,Q$, with $Q=X^{o(1)}$. These are changes
of weights. There is no assertion that the discarded
prime terms by themselves are small.

The [simultaneous replacement](TWO_COMPOSITE_DIVISORS.md)
goes further at gap two. It removes primes at **both**
positions and evaluates the additional product of
the two changes.

The proof uses progression counts, the
[Weil estimate for Kloosterman sums](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf)
and the [large sieve for characters](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=14).
The [Lean file](BitstringSieve/DominantDivisor.lean)
verifies the large-prime cancellation, the two cutoff
tests and some of the size inequalities. The estimates
of sums are mathematical arguments outside Lean.

## 1. Replacement on the entire remainder

Keep the notation and the retained starts of
[the one-scale comparison](ROUGH_INVERSE.md#2-a-comparison-on-one-scale-for-general-patterns).
In particular $H$ has $k\ge2$ offsets, $L=\log X$,
$Y=\exp(\sqrt L)$, $m_i=n+i$ for $X<n\le2X$,
and $\prod_{i\in H}m_i$ is squarefree and free of
primes through $Y$. Put
$$
      J=\lfloor L^{1/4}\rfloor,\qquad Z=Y^J,\qquad
      Q=Z^2,\qquad r=0.49 .
$$
For each $d_i\mid m_i$ take the signed weight
$\prod_i(\mu(d_i)\log(m_i/d_i))$. The remainder
$\mathcal T_H$ in that comparison is the sum with
$$
       \prod_i d_i>X^{2r},\qquad
       \prod_{j\ne i}d_j>X^r\quad\text{for every }i.             \tag{2}
$$
Let $i$ be the position of the largest divisor $d=d_i$
and put $E=\prod_{j\ne i}d_j$. The position is unique
since $d>1$ and different members are coprime. A list
with this choice of $i$ satisfies (2) precisely when
$$
                  E>X^r,\qquad dE>X^{2r}.
$$
Indeed, dropping the largest divisor gives the
smallest remaining product. Write $e=d_j$ for the
second largest divisor and $F=E/e$. It too has a
unique position since $e\ge E^{1/(k-1)}>1$.
Define the threshold
$$
                  W=QF\min(e,\sqrt X).
$$

In the summand we may replace **just the Möbius
coefficient on $d$** by
$$
   \mu(d)+\sum_{\substack{bc=d,\ b<c\\
                    c>W\ \text{or}\ b E^{3/2}\le X/Q^3}} f_i(b)
                                                                    \tag{3}
$$
for arbitrary $f_i$ of modulus at most a fixed power
of the divisor function. The coefficient may vary
with $X$ and the chosen position. A factorization
passing both tests is counted only once.
All other weights and conditions stay in force.
For every fixed $A>0$ the change is $O_{H,A}(X/L^A)$,
with dependence also on the divisor bound. The
assertion includes the sum of absolute changes
**after grouping by $i,b$**, by choosing phases for
these groups. One can retain a fixed number of interval
restrictions on the individual divisors.

Here are two useful specializations.

* Take $f_i=\mathbf1_{b=1}$. On
  $d>W$ or $E\le X^{2/3}/Q^2$ the new coefficient
  is $\mu(d)+1=2\mathbf1_{\mu(d)=1}$. Elsewhere it
  is $\mu(d)$. Using the negative of $f_i$ selects
  the opposite sign instead. The signs on the
  remaining positions have been kept.
* Take $f_i=\mu*\mu$ (Dirichlet convolution).
  Write $d=p s$ with a prime $p>s$. Then (3) is
  **zero** whenever
  $$
           p>W\quad\text{or}\quad s E^{3/2}\le X/Q^3.             \tag{4}
  $$
  In fact the selected $b$ are exactly the divisors
  of $s$. Every such $b$ passes since $c\ge p$ and
  $b\le s$. A divisor of $d$ outside this list contains
  $p$ so fails $b<c$. Now
  $\sum_{b\mid s}(\mu*\mu)(b)=\mu(s)=-\mu(d)$.
  This is [`corrected_zero`](BitstringSieve/DominantDivisor.lean).
  In particular one may retain only
  $$
       P^+(d)\le\max\!\left(\sqrt d,\,
                    \min\!\left(W,\frac{d Q^3}{X}E^{3/2}\right)\right)
  $$
  with the new weights. Equality at the inner second
  threshold is harmless since the weight then vanishes
  if $p>s$.

For a pair, $E=e$ and $F=1$. If $d\le W$ then
$e\le d\le Q\sqrt X\le X^{2/3}/Q^2$ since eventually
$Q^9\le\sqrt X$. This proves (1) with the first choice
and excludes every prime argument $d$ with the second.
See [pair_coverage](BitstringSieve/DominantDivisor.lean).
As $d\le3X$ the bound on $P^+(d)$ is always at most
$Q\sqrt X$ for large $X$.
For instance if $E\asymp X^{0.55}$ and $d\asymp X^{0.60}$,
the second choice excludes every prime factor of $d$
above $X^{0.425+o(1)}$. If $E\asymp X^{0.72}$ and
$d\asymp X^{0.90}$, it excludes those above
$X^{0.50+o(1)}$. The first example uses the second
test in (4), the second uses the first.

For more positions, a surviving prime $d$ requires
$X^{2/3}/Q^2<E=eF\le Q\sqrt X F^2$, hence
$F>X^{1/12}/Q^{3/2}$. If $e\le\sqrt X$, the stronger
bound $F>X^{1/6}/Q^2$ follows directly.

## 2. The switch when the other divisors have small product

It suffices to show that the extra sum in (3)
is negligible. First handle $e\le\sqrt X$, where
$W=QE$. Split the condition into $c>QE$ and the
disjoint case
$$
              c\le QE,\qquad b E^{3/2}\le X/Q^3 .                \tag{5}
$$
Use the small-prime expansion from
[Section 2.1 of the one-scale comparison](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
First remove the squarefree restriction at negligible
cost and explicitly keep the factors specified in
each case rough. Then replace the rough-start test by the sum over
markers $z\le Z$ with at most $J$ small primes, with
coefficient $\mu(z)$. Each marker gives at most
$k^{\omega(z)}$ choices of root. We use throughout
the divisor moments and the exceptional-set estimate
of that section. All inserted weights, including
the multiplicity of the extra factorization in (3),
are bounded by divisor powers and log powers.

For $c>QE$ write $m_i=abc$ and fix $a,b$ together
with all other divisors $d_j$. Since $bc>E$, the
position $i$ is automatically the largest and the
only condition from (2) is $E>X^r$. In this case
keep $a,b,d_j$ explicitly rough. There is no need
to test $c$ separately because it is a factor of the
member being sifted. The two inequalities $b<c$
and $c>QE$ give interval conditions on the start.
For any nonempty interval
$$
              abE\le 3X/Q .
$$
One root assignment for $z$ gives a single progression
modulo $abEz$ with the conditions $ab\mid m_i$,
$d_j\mid m_j$. Here and below the rough factors on
different members must be pairwise coprime, since
$Y$ exceeds all offset differences. Incompatible
lists are discarded and the marker is coprime to
all rough factors.

Replace the progression count by its integral with
density $1/(abEz)$. For interval counts the total
rounding cost is
$$
             \ll (X/Q) Z L^{O_H(1)} ,
$$
since the number of ordered factorizations of a
fixed product is bounded by a fixed divisor power.
Log weights are included by partial summation.
This saves every log power. It is the advantage
of fixing the cofactor $a$ when $c$ is large.

The model sum is negligible also. Remove coprimality
conditions between distinct rough positions at cost
$\ll X L^{O_H(1)}\sum_{p>Y}p^{-2}$ by the harmonic
sums, and bound the absolute harmonic sum of markers
including their root choices by a fixed log power.
At each integration point $x$ use $c=(x+i)/(ab)$.
In $E>X^r$ some $d_j>X^{r/(k-1)}$. Partition by
the first such position in a fixed order. With
everything else fixed, the restrictions on $d_j$
give an interval (in particular $E<c/Q$ and all
the other divisors are at most $\sqrt X$).
Its coefficient contains
$$
               \frac{M(d_j)}{d_j}\log((x+j)/d_j),\qquad
         M(m)=\mu(m)\mathbf1_{P^-(m)>Y}.
$$
Use [the signed harmonic estimate](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
on that interval. All other sums cost fixed powers
of $L$. This proves the first case.

## 3. The second test

Here we count an inverse congruence with an arbitrary
unit class at the large primes. This is what allows
the argument to use all the other divisors together,
even for a pattern with many offsets.

### 3.1. A rectangle estimate

Let $q=Ez$, $(E,z)=1$ and $(t,E)=1$, without any
restriction on $(t,z)$. For intervals $I_1,I_2$
with $I_2$ of length at most $C$, count pairs
$$
      a\in I_1,\quad b'\in I_2,\quad
      (b',q)=1,\quad ab'\equiv t\bmod q .
$$
The result is
$$
 \frac{|I_1|}q\#\{b'\in I_2:(b',q)=1\}
   +O\!\left(\tau(q)^{O(1)}\log^2(2q)
                     \sqrt E\,(z+C/E)\right),                    \tag{6}
$$
where $|I_1|$ denotes interval length.

Use finite additive Fourier inversion on $a$.
The zero term has the integer count in place of
$|I_1|$ with rounding cost $O((1+C)/q)$.
For a nonzero frequency $j$ the coefficient of
the $a$ interval after division by $q$ is bounded
by $O(1/\min(j,q-j))$. In the $b'$ variable split
off whole periods and complete the last interval.
The [Weil bound](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf)
as in [the earlier completion](ROUGH_INVERSE.md#3-the-inverse-sum-input)
gives an inverse-sum bound
$$
       \ll \tau(q)\log(2q)(1+C/q)\sqrt{q(jt,q)}.
$$
Since $(jt,q)\le z(j,E)$, sum using
$\sum_{j\le q}(j,E)^{1/2}/j\ll\tau(E)\log(2q)$.
This proves (6). In particular the error does not
grow with the length of $I_1$.

### 3.2. Applying the estimate

Fix the other divisors, $b$, and one root assignment
of the marker $z$. In this orientation keep $b,c,d_j$
explicitly rough, so the progression on $m_i=abc$
has modulus $q=Ez$ with $(bc,q)=1$. Its class is
a unit modulo $E$ since it reduces to the nonzero
offset differences $i-j$ modulo $d_j$. It may be
a nonunit modulo $z$. All the restrictions on $c$
give an interval once the list and $b$ are fixed:
these include $c>b$, $c\le QE$, $bc>d_j$ for every
$j\ne i$, and $bcE>X^{2r}$.

To leave $c$ free, expand its own roughness by the
same short sum on markers $h\mid c$, $h\le Z$.
Keep $(c,q)=1$ explicitly. This second expansion
costs a negligible error as in
[the free-variable calculation](QUARTER_FACTORS.md#22-a-short-factor-and-a-free-factor).
A changed term has $J$ distinct small primes on
$m_i$, even if the outer sieve was already expanded.
For the harmonic model use the corresponding bound
on $\sum 1/c$ before restoring this expansion there.
Put $c=h b'$. Now (6) applies with $t$ the prescribed
class times the inverse of $bh$ modulo $q$, and
$C\le QE/h$. Its main term is exactly the desired
density $1/(bcEz)$ in the start variable when
integrating $a=m_i/(bc)$ at fixed $c$.

Here are details on the interval geometry in this
last assertion. The range of $a$ varies with $c$
through $X<abc-i\le2X$. Split $c$ into intervals
of ratio at most $1+L^{-B}$ and use the common
inner interval on $a$ in each. There are $O(L^{B+1})$
pieces. The omitted starts are confined to the two
endpoint strips of total length $O(1+X/L^B)$.
For all coefficients and marker choices combined,
Cauchy and the divisor moments make the loss negligible
to any prescribed precision by first choosing $B$
large. The harmonic model loses at most
$O(XL^{O_H(1)-B})$ by direct integration. Within
each rectangle apply partial summation to the logs.
They are products of $\log a$ and factors
$\log((abc+j-i)/d_j)$. Their scaled first and mixed
derivatives in $a,c$ are bounded by fixed log powers
since $abc\asymp X$. This justifies using (6) on
subrectangles with the continuous integral in $a$
and the discrete sum in $c$ in the main term.

Each error in (6) now costs
$\ll\tau(Ez)^{O(1)} L^{O(1)}\sqrt E\,Q$.
For given $E$ there are $\tau(E)^{O_H(1)}$ lists
of the other divisors. Including the interval count,
both sets of markers, their root choices and all
divisor-bounded coefficients, the total is
$$
 \ll Q Z^2 L^{O_{H,B}(1)}
       \sum_{E\le3X}\tau(E)^{O_H(1)}\sqrt E
                    \frac{X}{Q^3 E^{3/2}}
 \ll \frac XQ L^{O_{H,B}(1)} .                                   \tag{7}
$$
Here $\sum_{b\le T'}|f_i(b)|\ll T' L^{O(1)}$ for
$T'=X/(Q^3 E^{3/2})$, and $Z^2=Q$. Thus the rounding
and inverse-sum errors save every log power.

### 3.3. The model

Restore $R(c)$ and remove the coprimality conditions
as before. With $b,c$ fixed the log at the largest
position is $\log((x+i)/(bc))$. The other divisors
satisfy
$$
  E>\max(X^r,X^{2r}/(bc)),\quad E\ge c/Q,\quad
  E\le(X/(b Q^3))^{2/3},\quad d_j<bc\quad(j\ne i).
$$
Thus the same partition by a large $d_j$ as in
Section 2 gives an interval for the signed harmonic
sum, with the additional upper bound $\sqrt X$.
This finishes the case $e\le\sqrt X$.

## 4. Switching both cofactors when the second divisor exceeds the square root

Now $e>\sqrt X$ and $W=QF\sqrt X$. For the part
$c\le W$, $bE^{3/2}\le X/Q^3$, Section 3 applies
unchanged to the errors since $W\le QE$. For the
model, fix the second position $j$ and all divisors
other than $e$ as well as $b,c$. The bound $c\le W$
is independent of $e$, and $e>\sqrt X$ and $e>d_l$
for $l\ne i,j$ are additional lower bounds. The
harmonic cancellation applies directly to $e$.

For $c>W$ the point is to **keep both factors of
$m_j$ together** in a progression while fixing only
two factors of $m_i$. We first give the estimate
needed in this orientation.

### 4.1. A signed estimate for products in progressions

Put $R(t)=\mathbf1_{P^-(t)>Y}$, so $M=\mu R$.
Take dyadic intervals $e\asymp N$, $y\asymp C$
with $NC\asymp X$, $N\ge X^{0.49}/2$ and $C\ge Y/2$.
For any fixed $D\ge0$ and $A>0$,
$$
 \sum_{q\le 3\sqrt X/Z}\tau(q)^D
 \max_{\substack{(w,q)=1\\I,K,U}}
 \left|\sum_{\substack{e\in I,\ y\in K,\ ey\in U\\ey\equiv w\bmod q}}
            M(e)R(y)\right| \ll_{D,A} X/L^A .                   \tag{8}
$$
The intervals $I,K$ are inside the two blocks and
$U$ is any interval. All maxima are inside the sum.
There is no main term because one factor is signed.

It suffices to prove the result without $\tau(q)^D$.
In fact the maximum is trivially at most
$\sum_{m\ll X,\ m\equiv w\bmod q}\tau(m)\ll XL/q$.
Pair each divisor with its complement and count
multiples of each divisor up to $O(\sqrt X)$ in the
unit class, with error $O(\sqrt X)$ in total per
modulus. Use Cauchy with the unweighted result and
this bound summed with $\tau(q)^{2D}$.

Expand by characters modulo $q$, with factor
$1/\varphi(q)$. Choose $B$ large in terms of the
desired saving. For characters of conductor at most
$L^B$ sum first over $e$ for each $y$. Uniformly for
subintervals of the block, for any fixed $D'>0$,
$$
                 \sum_e M(e)\chi(e)\ll_{B,D'} N/L^{D'} .         \tag{9}
$$
Replacing $\chi$ by its inducing primitive character
costs $O(L(N/Y+1))$ since only primes above $Y$
dividing $q$ matter. For conductor one use
[the signed harmonic estimate](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
and partial summation. For a nonprincipal primitive
character, write $e=p l$ with $p$ the largest prime
of the squarefree input. At each rough squarefree
$l$, the coefficient is $-\mu(l)$ and $p$ runs in
an interval above $Y$ and $P^+(l)$ (use $P^+(1)=1$).
Apply [Siegel–Walfisz for primes](https://wrap.warwick.ac.uk/id/eprint/193926/1/WRAP_Theses_Szabo_2024.pdf#page=26)
at both endpoints. Since $L^B\le(\log Y)^{2B}$ this
gives arbitrary log saving relative to $N/l$, even
after summing over the residue classes for the
character and then harmonically over $l$. This proves
(9). There are $O(L^{2B})$ such characters per
modulus and $\sum_{q\ll X}1/\varphi(q)\ll L^{O(1)}$.
Take $D'$ large after $B$.

For larger conductors separate the interval tests by
finite Fourier inversion. For $e,y$ individually use
cyclic groups of order greater than the respective
block endpoints, of size $O(X)$. For the product
test use the integer
$$
      \lfloor X^5\log e\rfloor+\lfloor X^5\log y\rfloor
$$
in a cyclic group of order $\lceil 10 X^5 L\rceil$.
The test $ey\le H$ at a positive integer endpoint
$H\ll X$ is exact by comparison with
$\lfloor X^5\log(H+1/2)\rfloor$, since the separation
before rounding is $\gg X^4$. Trivial endpoints may
be omitted. Each normalized interval coefficient
is bounded uniformly in the endpoints by
$O(1/(1+|j|))$ for the least absolute frequency $j$.
Thus after taking absolute values there are only
$O(L^3)$ total Fourier weights. For each frequency
triple the phases on the two factors are separate
and independent of $q$ and the endpoints.

Write $q=m r'$ where $r'$ is the primitive conductor
and $T<r'\le2T$, $T\ge L^B$. For fixed $m$ absorb
$(e,m)=(y,m)=1$ into the two sequences. They are
bounded by one. Cauchy and the
[multiplicative large sieve](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=14)
give the bound
$$
  \sum_{r'\asymp T}\sum_{\chi\bmod r'}^{*}
    \left|\sum_e u_e\chi(e)\right|
    \left|\sum_y v_y\chi(y)\right|
   \ll \sqrt{NC(N+T^2)(C+T^2)}
$$
on the primitive character sums, including any
subcollection. Use $1/\varphi(mr')\ll L^{O(1)}/(mT)$
and sum over $m$ harmonically. Relative to $X$ the
cost per conductor block, including Fourier weights,
is bounded by
$$
   L^{O(1)}\left(1/T+1/\sqrt C+1/\sqrt N+T/\sqrt X\right).
$$
Here $T\le3\sqrt X/Z$ and $C\ge Y/2$. This proves
(8) on choosing $B$ sufficiently large. The proof
needs no uniformity as $B$ varies with $X$.

### 4.2. Applying the estimate

Write $a=m_i/d$, $y=m_j/e$, $h=i-j$, so
$$
                 ey+h=abc,\qquad abF<3\sqrt X/Q .                \tag{10}
$$
The second bound follows from $c>QF\sqrt X$.
In particular $b<c$ automatically. The conditions
in (2) follow from $d>e>\sqrt X$. Terms with $y=1$
have zero log weight. Explicitly keep $a,b,e,y$ and
the remaining divisors rough, so $y>Y$. Equality
$y=a$ is impossible since then $y\mid h$. Thus
$$
                       d>e\quad\Longleftrightarrow\quad y>a
$$
by $|ad-ye|=|h|<e$, as checked by
[order_switch](BitstringSieve/DominantDivisor.lean).
This exact order comparison avoids a diagonal error.

Remove squarefreeness and apply the short marker
expansion of Section 2 only on the positions other
than $j$. The product $ey$ is already rough by
construction. Fix $a,b$, the remaining list of
product $F$, and a marker $z$ with its root.
The divisibilities on the other positions, including
$ab\mid m_i$, put $ey$ in a single class modulo
$$
                       q=abFz<3\sqrt X/Z .
$$
The class is a unit modulo $abF$ by the nonzero
offset differences. If it is a nonunit modulo $z$
the count is zero. Incompatible lists give no terms.
All multiplicities for fixed $q$, including root
choices and $|f_i(b)|$, cost at most $\tau(q)^{O_H(1)}$
with dependence also on the coefficient bound.

The restriction on $c$ and the interval for $n$
are intervals on $ey$. The lower bounds making $e$
second largest and larger than $\sqrt X$ concern $e$
alone, and $y>a$ concerns $y$ alone. The extra fixed
intervals allowed in (3) have the same form since
$d=(ey+h)/a$. Split into dyadic blocks. Use (8)
and partial summation on $y$ and $ey$ for
$$
       \log a\ \log y\prod_{l\ne i,j}\log((ey+l-j)/d_l).
$$
The suprema and total variations on these intervals
cost fixed log powers. This gives the desired bound
for $c>W$ and completes the proof of (3).

## 5. Implications and limitations

For gap two the theorem can be used after the
[rectangle deletions](ROUGH_INVERSE.md#1-what-is-left-at-gap-two)
since their complement is a fixed union of such
interval products in the two orientations.
In particular (1) holds for the residual sum in
that note too. We have kept the full smaller-divisor
intervals here. Restrictions by the prime factors
of that smaller divisor would require checking the
signed harmonic step anew.

For every fixed admissible pattern the modified
$\mathcal T_H(X)$ is still $o(X)$ if and only if
the Hardy–Littlewood asymptotic holds for that
pattern, by [the original comparison](ROUGH_INVERSE.md#2-a-comparison-on-one-scale-for-general-patterns).
The changes to its coefficients are unconditional
up to the stated analytic estimates. The remaining
correlation has not been evaluated. In particular
the sign of the largest divisor has been eliminated
on the selected terms by the first specialization,
but the selection itself involves its parity and
the signs on the other divisors remain.

The [tests](checks/test_dominant_divisor.py) check
the two cutoff conditions including their overlap,
the coverage of pair sizes, the change of order,
the large-prime identity, the product restrictions
for a three-member example and the finite Fourier
identity for both unit and nonunit classes at the
extra modulus.
