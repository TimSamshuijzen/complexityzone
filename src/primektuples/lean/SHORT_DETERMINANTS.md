# Cancellation in the short determinant sum

Consider the $p$ direction of [the short pair criterion](ANCHORED_COMPLETIONS.md#5-a-sufficient-short-correlation-estimate).
Write $L=\log X$, take $K=\lceil40000L^2\rceil$ and use the anchor $b$.
The target is $\limsup J_p(K)\le .098$. **It remains open.**

Here we prove an asymptotic for the mixed terms obtained by
subtracting a comparison from each of the two residual tests.
It holds even against an arbitrary signed selection of genuine
hits. Both right primes and the exact quotient $qjf$ are retained.
The comparison also tests the prescribed prime $a$ and excludes
small prime factors of the residual product.

[Section 6](#6-windows-weighted-by-both-exact-factorizations)
proves that exceptional windows contribute negligibly even
when weighted by genuine pairs. In
[Section 7](#7-letting-the-tests-depend-on-the-exact-pair)
the divisor test can depend on both primes and on labels from
both exact factorizations, subject to a product bound.

With $H$ the original hit mass, the result gives
$$
 \boxed{J_p=.44H-.0484+Q+o(1).} \tag{1}
$$
In $Q$ **both** exact residual factorizations occur inside signed
differences. An upper limit of $.00829$ for $Q$ suffices for the
target. Section 8 explains why this smaller number does not by
itself close the gap.

The [follow-up on congruence errors](CONGRUENCE_ERRORS.md)
extends the comparison to $d\le X^{.3255}$ and the bound for
separate label selections to $d,e\le X^{.3255}$, by summing
the rounding errors over the step and prime endpoints.

## 1. The rows and the comparison

Use the [original intervals, multiplicities and normalization](FORCED_PRIME.md#1-the-count-and-its-comparison-mean).
For clarity, $I=[P,1.01P)$ ranges over the full $p$ cells inside
$[X^{.205},X^{.206})$. For this $I$ let $m$ run over the distinct
products $qjf$ from the full $q,j$ cells in exponent ranges
$[.230,.240),[.250,.260)$, with $f$ prime in
$[.5X,.6X)/(Pq_0j_0)$ for their left endpoints $q_0,j_0$.
All three factors are primes in disjoint ranges. There are
$\asymp M/L$ such $m$, uniformly in $I$, where $M=X/P$.
Indeed each cell contributes $\asymp M/L^3$ by the prime
number theorem and there are $\asymp L^2$ cells. All these
$m$ lie in $[M/3,M]$.

A row for $(I,m,b)$, $b$ prime in $[X^{.203},X^{.204})$, consists
of the odd $x\in I$ with $mx\equiv2\bmod b$, in steps of $2b$.
Set $U_x=(mx-2)/b$. The exact weight is
$$
 w_x=\mathbf1_{x\ {\rm prime}}\sum_{a\mid U_x} G(U_x/a),
 \quad G(n)=\mathbf1_{n=\ell sr}.
$$
Here $a$ is prime of exponent in $[.201,.202)$, $\ell$ is prime of
exponent in $(.1929,.2]$, $s$ is 1 or a prime of exponent in
$(11/150,.1929]$ and $r$ is prime above $X^{.2}$. These last three
positions are unique when they exist. As before $0\le w_x\le2$,
$H=\lambda\sum w_x$ and $\lambda\asymp L^2/X$.

For $p'=p+2bh$, $U=U_p$, $V=U_{p'}$ the two exact tests require
$$
 pV-p'U=4h,\quad V-U=2h\,qjf,\quad
 U=a\ell sr,\qquad V=a'\ell's'r'.
$$
In particular $3\mid h$ on every contributing pair for large $X$.
In fact $mp,mp'$ are units modulo 3 and both avoid 2, so both
equal 1 modulo 3. This saving in the support must be weighed
against the increased density at the remaining gaps.

Let $T$ count all padded translates of length $K$ on the rows,
including windows meeting just one entry. Use $D=\lambda T/K$.
A row has $|I|/(2b)+O(1)\gg X^{.001}$ entries, with $|I|=.01P$.
Consequently $T\asymp X$, $\lambda T\asymp L^2$ and
$2D\le .00165+o(1)$ by [the row estimate](ANCHORED_COMPLETIONS.md#5-a-sufficient-short-correlation-estimate).
Write
$$
 \mathcal J(F,G)=\lambda D\sum_{\rm rows}
  \sum_{0<|h|<K}(1-|h|/K)\sum_x F_xG_{x+2bh},
 \qquad J_p=\mathcal J(w,w). \tag{2}
$$
All entries outside a row are zero. With $\mathbb E$ uniform on
the $T$ windows and $Y_W(F)=D\sum_{x\in W}F_x$,
$$
 \mathbb EY(F)=\lambda\sum F_x,\qquad
 \mathbb EY(F)Y(G)=\mathcal J(F,G)+\lambda D\sum F_xG_x. \tag{3}
$$
These follow by counting the $K$ translates at each entry and
the $K-|h|$ at each interior pair of separation $|h|<K$.
We use $J_p=O(1)$ from [the two upper sieves](ANCHORED_COMPLETIONS.md#3-which-gaps-can-matter).
Thus $H^2\le\mathbb E Y(w)^2\le J_p+2DH$ gives $H=O(1)$ and
$\mathbb E Y(w)^2=O(1)$.

### Divisor tests

Put
$$
 z=X^{1/(\log L)^3},\quad
 v=\prod_{3\le r\le z}\left(1-\frac1{r-1}\right)
   \asymp1/\log z,\qquad
 R_z(n)=\mathbf1_{\text{no odd prime }\le z\text{ divides }n}.
$$
Products indexed by $r$ in local factors are over primes.
Allow real $|\gamma_d|\le1$ supported on $d\le X^{.294}$ whose
prime factors all exceed $X^{.07}$ and avoid the $b$ interval.
The coefficients may depend on $X$ and are fixed across rows.
Set
$$
 F(n)=\sum_{d\mid n}\gamma_d,\quad C=\sum_d\frac{\gamma_d}{d},
 \qquad Z_x=\frac{\vartheta(x)}{2v}R_z(U_x)F(U_x),
 \qquad \vartheta(x)=\mathbf1_{x\ {\rm prime}}\log x.
$$
Both $F(n)$ for $1\le n\le X$ and $\sum_d|\gamma_d|/d$ are
bounded. The first follows by counting prime factors with
multiplicity, the second from Mertens' estimate on the fixed
exponent range. Examples are a single prescribed $a$ or $\ell$,
or products $as$ restricted to $1<s\le X^{.092}$.

**Window estimate.** Uniformly in these coefficients,
$$
 \boxed{\mathbb E\left(\frac1K\sum_{x\in W} Z_x-C\right)^2=o(1).}
 \tag{4}
$$
The expectation here is on the exact quotient set. We first
establish the prime average that is needed for the off-diagonal.

## 2. Two prime endpoints averaged over the prime step

Let $t=2h$, $1\le h<K$, and $B_*'=\sum_b1/b\asymp1$ on the
anchor interval. Uniformly in $h,I$, for each fixed $A>0$,
$$
 \sum_b\frac1b\sum_{p,p+tb\in I}\vartheta(p)\vartheta(p+tb)
 = |I| B_*'\,\frac t{\varphi(t)}
   \prod_{r\nmid t}\left(1-\frac1{(r-1)^2}\right)
   +O_A(P L^{-A}). \tag{5}
$$
This uses variation in $b$. There is no claim of an asymptotic
for a single fixed prime gap.

**Proof.** Split the anchor interval into dyadic pieces, using
prefixes $B<b\le Y\le2B$ with $X^{.203}\ll B\le X^{.204}$.
First weight $b$ by $\vartheta(b)$, and put $R=L^C$ with
$C$ here a sufficiently large exponent depending on the desired
saving. For $e(x)=\exp(2\pi i x)$ let
$$
 c_d(n)=\sum_{a\bmod d}^{*}e(an/d),\qquad
 A_R(n)=\sum_{d\le R}\frac{\mu(d)}{\varphi(d)}c_d(n).
$$
For any specified $A_1$ we can choose $C$ so that
$$
 \sup_\alpha\left|\sum_{B<n\le Y}
  (\vartheta(n)-A_R(n))e(n\alpha)\right|\ll B L^{-A_1}. \tag{6}
$$
Here are details of the approximation.

* Within $2R/B$ of a reduced $a/d$, $d\le R$, the
  [Siegel–Walfisz theorem](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)
  and partial summation give
  $\mu(d)/\varphi(d)$ times the unweighted exponential sum
  at $\alpha-a/d$, with any log-power saving. Indeed the unit
  residues sum to $\mu(d)$ at that frequency. This is the term
  with frequency $-a/d$ in $A_R$. Every other frequency has
  distance at least $1/(2R^2)$ from $-\alpha$ modulo one.
  Their total contribution is $O(R^3)$ by the geometric sum
  bound and the $\ell^1$ norm of the coefficients, at most $R$.
* Outside these arcs Dirichlet approximation with limit
  $\lfloor B/R\rfloor$ gives a reduced fraction of denominator
  $R<d\le B/R$ within $d^{-2}$. The
  [prime exponential sum estimate, Green, Lemma 4](https://people.maths.ox.ac.uk/greenbj/papers/roth-in-primes-minorarcs.pdf#page=2)
  with progression modulus and approximation constant both 1
  gives $O(L^4(B/\sqrt d+B^{4/5}+\sqrt{Bd}))$ for the
  von Mangoldt sum. Prime powers cost $O(\sqrt B L^2)$.
  For $A_R$ at most one frequency lies closer than $1/(2R^2)$
  to $-\alpha$, and even this one costs $O(B/R)$. The rest
  cost $O(R^3)$ as before.

By Fourier orthogonality the cost of replacing $\vartheta(b)$
by $A_R(b)$ in the three-prime sum is at most the left side of
(6) times
$\int_0^1|\sum_{p\in I}\vartheta(p)e(p\alpha)|^2\,d\alpha\ll PL$.
The dilation of the $b$ frequency by $t$ causes no loss.
After replacement we can drop the upper endpoint constraint
$p+tb\in I$ at cost $O(tB^2 R L^2)$, negligible since
$B/P\ll X^{-.001}$.

For fixed prime $p\in I$ and squarefree $d\le R$ we now have
$$
 \sum_{B<b\le Y} c_d(b)\vartheta(p+tb)
 =\frac{t(Y-B)}{\varphi(td)}
   \sum_{\substack{u\bmod d\\(p+tu,td)=1}}c_d(u)
   +O_{A_2}(B L^{-A_2}).
$$
Indeed $b\equiv u\bmod d$ is a progression of modulus $td$
for the shifted prime. For $Y-B\ge B/L^{A_3}$ the interval
length $t(Y-B)$ exceeds $P^{.9}$ for large $X$ and the moduli
are polylogarithmic. This is well inside the range of
[Timofeev's estimate as recorded by Koukoulopoulos, (1.1)](https://arxiv.org/pdf/1405.6592#page=1).
Use the individual nonnegative summand in the modulus sum
with an arbitrarily large saving. Nonunit classes contain no
primes of size $P$. For shorter prefixes the trivial bound
suffices by choosing $A_3$ sufficiently large after $A_2,C$.

If a prime divides both $d,t$, every residue at that prime is
allowed and the local Ramanujan sum averages to zero. Otherwise
each prime dividing $d$ excludes one nonzero class, on which
the local sum equals $-1$. The sum over permitted classes is
then 1 by the Chinese remainder theorem. Summation over $d$
thus gives the coefficient
$$
 \frac t{\varphi(t)}
 \sum_{\substack{d\le R\\(d,t)=1}}\frac{\mu(d)}{\varphi(d)^2}.
$$
Extending this to the product in (5) costs
$O((t/\varphi(t)) R^{-1+o(1)})$.
Apply the prime number theorem to $p$, then partial summation
with $1/(b\log b)$ to the prefixes. The integral of this weight
agrees with $B_*'$ after combining the pieces, up to arbitrary
log-power savings by the prime number theorem. All losses from
the $O(L)$ pieces and $t\ll L^2$ can be absorbed by choosing
$A_1,C,A_2,A_3$ successively large. This proves (5).

## 3. Averaging the simultaneous residual conditions

For each $I$ enlarge the quotient set to integers in $[M/3,M]$,
omitting $b\mid m$ in rows with anchor $b$. On this larger set
give each window weight
$$
 B(m)=R_z(m)\left(\sum_{d\mid m}\xi_d\right)^2 .
$$
Use the [Selberg square construction](ANCHORED_COMPLETIONS.md#a-short-upper-sieve)
with dimension 1, level $D_0=X^{.0002}$, primes
$z<r\le D_0^{1/20}$, and forbidden class zero. In particular
$\xi_1=1$, $|\xi_d|\le d$, and the support is squarefree,
$d\le D_0$. With $G_0$ the sum of $1/\varphi(d)$ on this
support range, it gives
$$
 \sum_{d,e}\frac{\xi_d\xi_e}{[d,e]}=\frac1{G_0},\quad
 G_0\asymp L/\log z,\qquad
 \theta=\frac1{G_0}\prod_{3\le r\le z}(1-1/r)\asymp1/L .
$$
Indeed in the full product for $G_0$ the weighted mean of
$\log d$ is at most $(\log D_0)/20+O(1)$, so truncation
retains a fixed positive fraction. The remaining estimates are
Mertens' products. All genuine $qjf$ have weight 1.

Let $T_B$ denote the total weight of windows on this enlarged
set, $M'=2M/3$ and $\mathbb E_B$ expectation under these weights.
We will prove
$$
 T_B\sim\sum_I M'\theta\,\frac{|I|}{2}B_*'\asymp T,\qquad
 \mathbb E_B(\overline Z-C)^2=o(1),\qquad
 \overline Z=K^{-1}\sum_{x\in W}Z_x. \tag{7}
$$
This suffices since the sum of the **nonnegative** squared
errors on the exact quotient set is at most the enlarged
weighted sum. The ratio $T_B/T$ is bounded. An enlargement
applied directly to a signed mixed moment would be invalid.

### Counting residues for fixed endpoints

Fix $I,b$ and primes $p,p'=p+2bh$ in $I$, $0<h<K$. There is
just one prescribed class $mp\equiv2\bmod b$ for both endpoints.
In this class write $U=(mp-2)/b$, $V=(mp'-2)/b$. The sums
below run over $m$ in the enlarged interval in that class.
For any $A>0$ the estimates are
$$
 \begin{aligned}
 \sum_m B(m) R_z(U) F(U)
   &=\frac{M'\theta}b\big[vC+O_A(L^{-A})\big],\\
 \sum_m B(m) R_z(U) R_z(V) F(U) F(V)
   &=\frac{M'\theta}b\big[v^2 C^2\rho(h)+O_A(L^{-A})\big],\\
 \rho(h)&=\prod_{3\le r\le z}
   \frac{(r-1)(r-3+\mathbf1_{r\mid h})}{(r-2)^2}.
 \end{aligned} \tag{8}
$$
For the first line no $p'$ is needed. The total weight of
quotients with $b\nmid m$ without an endpoint constraint is
$M'\theta(1-1/b+O_A(L^{-A}))$.

To see (8), first fix the divisors $d\mid U$, $e\mid V$ in the
two copies of $F$. For compatible labels they impose a density
$1/(de)$ independent of the smaller primes and $b$.

* If $p\mid d$ or $p'\mid e$ the conditions are impossible.
  If a prime divides both labels, it divides $pV-p'U=4h$,
  impossible since it exceeds $X^{.07}$.
* In all other cases the two endpoint equations each determine
  a single residue modulo their label, including prime powers.
  The sum of $1/(de)$ over excluded labels is
  $O(L^2(X^{-.205}+\sum_{n>X^{.07}}n^{-2}))$ by summing
  reciprocals over multiples. Thus replacing the compatible
  coefficient sum by $C^2$ costs a power saving. The same
  argument gives $C$ for one test.

At a prime $3\le r\le z$ the factor $R_z(m)$ removes zero.
The forbidden unit classes for $U,V$ are $2/p,2/p'$ modulo
$r$. They coincide exactly for $r\mid h$. Relative to the
$r-1$ units the surviving proportions are $(r-2)/(r-1)$
and $(r-3+\mathbf1_{r\mid h})/(r-1)$ for one and two tests,
respectively. This gives $v$ and $v^2\rho(h)$, including zero
when $3\nmid h$. The primes used in the Selberg square are
disjoint from all these moduli and give $1/G_0$.

### Error from the endpoints of the quotient interval

For completeness the product of the small primes cannot simply
be included in a modulus with a separate rounding error per
residue. Truncate inclusion-exclusion for the small primes just
before order $j_0=\lceil(\log L)^2\rceil$. For each compatible
label pair the remainder is bounded by the term of order $j_0$
by Bonferroni, **keeping the Selberg square nonnegative** at
this step. Take absolute values of the label coefficients in
this error only. Expanding the square for each retained term
and the bounding term now gives its density by CRT. The density
error relative to the unrestricted small-prime sum is bounded by
$$
 \frac{(3\sum_{3\le r\le z}1/r)^{j_0}}{j_0!}\ll_A L^{-A}
$$
for every $A$, using the same Bonferroni bound on the product
probability space. The reciprocal label sums are bounded.

There are at most $X^{.588}$ ordered label pairs and
$(\sum_{d\le D_0}|\xi_d|)^2\ll D_0^4$. At most
$(1+3z)^{j_0}=X^{o(1)}$ terms and classes from small primes
occur per choice. All remaining conditions specify one class
per compatible choice. The total rounding error per fixed
$b,p,h$ is therefore
$$
 O(X^{.5888+o(1)})=o((M/b)L^{-A})
 \quad\text{since }M/b\ge X^{.590}.
$$
The same argument with no labels or just one gives the other
assertions, using subtraction for $b\mid m$ in the total weight.
This proves (8) and the first assertion of (7), since counting
the padded windows in a row changes $|I|/(2b)$ by $O(K)$.

## 4. Cancellation across the short gaps

Each entry contributes to $K$ windows. Thus by the first line
of (8) and the prime number theorem in $I$,
$\mathbb E_B\overline Z=C+O_A(L^{-A})$. The same first moment
with absolute label coefficients bounds the mean absolute value
of an entry by $O(1)$ in this normalization. Since
$\|Z\|_\infty\ll L\log z$, the diagonal of
$\mathbb E_B\overline Z^2$ is $O(L\log z/K)=O((\log L)^{-3})$.

The off-diagonal counts each increasing pair $2(K-h)$ times.
For each cell, dividing its contribution by its share of $T_B$
gives, by (8), up to $O_A(L^{-A})$,
$$
 \frac2K\sum_{1\le h<K}(1-h/K) C^2\rho(h)
 \frac{\sum_b b^{-1}\sum_{p,p+2bh\in I}\vartheta(p)\vartheta(p+2bh)}
      {2|I| B_*'} . \tag{9}
$$
In this expression the 2 in the denominator comes from
$(1/2)^2$ in $Z_x Z_y$ and the odd row length $|I|/(2b)$.
The errors in (8) allow arbitrary log-power losses, including
the logarithms in $\vartheta$, $1/v$ and the number of gaps.

By (5) the quotient on the right of (9) is, to the same accuracy,
$$
 \prod_{r>2}\frac{r(r-2+\mathbf1_{r\mid h})}{(r-1)^2}.
$$
The prime 2 accounted for the other factor 2 in (5).
For $r\le z$ the local product with $\rho(h)$ is
$$
 f_r(h)=
 \begin{cases}
 r/(r-2),&r\mid h,\\
 r(r-3)/((r-1)(r-2)),&r\nmid h .
 \end{cases}
$$
For $r>z>K$ the prime-pair product may be replaced by the
product of $f_r(h)$ at relative cost $O(1/z)$, since both
tails have factors $1+O(r^{-2})$. All products used as
multipliers of error terms grow at most polylogarithmically.
Each $f_r$ has average 1 over the residues, including
$f_3(h)=3\mathbf1_{3\mid h}$.

There is a quantitative way to take the triangular average
without interchanging a growing period and a short interval.
Let
$$
 A_0=\prod_{r\ge5}\left(1-\frac2{(r-1)(r-2)}\right),\qquad
 g(d)=\prod_{r\mid d}\frac2{r-3}
$$
for squarefree $d$ coprime to 6, with $g=0$ elsewhere. Then
$$
 \prod_{r>2}f_r(h)=3 A_0 \sum_{3d\mid h}g(d),\qquad
 A_0\sum_{d\ge1}g(d)/d=1 .
$$
For $3d<K$ the triangular sum of $(2/K)(1-h/K)$ over
positive multiples of $3d$ below $K$ is $1/(3d)+O(1/K)$,
by comparison with the integral. Also
$\sum_{d\le y}g(d)\le\prod_{5\le r\le y}(1+2/(r-3))
\ll\log^2(2y)$ by Mertens. Dyadic summation bounds the
tail of $\sum g(d)/d$ at $y$ by $O(\log^2(2y)/y)$.
Consequently
$$
 \frac2K\sum_{1\le h<K}(1-h/K)\prod_{r>2}f_r(h)
 =1+O\left(\frac{\log^2 K}{K}\right). \tag{10}
$$
This evaluates (9) as $C^2+O(\log^2 K/K)$ uniformly in $I$.
Combining the two moments proves (7) and, by nonnegativity,
the stronger form of (4)
$$
 \mathbb E(\overline Z-C)^2\ll (\log L)^{-3}. \tag{11}
$$

## 5. Mixed correlations with the genuine hits

Return completely to the exact $qjf$ rows. Put $R=Z/(\lambda T)$
so that $Y_W(R)=\overline Z$. Then
$\|R\|_\infty\ll L\log z/L^2\ll(\log L)^{-3}$, and
$\lambda\sum |R_x|\ll1$ by (11) applied to absolute label
coefficients. For **every** array $|A_x|\le w_x$,
$$
 \boxed{\mathcal J(A,R)=C\lambda\sum_x A_x
       +O((\log L)^{-3/2}).} \tag{12}
$$
In fact $\mathbb E Y(A)^2\le\mathbb E Y(w)^2=O(1)$. Apply
Cauchy–Schwarz to $Y(A)(Y(R)-C)$ using (11), and remove
the diagonal from (3) at cost at most $D H\|R\|_\infty$.
The same proof for another such comparison $R'$ of mean $C'$
gives
$$
 \mathcal J(R',R)=C'C+O((\log L)^{-3/2}).
$$

In particular, for a given test, choose the sign of each hit in
(12) according to its own neighborhood discrepancy. This gives
$$
 \lambda\sum_{\rm rows}\sum_x w_x
 \left|\frac1K\sum_{0<|h|<K}(1-|h|/K)Z_{x+2bh}-C\right|
 \ll(\log L)^{-3/2}. \tag{13}
$$
Thus the comparison counts are controlled even around actual
hits selected using both residual factorizations. A single
fixed choice of the divisor coefficients applies throughout
(13). It does not allow choosing a new test at every hit.

### Subtraction at the prescribed prime

Take $\gamma_d=\mathbf1_{d\text{ is an allowed }a}$, so
$C\to\log(.202/.201)>0$. Set $c=.220$, $u=cR/C$, $e=w-u$.
The comparison level $c$ is fixed in advance close to the
[ordinary interval mean](FORCED_PRIME.md#1-the-count-and-its-comparison-mean).
We use no assertion that the true mass tends to $c$.
Explicitly, on the row at a prime $p$,
$$
 e_p=\sum_{a\mid U_p}
 \left(\mathbf1_{U_p/a=\ell sr}
       -\frac{c\log p}{2\lambda T C v}\,R_z(U_p/a)\right).
$$
Indeed $a>z$, and both weights vanish at composite entries.
The comparison is zero if there is no prescribed $a$.
The exact signed sum remaining in (1) is
$$
 \boxed{Q=2\lambda D\sum_{1\le h<K}(1-h/K)
 \sum_{I,b,m=qjf}\ \sum_{p,p+2bh\ {\rm in\ row}} e_p e_{p+2bh}.} \tag{14}
$$
The summation keeps the determinant $pV-p'U=4h$ and the
original $f$ interval. In the expansion, one term tests both
$\ell sr$ and $\ell's'r'$, two test one of these, and one tests
neither. By (12) the two mixed contributions each have mass
$cH+O((\log L)^{-3/2})$ and the comparison pair has mass
$c^2+O((\log L)^{-3/2})$. Symmetry of (2) now proves (1)
with error $O((\log L)^{-3/2})$.

## 6. Windows weighted by both exact factorizations

Averages at single hits need not automatically apply to pairs.
We can in fact allow **both exact tests as weights**, including
arbitrary selections of short determinants, when examining the
other entries in their common windows.

For a genuine ordered pair $x,y$ in the same row at separation
$0<|h|<K$, put
$$
 B_{xy}=\frac1{K-|h|}\sum_{W\supset\{x,y\}}
   \left|\frac1K\sum_{\substack{t\in W\\t\ne x,y}}Z_t-C\right|.
$$
The following unconditional estimate uses the units of $J_p$
and takes $y=x+2bh$ in each summand.
$$
 \boxed{\lambda D\sum_{\rm rows}\sum_{0<|h|<K}(1-|h|/K)
   \sum_x w_x w_y B_{xy} \ll (\log L)^{-3/2}.} \tag{15}
$$
In particular this bounds the absolute value of a signed
correlation with the centered third test, even with arbitrary
signs depending on the exact pair and the window. Removing both
endpoints inside the test avoids using either hit to predict
itself. Equation (15) concerns a third **comparison** entry.
There is no assertion that a third genuine hit has this law.

### A fourth-moment estimate for the actual windows

We prove $\mathbb E Y(w)^4\ll1$. Fix $j\le4$ distinct positions
with offsets $0=h_1<h_2<\cdots<h_j<K$ from the first one.
Let $\Delta=\prod_{i<k}(h_k-h_i)$ and
$$
 \sigma_j(\Delta)=\prod_{\substack{r\mid\Delta\\r\ge7}}
       (1-j/r)^{-1}(1-(j+1)/r)^{-1}.
$$
For each $I,b$ the number of such patterns of hits is
$$
 \ll\frac{PM}{bL^{2j+1}}\,\sigma_j(\Delta). \tag{16}
$$
For an upper bound sieve the $j$ primes $p_i=p+2bh_i$ in
the variable $p$. At primes $7\le r\le X^{.000005}$ away from
$\Delta$ this excludes $j$ classes. For each surviving prime
tuple write $m=m_0+bk$ with $m_0p\equiv2\bmod b$. Enlarge
to all $m\in[M/3,M]$ in this class and sieve the $j+1$ forms
$m,(mp_i-2)/b$. On genuine hits they have no small prime
divisors. Their roots are zero and $2/p_i$ in the $m$
coordinate, all distinct away from $\Delta$. Both interval
lengths exceed $X^{.001}$. The
[short upper sieve proof](ANCHORED_COMPLETIONS.md#a-short-upper-sieve)
works here unchanged for dimensions 1 through 5, starting at
7. The mean log-divisor there is at most
$(5/20)\log D_{\rm sieve}+O(1)$ and the same $D_{\rm sieve}^6$
error suffices with $D_{\rm sieve}=X^{.0001}$. This proves (16).

The sum of $\sigma_j(\Delta)$ over the distinct offset vectors
is $O(K^{j-1})$. For $j=1$ the assertion is immediate. Otherwise
bound it by the product of $\sigma_j(h_k-h_i)$ over the pairs.
For each fixed positive integer $n$,
$\sum_{d\le K}\sigma_j(d)^n\ll_n K$ by expanding into divisors
with prime coefficients $O_n(1/r)$. Each fixed positive
difference occurs at most $K^{j-2}$ times for a specified pair.
Hölder with exponent $\binom j2$ now gives the assertion.

Expand the fourth power, grouping tuples by the number $j$ of
distinct positions. The multiplicities of the weights and the
number of orderings are bounded. Each pattern is counted by
at most $K$ windows. Summing (16) over $b$ and the $O(L)$
cells, and using $PM=X$, gives
$$
 \mathbb E Y(w)^4
 \ll\frac{D^4 K}{T}\sum_{j=1}^4\frac{X K^{j-1}}{L^{2j}}
 \ll1.
$$
This controls exceptional windows even under the full pair
weight. In particular any $o(T)$ translates contribute $o(1)$
to the ordered pair sum when it is expanded by translates.

### Transfer to exact pairs

For each window put
$A_W=D^2\sum_{x\ne y\in W}w_xw_y$ with ordered entries.
Then $0\le A_W\le Y_W(w)^2$ and $\mathbb E A_W=J_p$.
The left side of (15) differs from
$\mathbb E[A_W|\overline Z-C|]$ by at most
$2J_p\|Z\|_\infty/K\ll(\log L)^{-3}$, by counting the common
windows. Cauchy–Schwarz, the fourth moment and (11) give
$$
 \mathbb E[A_W|\overline Z-C|]
 \le(\mathbb E Y(w)^4)^{1/2}
    (\mathbb E(\overline Z-C)^2)^{1/2}
 \ll(\log L)^{-3/2}.
$$
For example pairs with $B_{xy}>(\log L)^{-1}$ contribute
$O((\log L)^{-1/2})$ to $J_p$. This restriction is available
before trying to bound the remaining pair correlation.

### Restrictions on the labels of the two residuals

There is a complementary upper bound with both endpoint
divisibility conditions. In each representation mark one of
$a,\ell,s$ on each side, allowing 1 for the absent $s$.
More generally mark any prescribed subproduct $d$ of $a\ell s$ on the
first side and $e$ on the second, provided $de\le X^{.588}$.
Take one such rule per representation pair. For any collection
$\mathcal E(b,h)$ of allowed ordered labels, the contribution
with $(d,e)\in\mathcal E(b,h)$ to (2), counting increasing
pairs twice, satisfies
$$
 J_p(\mathcal E)\ll \frac1K\sum_{1\le h<K}\sigma_2(h)
   \sum_b\frac1b\sum_{(d,e)\in\mathcal E(b,h)}\frac1{de}. \tag{17}
$$
In fact the two labels are coprime by the determinant and
coprime to $b$ by their ranges. For given $p,p'$ with
compatible labels the quotient is now in one class modulo
$bde$, of length $\gg X^{.002}$ in $[M/3,M]$. None of these
new prime factors is a sieving prime, so the three-root
calculation in (16) is unchanged. This gives (16) divided by
$de$ for $j=2$. Summing and multiplying by $2\lambda D$
gives (17).

In particular, no sets of $(a,a')$ of uniformly vanishing
reciprocal product mass can carry positive pair mass, even
when selected separately for every $b,h$. This also works for
$(as,a's')$ on the part with $s,s'\le X^{.092}$.
The constant in (17) is from an upper sieve and is too large
for the full numerical criterion.

## 7. Letting the tests depend on the exact pair

The comparison can be chosen **after fixing both endpoint
primes and some of their residual factors**. There is also
a one-endpoint version which tests the other side of a
determinant directly. The price is a constraint on the product
of the labels.

Use $j=1$ or $2$ marked entries in a common window. For a
function $A$ of the window and the marked representations put
$$
 \mathcal L_j(A)=\frac{D^j}{T}\sum_{\rm rows}\sum_W
     \sum_{x_1<\cdots<x_j\ {\rm in}\ W}
     \sum_{\text{one genuine representation at each }x_i} A.
$$
Thus $\mathcal L_1(1)=H$ and $\mathcal L_2(1)=J_p/2$.
All the outer weights use the exact $qjf$ and the exact
$\ell sr$ conditions. In each marked representation select a
divisor $d_i$ of its $a\ell s$, possibly 1. Put $d_*=\prod d_i$.
Suppose
$$
 d_*\le X^\delta,\qquad \delta+2\eta\le .588 .
$$
One may restrict the outer sum to representations satisfying
the label bound. Choose coefficients as in Section 1 with
support $d\le X^\eta$. They may now depend on $I,b$, the
marked primes $x_i$, the labels $d_i$ and the position of
the window relative to $x_1$. They have no further dependence
on $m$. Let $Z$ and $C$ be computed separately with these
coefficients for each marked window. Then, uniformly,
$$
 \boxed{\mathcal L_j\left(
  \left|\frac1K\sum_{\substack{t\in W\\t\notin\{x_i\}}}Z_t-C\right|
 \right)\ll(\log L)^{-3/2}.} \tag{18}
$$
In particular the following choices are available.

| Genuine marks | Revealed residual labels | Available comparison divisors |
|---|---|---|
| One | $s\le X^{.184}$ | Any prescribed $a'$ at the other prime |
| One | $a$ | $\ell'$ up to $X^{.193}$ |
| Two | $1,1$ | Up to $X^{.294}$, including a prescribed $a$ interval |
| Two | $a,a'$ | Up to $X^{.092}$, including the bottom part of the $s$ interval |

For instance in the last line the set of small primes tested
at the other entries can depend arbitrarily on $(p,p',a,a')$.
The conclusion is an absolute **aggregate** bound in the units
of the hit or pair mass. It gives no relative error for an
individual rare choice of labels.

Here is a direct consequence for two endpoints. For each
genuine first representation with $s\le X^{.184}$ choose any
subset $\mathcal A(p,b,s)$ of the allowed $a'$ primes. Let
$Z^{\mathcal A}$ use that subset for its divisor coefficients.
Then
$$
 \lambda\sum_{\substack{\text{first representations}\\s\le X^{.184}}}
 \left|\frac1K\sum_{0<|h|<K}(1-|h|/K)
    Z^{\mathcal A}_{p+2bh}
      -\sum_{a'\in\mathcal A(p,b,s)}\frac1{a'}\right|
 \ll(\log L)^{-3/2}.
$$
Indeed average inside the absolute value over the $K$ placements
of the window through the first entry and use (18) with $j=1$.
This permits counting the comparison around each genuine hit
with an arithmetic restriction relating its own $s$ to the next
$a'$, without assuming independence. The second $\ell's'r'$
condition would still have to be restored.

### Proof of (18)

First subtract $C$ from the coefficient at 1, adding a new
coefficient there if necessary. This makes the reciprocal
sum zero and leaves all coefficients $O(1)$. For the removed
term use the fixed comparison with only the coefficient 1 at
1. For $j=2$ its required absolute estimate is (15), and for
$j=1$ it follows by Cauchy–Schwarz from (11) and the bounded
second moment of $Y(w)$, deleting the marked entry at cost
$O(\|Z\|_\infty/K)$. The factor $C$ is uniformly bounded.
It therefore suffices to prove for the centered test that
$$
 \mathcal L_j\left(\left(\frac1K
       \sum_{t\in W\setminus\{x_i\}}Z_t\right)^2\right)
 \ll(\log L)^{-3}. \tag{19}
$$

Fix $I,b$, the marked primes $x_i=p+2bh_i$ with $h_1=0$,
the position of the window and compatible labels $d_i$.
The row entries in this window now depend only on $p,b$ and
the offsets, since $mp\equiv2\bmod b$. As in (17) the
quotient lies in one residue class modulo $bd_*$. In summing
the nonnegative square over $m$ we may bound the representation
multiplicity by $2^j$ and enlarge to all $m\in[M/3,M]$ in this
class. Insert a nonnegative majorant equal to 1 on genuine
marked hits, as follows.

* Require $R_z$ on all $j+1$ forms $m,U_{x_1},\ldots,U_{x_j}$.
* For primes from $z$ to $D_0^{1/20}$, excluding $z$ itself,
  apply the Selberg square of Section 3 in dimension $j+1$
  to the product of those forms. Here the coefficients test
  divisibility of the product. The roots are distinct since
  these primes exceed every nonzero offset difference. They
  are also coprime to $bd_*$. The density of the square is
  $\ll(\log z/L)^{j+1}$ by the same Euler product argument.

Expand the centered square **after** this enlargement.
For two distinct unmarked prime entries $t,t'$ the main CRT
density for their divisor tests is zero up to power savings.
Indeed impose $u\mid U_t$, $u'\mid U_{t'}$. Once
$(u,u')=(uu',d_*)=(u,t)=(u',t')=1$, the new density
is $1/(uu')$ independent of all smaller primes. Other choices
are impossible by the short determinants or the endpoint
prime itself. In the reciprocal sums the exclusions cost
$O(X^{-.07}L^{O(1)})$ as in (8), using also the bounded number
of prime factors of $d_*$. The unrestricted product of the
reciprocal sums is zero.

In this calculation there are at most five small-prime roots.
The Bonferroni proof in Section 3 still gives arbitrary
log-power savings using 5 in place of 3. The contribution of
the rounding errors, for fixed marked labels and endpoints
and fixed $t,t'$, is at most
$$
 X^{2\eta+.0008+o(1)}
 \le X^{.5888-\delta+o(1)}
 \ll X^{-.001}\frac{M}{bd_*}.
$$
Here a pair of divisors in the Selberg square gives at most
$(j+1)^{\omega([d,e])}=X^{o(1)}$ root choices.
Thus each off-diagonal sum over $m$, including its logarithmic
weights, is $O_A((M/(bd_*))L^{-A})$. This suffices even after
trivial summation over offsets and primes, as $K$ is a power
of $L$, $\sum_b1/b=O(1)$ and $\sum 1/d_*=O(1)$ over label
tuples by the reciprocal prime sums.

For a diagonal term at an unmarked prime $t=p+2bh_{j+1}$,
bound the divisor sum in $Z_t$ by a constant. For the $j+2$
forms including $U_t$ the small-prime density is
$$
 \ll (\log z)^{-j-2}
    \prod_{\substack{r\mid\Delta\\r\ge7}}(1-(j+2)/r)^{-1},
 \qquad
 \Delta=\prod_{i<k\le j+1}|h_k-h_i|.
$$
Indeed at primes at least 7 away from $\Delta$ all these
roots are distinct. Discard the other primes for this upper
bound. Combining with the Selberg density and
$\vartheta(t)^2/(4v^2)\ll L^2(\log z)^2$, the diagonal
sum over $m$ is bounded by
$$
 \ll \frac M{bd_*}\frac{L^2\log z}{L^{j+1}}
    \prod_{\substack{r\mid\Delta\\r\ge7}}(1-(j+2)/r)^{-1}.
$$
Sieve $p$ for the $j+1$ prime entries as in (16), gaining
$P/L^{j+1}$ with the other factor of $\sigma_{j+1}(\Delta)$.
There are $O(K^j)$ weighted choices of the other offsets by
the same Hölder bound, allowing either sign for the last
offset, and at most $K$ placements of the window. Summing
the cells, anchors and labels gives a diagonal bound in (19)
of order
$$
 \frac{D^j}{T K^2}\, L X K^{j+1}
     \frac{L^2\log z}{L^{2j+2}}
 \ll \frac{\log z}{L}=(\log L)^{-3}.
$$
This proves (19), and Cauchy–Schwarz gives (18).

## 8. The numerical criterion and the gap

All three of $J_p,H,Q$ are bounded. At any joint subsequential
limit the window inequality and (1) give
$$
 H^2\le .00165H+J_p,\qquad
 J_p=.44H-.0484+Q,\qquad
 Q\ge (H-.220)^2-.00165H . \tag{20}
$$
If $\limsup Q\le .00829$, the last quadratic forces
$H<.31388$ at every such limit. It is increasing there and
its value at $.31388$ is $.0082955524$. Consequently
$$
 \limsup J_p\le .00829+.44(.31388)-.0484
             =.0979972<.098.
$$
This would suffice for the [original signed target](ANCHORED_COMPLETIONS.md#5-a-sufficient-short-correlation-estimate).

The unconditional variance bound (11) controls the comparison.
It gives no comparable upper bound on the variance of the
**exact** counts. Indeed (3) also gives
$$
 Q=(H-c)^2+\operatorname{Var}(Y(w))
           -\lambda D\sum_x w_x^2+O((\log L)^{-3/2}).
$$
This shows why proving decorrelation around the unknown true
mean alone would leave a problem. Both bias and excess
clustering matter. Inequality (20) is a lower bound for $Q$.

A specific obstruction to repeating Section 3 for the next
two prime labels is that $a\ell$ can have exponent $.402$.
The two simultaneous labels $a\ell,a'\ell'$ can cost
$X^{.804+o(1)}$ in the direct rounding argument, already
above $M/b$. In addition the remaining cofactors must be a
prime or the required product $sr$. The estimate needed in
(14) concerns their joint signed contribution. Neither
discarding the prime tests nor treating the two sides as
independent is justified by (11)–(13) or (18). The
[subsequent frequency estimate](CONGRUENCE_ERRORS.md#7-what-remains-at-the-full-labels)
controls part of these errors for the full labels.

## 9. Verification

[ShortDeterminants.lean](BitstringSieve/ShortDeterminants.lean)
proves 16 finite statements, including the obstruction modulo 3,
local factors, transfer of a squared error, the mixed window
bound and diagonal estimate, the symmetric expansion and the
numerical implication at subsequential limits. The prime
estimates, sieve and limiting arguments are mathematical
arguments in this note, outside Lean.
[Independent checks](checks/test_short_determinants.py)
enumerate small residue spaces, compare the two evaluations
of the gap weights and check the pair-weighted window bounds with
rational arithmetic on finite rows.
