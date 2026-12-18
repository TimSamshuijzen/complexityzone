# Cancellation of congruence errors in the short determinant sum

The [earlier count](SHORT_DETERMINANTS.md#3-averaging-the-simultaneous-residual-conditions)
paid a rounding error for each pair of labels. It handled
$d,e\le X^{.294}$, or $de\le X^{.588}$ for certain joint
selections. Here we reach
$$
 \boxed{d,e\le X^{.3255},\qquad de\ \text{as large as}\ X^{.651}.}
$$
This crosses the length of the quotient progression, which can
be as short as order $X^{.590}$. We average over the step and
the two prime endpoints. The saving concerns **separate
coefficients** on the two labels. The earlier pointwise estimate
still has the advantage for arbitrary joint selections.

* Section 1 states the new estimate for signed rounding errors.
  Sections 2–3 prove it using [Pascadi, *Sums of Kloosterman
  fractions and applications*, Corollary 4.10](https://arxiv.org/pdf/2611.34917#page=45).
* Section 5 extends the comparison and its mixed correlations
  on the exact $qjf$ rows. For example $as$ is now available
  throughout $s\le X^{.1235}$, up from $X^{.092}$.
* Section 6 bounds contributions to $J_p$ with **both exact
  factorizations** and separate label restrictions. It applies
  to $(as,a's')$ throughout the enlarged square.
* Section 7 checks the exponents at the full labels
  $(a\ell,a'\ell')$. The trilinear estimate still falls short
  there. **The $.098$ bound for $J_p$ remains open.**

The [three-prime estimate](THREE_PRIME_INDICES.md) extends
the frequency range through $X^{.1999}$ and the product range
through $X^{.7908}$ when $\alpha_{y,d}$ separates into a
weight on $y$ and a weight on $d$.

## 1. The error to be estimated

Keep the [intervals and normalization](SHORT_DETERMINANTS.md#1-the-rows-and-the-comparison).
Let $L=\log X$, $K=\lceil40000L^2\rceil$, $1\le h<K$,
$I=[P,1.01P)$ a full prime cell and $M=X/P$.
Use a dyadic scale $B$ for the step, so
$$
 X^{.205}\le P\le X^{.206},\qquad X^{.203}\le B\le X^{.204}.
$$
The last block may be enlarged for a nonnegative upper bound.
Write $p,y=p+2bh$ for primes in $I$. Throughout this estimate
$b$ is a positive **integer** with smooth weight $W(b/B)$.
The quotient $m$ also runs over integers, with weight $\Psi(m/M)$.
Take fixed smooth functions $W,\Psi$ compactly supported in
$(0,\infty)$. We will majorize the required sets only in
nonnegative sums. In particular we do not claim a signed
asymptotic for sums directly restricted to prime $b$.

In the class $mp\equiv2\bmod b$ write
$$
 U=(mp-2)/b,\qquad V=(my-2)/b .
$$
Let $1\le r\le X^{.000001}$ be a small modulus. Let
$\chi(b,p,y,m,U,V)$ be any function of the six residues
modulo $r$ with absolute value at most 1. Its local average is
$$
 \bar\chi(b,p,y)=\frac1r\sum_{t\bmod r}
  \chi\big(b,p,y,(bt+2)\bar p,t,t+2h(bt+2)\bar p\big).
$$
Here and below a bar on an integer in a residue expression
denotes its multiplicative inverse. This formula uses $U$
as the free residue, so it works even for $(b,r)>1$.

Use labels $d,e\le X^{.3255}$ with every prime factor above
$X^{.07}$, allowing 1. Let $|\alpha_{y,d}|,|\beta_{p,e}|\le1$.
For compatibility require
$$
 (d,p)=(e,y)=(d,e)=1. \tag{1}
$$
For each choice of $b,p,d,e$ define
$$
 \begin{aligned}
 \mathcal R={}&
 \sum_{\substack{m:\ b\mid mp-2\\ d\mid U,\ e\mid V}}
      \Psi(m/M)\chi(b,p,y,m,U,V)\\
 &-\mathbf1_{(1)}\frac{M}{bde}\bar\chi(b,p,y)
       \int_{\mathbb R}\Psi(t)\,dt .
 \end{aligned}
$$
The new estimate, uniform in the indicated data, is
$$
 \boxed{\left|\sum_b W(b/B)
    \sum_{\substack{p,y=p+2bh\in I\\p,y\ {\rm prime}}}
    \sum_{d,e}\alpha_{y,d}\beta_{p,e}\,\mathcal R\right|
   \ll_{W,\Psi} X^{.99998}.} \tag{2}
$$
The natural mass scale before logarithms is $B P M/B=X$.
In particular (2) saves more than any fixed power of $L$.
There is no absolute value inside the sum. The crossed indexing
of the weights is intentional.

## 2. The modular inverse and its frequency

Write $U=du$, $V=ev$. Then
$$
 (pe)v-(yd)u=4h,\qquad p(ev-du)=2h(bdu+2).
$$
The first identity is the short determinant. Conversely the
first gives the second. Since $(p,2h)=1$, it forces
$m=(bdu+2)/p$ to be an integer and $my=bev+2$.
Thus the two original divisibility conditions amount exactly to
$$
 n u\equiv -4h\bmod Q,\qquad n=yd,\quad Q=pe. \tag{3}
$$
Under (1), $(n,Q)=1$. Failure of (1) would require a prime
above $X^{.07}$ to divide $4h$, so both terms of $\mathcal R$
then vanish. No inverse of $b$ modulo either label is used.

Fix $u\equiv t\bmod r$ and take $i,j$ with $rni+Qj=1$.
There is just one admissible class
$$
 u\equiv -4hri+tQj\bmod rQ .
$$
Indeed $u=ri(nu)+Qju$, which gives this residue from the two
congruences. Conversely it satisfies both. At frequency $k$
the resulting phase, with $\mathrm e(x)=\exp(2\pi i x)$, is
$$
 \mathrm e\left(-4hk\frac{\overline{rn}}{Q}\right)
 \mathrm e\left(kt\frac{\bar Q}{r}\right). \tag{4}
$$
The factor with denominator 1 is taken as 1.

Apply Poisson summation in this class to
$\Psi((bdu+2)/(pM))$. With the negative sign in the Fourier
transform, the multiplier of (4) is
$$
 \frac{M}{bder}
 \widehat\Psi\left(\frac{kM}{bder}\right)
 \mathrm e\left(\frac{2k}{bdrQ}\right).
 \tag{5}
$$
For fixed $t$ the small weight $\chi$ is constant, since
$U\equiv dt$, $m\equiv(bdt+2)\bar p$, $V\equiv dt+2hm$
modulo $r$. Summing the zero frequency over $t$ gives the
subtracted term of (2) because $d$ is a unit modulo $r$.

## 3. Cancellation at nonzero frequencies

We use [Corollary 4.10 of Pascadi's preprint](https://arxiv.org/pdf/2611.34917#page=45)
in the following form. With three coefficient sequences of
Euclidean norms $U_1,U_2,U_3$, the trilinear sum with phase
$\mathrm e(a\bar m/n)$ over $m,n\le N$, $(m,n)=1$, $a\le A$
is bounded by
$$
 U_1 U_2 U_3 N^{1+o(1)}\sqrt A
 \sum_{(s,t)\in\mathcal P} N^{-s} A^{-t},
 \quad
 \mathcal P=\left\{
 (1/12,1/3),(25/286,79/286),(3/28,79/700),(1,-1/2)
 \right\}. \tag{6}
$$
These are the four terms with $\theta=7/64$, also tabulated
on [page 47](https://arxiv.org/pdf/2611.34917#page=47).
We need the range beyond the shorter numerator average of
Theorem 1.2 in that paper.

### Separation of the variables

Split $d,e$ into dyadic blocks of scales $D,E$ and put
$$
 H_0=rBDE/M,\qquad N\asymp rP\max(D,E).
$$
Choose the upper endpoint $N$ large enough for both $ryd$ and
$pe$. Split $p,y$ into residue classes modulo $2hr$ and
$d,e$ modulo $r$, and fix $t\bmod r$ in (4). This costs at
most $(2h)^2r^5$ choices. Keep only classes with
$y\equiv p\bmod 2h$. They determine $b\bmod r$, the small
weight and the second phase in (4) as a function of $k$.
The remaining dependence on $b$ comes through the real
variable $(y-p)/(2hB)$.

Take one sign and a block $F\le |k|<2F$. The factor (5)
times $W(b/B)$ has a separated Fourier representation with
total absolute coefficient integral
$$
 \ll_J H_0^{-1}(1+F/H_0)^{-J} \tag{7}
$$
for every fixed $J$. To check this, use the five variables
$b/B,d/D,e/E,p/P,k/F$, inserting fixed smooth cutoffs equal
to 1 on the required blocks except for $b/B$, where $W$
already localizes the variable away from zero. The Fourier
transform in (5) is Schwartz, its argument of size $F/H_0$.
The last exponential has argument $O((F/H_0)/(PM))$.
Every derivative of fixed order therefore satisfies (7)
using extra Schwartz decay. Fourier inversion and integration
by parts give the stated $L^1$ bound. A Fourier character in
$b/B$ separates exactly into a character in $y$ and one in
$p$, even though $B$ can be much smaller than $P$. The
integer block boundaries stay in the individual coefficients.

For each Fourier parameter collect $(y,d)$ into $ryd$ and
$(p,e)$ into $pe$. The two sequences then have norms
$\ll X^{o(1)}\sqrt{PD}$ and $\ll X^{o(1)}\sqrt{PE}$,
respectively, by the divisor bound on the number of
representations. Coprimality in (6) imposes (1) and $p\ne y$.
The third sequence has support $a=4h|k|$, norm $O(\sqrt F)$
and upper limit $A\ll hF$. Either sign of the large phase
is allowed by conjugation. This proves that a single term
$(s,t)$ of (6), per choice of residues, costs at most
$$
 X^{o(1)} P\sqrt{DE}\, N^{1-s}
 H_0^{-1}\sum_{F\ {\rm dyadic}\ge1}
       F^{1-t}(1+F/H_0)^{-J}
 \ll X^{o(1)}P\sqrt{DE}\, N^{1-s}H_0^{-t}. \tag{8}
$$
All $t<1$, and the bound holds also for $H_0<1$. One can
first truncate at $F\le X^2$ by (7) and the trivial bound to
keep all frequency parameters polynomial. All powers of $h$
and logarithms are absorbed into $X^{o(1)}$.

### Exponent budget

Write $x=\log_X P$, $y_0=\log_X B$, $a=\log_X D$ and
$c=\log_X E$. The exponent in (8) apart from $r$ is
$$
 x+\frac{a+c}2+(1-s)(x+\max(a,c))-t(x+y_0+a+c-1). \tag{9}
$$
Including the residue choices costs $r^{5+1-s-t}\le r^7$.
The expression (9) is nondecreasing in $a,c,x$ since
$t\le1/3$ and $s\le1$. Thus it suffices to take
$a=c=.3255$, $x=.206$ and either $y_0=.203$ for positive
$t$ or $.204$ for negative $t$.

| $(s,t)$ | Upper bound on (9), rounded up |
|---|---:|
| $(1/12,1/3)$ | $.998709$ |
| $(25/286,79/286)$ | $.999967$ |
| $(3/28,79/700)$ | $.999283$ |
| $(1,-1/2)$ | $.562000$ |

Adding $.000007$ leaves every exponent strictly below $.99998$.
The strict margin absorbs $X^{o(1)}$. This proves (2). The
smallest margin comes from the second term. Paying a separate
unit error per label pair instead gives the exponent
$.206+.204+.651=1.061$ before any sieve expansion.

## 4. Inserting the sieves

Here we give the details needed to use (2) in nonnegative
majorizations. The very small fixed powers below preserve a
power saving. The claims concern sufficiently large $X$.

Set
$$
 z=X^{1/(\log L)^3},\quad D_0=X^{1/10000000},\quad
 \mathcal P_0=\{\pi\ {\rm prime}:z<\pi\le D_0^{1/20}\}.
$$
Let $R_z(n)$ exclude all odd prime divisors through $z$.
Write $S_\kappa(n)=(\sum_{d\mid n}\xi_d^{(\kappa)})^2$ for
the [Selberg square](ANCHORED_COMPLETIONS.md#a-short-upper-sieve)
at level $D_0$ supported on squarefree products of
$\mathcal P_0$, with $\kappa=1$ or 3 roots per prime.
Here $n$ denotes the product of the forms to be sieved.
Each square is nonnegative and equals 1 if none of its
sieving primes divides $n$. We use
$$
 \sum_{d,e}\xi_d^{(\kappa)}\xi_e^{(\kappa)}
       \frac{\kappa^{\omega([d,e])}}{[d,e]}
 \ll (\log z/L)^\kappa,\qquad
 |\xi_d^{(\kappa)}|\le\prod_{\pi\mid d}(1-\kappa/\pi)^{-1}
 \ll L^{O(1)} . \tag{10}
$$
Indeed the quadratic sum is the reciprocal of the truncated
Selberg sum. The mean log-divisor of the full product is
at most $(\kappa/20)\log D_0+O(1)$, so truncation retains a
fixed fraction. The coefficient bound follows by the same
inversion as in the linked proof. Mertens' estimate gives
both bounds. Consequently the sum in (10) with absolute values
is at most $L^{O(1)}$, by the Euler product with factors
$1+3\kappa/\pi$ before the coefficient bound.

In (2) we can insert into the **actual count** the weight
$$
 R_z(bmUV)\,S_1(b)\,S_\kappa(N_\kappa),\qquad
 N_1=m,\quad N_3=mUV . \tag{11}
$$
The new main term uses its average over the progression,
including $b$ as a fixed parameter. More precisely, for fixed
$b,p,y$, average (11) in $U$ modulo the product of all primes
involved, with $m=(bU+2)/p$, $V=U+2hm$ in these residues.
This is the same local prescription as $\bar\chi$ in Section 1.
The difference after summation is $O_A(X L^{-A})$ for every
fixed $A$. In particular the averaged weight is independent of
the labels $d,e$.

**Proof.** Truncate inclusion-exclusion in $R_z(bmUV)$ before
order $j_0=\lceil(\log L)^2\rceil$. For the error use the
Bonferroni bound by the term of order $j_0$, taking absolute
label coefficients and retaining the two nonnegative squares.
For this application take $W,\Psi$ nonnegative, as they will
be below. Each term including the bounding term uses a modulus
at most $D_0^4 z^{j_0}\le X^{.000001}$ eventually. The sum of
the absolute expansion coefficients is at most
$D_0^8 X^{o(1)}$ using even $|\xi_d|\le d$. Apply (2) to
each term. The total nonzero-frequency error is
$O(X^{.99999})$.

Here are details on the main term of the Bonferroni error.
Dropping the compatibility exclusions for an upper bound
costs at most two harmonic sums. At a small odd prime $\pi$
use $U$ as coordinate. When $\pi\nmid b$, at most three
residues are excluded by $mUV$. Indeed if $y\equiv0\bmod\pi$,
$V=(yU+4h)/p$ is a nonzero constant since $p$ is a unit.
When $\pi\mid b$ the event $\pi\mid bmUV$ is automatic.
Thus averaging over $b$ as well costs at most $4/\pi$ per
small prime. To justify this averaging in the weighted sum,
drop primality of $y$ and the endpoint cut on $y$ for this
positive upper bound, retaining prime $p$. At the higher
primes the local mean of $S_\kappa(N_\kappa)$ is at most
$L^{O(1)}$ by the absolute estimate after (10). There are
at most $\kappa$ roots even when $\pi\mid b$, since $m$ is
then a nonzero constant. Expand $S_1(b)$ absolutely. The
condition $[d_1,d_2]\mid b$ uses primes disjoint from the
small primes. For a product $q$ of $j_0$ small primes, each
class modulo $q$ together with this condition costs
$O(B/(q[d_1,d_2]))$ integers $b$ on the support of $W$,
since $qD_0^2\ll B$. The factor $1/b$ costs $O(1/B)$.
The total bounding main term is therefore at most
$$
 X L^{O(1)}
 \frac{(4\sum_{3\le\pi\le z}1/\pi)^{j_0}}{j_0!}
 \ll_A X L^{-A}.
$$
The sum is over primes. This also bounds the tail in the local
probability space by the same Bonferroni inequality. It proves
the assertion for (11).

### Sizes of the local averages

The estimates below will keep the correct powers of $L$.

1. On a dyadic block,
   $\sum_{b\asymp B} R_z(b)S_1(b)/b\ll1/L$.
   To see this, expand the square and truncate the small primes
   exactly as above in the single variable $b$. The total
   rounding error before division by $B$ is
   $O(D_0^4X^{o(1)})$ and the tail saves any log power.
   The main density is $O((\log z)^{-1}\log z/L)$ by (10).
2. Suppose $R_z(b)=1$. At higher primes $\pi\nmid b$ there
   are exactly $\kappa$ roots for $N_\kappa$ since $\pi>z>K$
   and $p,y$ are primes above the sieving range. The primes
   dividing $b$ affect (10) by at most
   $L^{O(1)}\sum_{\pi\mid b,\,\pi>z}1/\pi\ll L^{O(1)}/z$,
   by restricting the absolute expansion to terms containing
   such a prime. Thus the mean of the high square is
   $O((\log z/L)^\kappa)$ uniformly.
3. At small primes the two forms $m,U$ have distinct roots
   and density of simultaneous survival $O((\log z)^{-2})$.
   For $m,U,V$ we have three distinct roots except at divisors
   of $h$. Their survival density is
   $O((\log z)^{-3}\sigma_3(h))$, where
   $\sigma_i(h)=\prod_{\pi\mid h,\,\pi\ge5}(1-i/\pi)^{-1}$
   for $i=2,3$. Discard the prime 3 for this upper bound.
   These densities multiply the high-prime mean by CRT.

## 5. The enlarged comparison on the original rows

Use the notation of [the short determinant estimate](SHORT_DETERMINANTS.md#1-the-rows-and-the-comparison).
In this section the rows have exactly the original prime $b$
and $m=qjf$ with $f$ in the prescribed cell. Windows are all
padded translates of length $K$ on the rows, with uniform
expectation $\mathbb E$ and total number $T\asymp X$.

For arbitrary real $|\gamma_d|\le1$ on the labels of Section 1 put
$$
 F(U)=\sum_{d\mid U}\gamma_d,\quad C=\sum_d\gamma_d/d,\quad
 Z_x=\frac{\mathbf1_{x\ {\rm prime}}\log x}{2v}R_z(U_x)F(U_x),
 \quad v=\prod_{3\le\pi\le z}\left(1-\frac1{\pi-1}\right).
$$
Here $U_x=(mx-2)/b$, $v\asymp1/\log z$, and window padding has
weight zero. The coefficients are fixed across the rows.
The reciprocal absolute sum and the number of applicable
divisors on each entry are bounded, as in the earlier proof.
We claim that
$$
 \boxed{\mathbb E\left(K^{-1}\sum_{x\in W}Z_x-C\right)^2
    \ll (\log L)^{-3}.} \tag{12}
$$

Subtract $C$ at label 1, adding this label if needed. The
resulting coefficients are uniformly bounded, with reciprocal
sum zero. For the subtracted part use the
[previous estimate (11)](SHORT_DETERMINANTS.md#4-cancellation-across-the-short-gaps)
with only label 1. It is enough to prove (12) in the centered
case $C=0$.

For each prime cell and dyadic block of $b$, majorize the
sum of the **squared** window averages by its sum over all
positive $b,m$, weighted by
$$
 W(b/B)\Psi(m/M)\,R_z(bm) S_1(b) S_1(m).
$$
Take the smooth functions at least 1 on $[1,2]$ and $[1/3,1]$
respectively and nonnegative everywhere. On the genuine rows
all roughness indicators and squares equal 1. In the enlargement
take a separate row for each odd residue class modulo $2b$
solving $mx\equiv2\bmod b$. Thus every admissible prime is in
exactly one row, including when $b$ is even. The enlarged sum
is still divided by the original $T$.

**Off-diagonal.** Each increasing pair occurs in $K-h$ windows.
For fixed $I,B,h$ the expanded sum over pairs has exactly
weight (11) with $\kappa=1$, apart from the prime logarithms,
$1/(4v^2)$ and the two label sums. The prime logarithms can
be divided by $L$ and absorbed into the separate weights.
At the zero frequency, dropping (1) would give $C^2=0$.
The reciprocal absolute sum of the excluded pairs is
$$
 \ll L^2\left(X^{-.205}+\sum_{j>X^{.07}} j^{-2}\right)
$$
by summing over multiples of $p,y$ or of a common prime.
The averaged weights cost at most powers of $L$ after summing
over $b$ by Section 4. Thus the main term saves a power and
the total pair sum is $O_A(X L^{-A})$ for each $A$. This
absorbs all the logarithms, blocks, cells and gaps. The
off-diagonal is negligible **after** the nonnegative
majorization. There is no separate majorization of a signed
off-diagonal on the actual rows.

**Diagonal.** For a fixed $p$ and $R_z(b)=1$, summing over
$m$ in its progression with the weight
$\Psi(m/M)R_z(mU_p)S_1(m)$ costs $O(M/(bL\log z))$.
Indeed the small-prime density in item 3 of Section 4 for
two forms multiplies the high-prime mean in item 2. The
one-variable CRT calculation has error $O(D_0^4X^{o(1)})$
plus an arbitrary log-power saving times $M/b$, by the same
truncation, and $M/b\gg X^{.590}$. Multiplying by the
$O(P/L)$ primes and applying item 1 gives
$O(X/(L^3\log z))$ per cell and block before the entry
weights. The squared entry costs $O(L^2\log^2 z)$ on its
support. There are $O(L^2)$ choices of cell and block and
each entry belongs to $K$ windows. Thus after division by
$TK^2$ the diagonal is
$$
 \ll L\log z/K\ll(\log L)^{-3}.
$$
This proves (12).

Consequently [the mixed estimate (12) and the neighborhood
estimate (13)](SHORT_DETERMINANTS.md#5-mixed-correlations-with-the-genuine-hits)
hold with the new label range. In fact their proofs use only
(12) here, the uniform entry bound, and the bounded second
moment of the exact windows. The [pair-weighted estimate
(15)](SHORT_DETERMINANTS.md#6-windows-weighted-by-both-exact-factorizations)
also extends, by the same fourth moment of the genuine windows.
These are statements on the exact quotient set. This argument
does not extend the earlier fully adaptive estimate (18) with
coefficients depending jointly on the marked data.

## 6. A bound for both genuine residual factorizations

Write $J_p(\mathcal D,\mathcal E)$ for the part of
[the ordered pair sum](SHORT_DETERMINANTS.md#1-the-rows-and-the-comparison)
with $d\mid U$, $e\mid V$ for some $d\in\mathcal D$,
$e\in\mathcal E$ on the increasing pair, counted in both orders.
Both sets lie in the new label range. In particular we may use
the bound when the labels must occupy particular positions in
the true factorizations. Uniformly in the two sets,
$$
 \boxed{J_p(\mathcal D,\mathcal E)
   \ll \left(\sum_{d\in\mathcal D}1/d\right)
        \left(\sum_{e\in\mathcal E}1/e\right)+o(1).} \tag{13}
$$

To prove this, bound the two representation weights by 2
each and sum over all admissible choices of labels. On
genuine pairs $b,m,U,V$ have no prime factors through
$D_0^{1/20}$, so (11) with $\kappa=3$ equals 1. Enlarge
the resulting nonnegative count with the same smooth weights.
By Section 4, for each cell, block and gap the error is
$O_A(XL^{-A})$. For an upper bound on the main term drop
(1) and pull out the two reciprocal sums. The local mean in
$m$ is $\ll \sigma_3(h)/L^3$ by items 2 and 3. For each
$b$ surviving $R_z(b)$ sieve $p,y$ as in
[the earlier two-root bound](ANCHORED_COMPLETIONS.md#two-successive-applications).
At primes at least 5 dividing $b$ the roots also coincide,
so the upper bound is
$$
 \ll (P/L^2)\sigma_2(h)
   \prod_{\pi\mid b,\,\pi\ge5}(1-2/\pi)^{-1}
 \ll (P/L^2)\sigma_2(h).
$$
The last product is bounded since its primes exceed $z$.
Item 1 now gives $O(X\sigma_2(h)\sigma_3(h)/L^6)$ before
the two reciprocal sums. There are $O(L^2)$ cells and blocks
together. The mean of $\sigma_2(h)\sigma_3(h)$ over $h<K$
is bounded by the [divisor expansion](ANCHORED_COMPLETIONS.md#3-which-gaps-can-matter).
Finally the ordered triangular sum has prefactor
$2\lambda D_p(K)=O(L^2/X)$ and $K\asymp L^2$, proving (13).

Thus two labels $as,a's'$ with $s,s'\le X^{.1235}$, or
$\ell s,\ell's'$ with $s,s'\le X^{.1255}$, are covered.
A family of such rectangles of vanishing total reciprocal
product mass contributes $o(1)$ provided the accumulated
errors also vanish, for instance for any fixed power of $L$
rectangles. The arbitrary joint selection in
[the earlier bound (17)](SHORT_DETERMINANTS.md#restrictions-on-the-labels-of-the-two-residuals)
remains useful below $X^{.588}$. The trilinear estimate does
not allow an arbitrary coefficient depending jointly on $d,e$.

## 7. What remains at the full labels

For $d=a\ell$ and $e=a'\ell'$ the individual exponents lie
in $(.3939,.402)$. At $x=.206$, $y_0=.203$, $a=c=.402$
in (9) the third term has exponent about $1.12682$.
Even the smallest possible product exponent exceeds $.7878$.
Thus (2) does not follow for the full labels by this calculation.

There is nevertheless cancellation **at the full labels** in
part of the nonzero spectrum of (2). For any $\chi$ as in
Section 1, keep just $0<|k|\le X^{.063}$ in the Poisson formula
(4)–(5). This piece is $O(X^{.9996})$ uniformly, allowing
arbitrary separate coefficients as before.

Indeed use the first bound of (8) with $F\le X^{.063}$
and drop the Schwartz decay. Up to $X^{o(1)}$ the exponent,
including the residues, is at most
$$
 1+x-y_0+\tfrac12|a-c|-s(x+\max(a,c))
       +(1-t)\,.063 + .000007 . \tag{14}
$$
This follows by retaining $H_0^{-1}$ instead of summing out to
the natural frequency length. A partially occupied first or last
dyadic block changes the exponent ranges by at most $O(1/L)$.
The worst case in (14) is $x=.206$, $y_0=.203$,
$\{a,c\}=\{.3939,.402\}$ for the first three terms since
$s<1/2$. For the fourth use $x+\max(a,c)\ge .5989$ directly.
The resulting first three upper exponents are below
$.99840,.99952,.99781$ respectively and the last is below
$.51$. This proves the claimed saving. These estimates also
absorb the coefficient sums of the finite sieve expansions
in Section 4. We make no claim here that a Bonferroni remainder
for the full labels has been bounded using only low frequencies.

The remaining oscillatory expression is especially explicit.
It has indices $ryd$, $pe$ with $d=a\ell,e=a'\ell'$ and
numerator $4h|k|$, with the weights in (4) and (5). For any
fixed $\epsilon>0$ the range still to control is
$$
 X^{.063}<|k|\le X^\epsilon rBDE/M
 \ \ll X^{.214001+\epsilon}.
$$
The rest is negligible by Schwartz decay. The two large indices
each contain **three specified primes** before the small
multiplier $r$. Bound (6) only uses the norms of the two
collected sequences. An improvement exploiting the separate
prime factors of these indices in this frequency range would
address the remaining rounding errors. Even a full estimate
for them would still leave the test that each complementary
factor is the required prime or product $sr$. The signed
correlation in [equation (14) of the previous note](SHORT_DETERMINANTS.md#subtraction-at-the-prescribed-prime)
remains unresolved.

With $y$ separated from $d$, the
[subsequent argument](THREE_PRIME_INDICES.md#7-consequences-and-the-remaining-loss)
narrows the outstanding frequency interval further and isolates
the contribution of equal prime–frequency pairs in an upper bound.

## 8. Verification

[CongruenceErrors.lean](BitstringSieve/CongruenceErrors.lean)
contains 18 explicit finite proofs. The project audit also
counts the generated equation theorem for `cost`. The explicit
proofs include the reverse implication
from the determinant, uniqueness of the inverse class, the CRT
phase in both directions, the exponent bounds for (2) and the
centering identities. [The independent checks](checks/test_congruence_errors.py)
enumerate inverse classes, compare the small-modulus phases,
check Poisson summation on a Gaussian and evaluate the ranges
by rational arithmetic, including (14). The analytic estimate
(6) is an external theorem. Its application, the sieves and
the asymptotic deductions are arguments in this note outside Lean.
