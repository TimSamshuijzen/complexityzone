# Summing the mixed terms over denominators

In [equation (15) of the relative phase calculation](RELATIVE_PHASE.md#5-a-single-remaining-sum)
there are three regions of input conductors. We can now

* **remove the entire small-left region** for the original
  products $ab\ell sr$ and $pqjf$,
* remove the small-right region too when $s$ is a prime with
  $X^{.075}\le s\le X^{.119}$, and
* replace the rest of the small-right region by just the
  principal character on the right, with $d$ within a power
  of $\log X$ of $\sqrt X$.

The proof uses the coefficients on different denominators
together. First one conductor divides all the denominators
in a mean square. Then a congruence between two long products
determines the modulus up to a short multiplier. This produces
a bilinear sum of Kloosterman fractions. The range calculation
uses [Pascadi, Theorem 1.1](https://arxiv.org/pdf/2611.34917#page=2).

The [subsequent analysis of the multiples](PRINCIPAL_MULTIPLES.md)
removes this last principal character for the whole sample.
The large-large contribution, including pairs of primitive
characters at a prime modulus, is still present. **The bound
$.094$ for the whole discrepancy remains open.**

## 1. Statement

Keep the [original intervals, boxes and normalization](JOINT_SPECTRUM.md#1-statements-and-conventions).
Write $Q=\sqrt X$, $L=\log X$, $e(y)=\exp(2\pi i y)$ and
$\lambda=L/(\mathfrak S Y)\asymp L^2/X$. In particular

$$
 F(\alpha)=\sum_{m=ab\ell sr} e(\alpha m),\qquad
 T(\alpha)=\sum_{t=pqjf} e(\alpha t).
$$

Each letter denotes a prime except for the option $s=1$.
Multiplicities on integers are bounded. Split $F=F_0+F_1$,
where $F_0$ uses $s$ prime in $[X^{.075},X^{.119}]$.
Intersect the existing boxes with this condition or its
complement. Keep the $1.01$ mesh and the prime $f$ interval
on the other side exactly as before.

Write $c_d(n)=\sum_{a\in U_d} e(an/d)$, where $U_d$ is the
unit group. For a transform $B(\alpha)=\sum b_n e(n\alpha)$ put

$$
 R_d(B;\beta)=\sum_n b_n e(n\beta)c_d(n),\qquad
 C_d(B,h;\beta)=\sum_n b_n e(n\beta)c_d(n-h).
$$

Use the weight $W$, constant $C_Q$ and character coefficients
of [the complete numerator formula](RELATIVE_PHASE.md#2-a-complete-numerator-sum-for-the-original-count).
Let $\mathcal B$ be the expression in (15) restricted to
$k_F>d X^{-.057},\ k_T>d X^{-.02}$, retaining the relative
character tests (13)–(14). Take the parameter $\epsilon=.001$
in that formula. Any fixed finite list of its additional tests
is allowed.

For a sufficiently large fixed $B_0$ we obtain

$$
 \boxed{\begin{aligned}
 \Delta(G_H)={}&\mathcal B+\mathcal P(F_1)+o(1),\\
 \mathcal P(F_1)={}&\frac{\lambda}{C_Q}
  \sum_{Q/L^{B_0}\le d\le 2Q}\frac1{\varphi(d)}
  \int_{\mathbb R} W(d/Q,X\beta)e(2\beta)
    C_d(F_1,-2;\beta)\overline{R_d(T;\beta)}\,d\beta .
 \end{aligned}} \tag{1}
$$

There is no character sum in $\mathcal P$. Here
$c_d(m+2)$ has the plus sign because the left product is
shifted up by two. The small-left analogue pairs $R_d(F)$
with $\overline{C_d(T,2)}$. We will prove this analogue is
$o(1)$ and that $\mathcal P(F_0)=o(1)$.

## 2. A conductor shared by many denominators

We can undo the relative masks on the two mixed regions at
cost $o(1)$ by [the phase bound](RELATIVE_PHASE.md#1-phase-estimate).
They are separate restrictions on the two inputs before those
masks are applied. In either region let $k$ be the smaller
primitive conductor and write the larger one as $d/v$.
For $X^{.465}<d\le2Q$ the table before (13) there gives

$$
 k\le X^{.072},\qquad v\le X^{.037} .
$$

Indeed the small-right row starts above $X^{.488}$. All primes
on either side exceed $X^{11/150}$ up to an immaterial constant.
In particular the large-conductor character receives only
products coprime to $d$. A summand with gcd $g>1$ depends on
the numerator modulo $d/g$ and contributes only if $g\mid v$.

Work on a dyadic block $d\asymp D$, with $D\le Q$, taking
$D=Q$ for the last block, and set $V=Q/D$. We show that
on a dyadic range $k\asymp K$ the mixed integral before
normalization is bounded by

$$
 \boxed{X L^{O(1)}
       \left(X^{-.09}+K^{-1/2} V^{-1/4}\right).} \tag{2}
$$

We state this for $|X\beta|\ll L V$. The rest can be discarded
with arbitrary logarithmic saving by the decay and overlap
estimates in [Section 2 of the preceding note](RELATIVE_PHASE.md#2-a-complete-numerator-sum-for-the-original-count).
One may make extra selections by denominator and character,
separately on either side. The constants in the powers of $L$
are independent of $D,K$. We give the logarithmic bookkeeping
since a bound with an $X^{o(1)}$ loss here would be insufficient.

### Mean values with a common multiple

For a fixed Dirichlet polynomial with bounded or fixed
divisor-bounded coefficients, on $n\asymp N$, normalize by
dividing by $N$. Sum the squared absolute values integrated
over $|\tau|\le W_0$, $W_0\ge1$, for primitive characters of
moduli $q'\asymp J$ **divisible by $k_0$**. The bound is

$$
 L^{O(1)}\left(1+\frac{J^2 W_0}{k_0 N}\right). \tag{3}
$$

Here lengths and moduli are at most fixed powers of $X$.
To see the improvement over unrestricted moduli, on any
interval of length $H$ use the primitive Gauss expansion and
orthogonality to bound the character square sum by the additive
square sum on reduced fractions of those moduli. Indeed at
one modulus the factor from character orthogonality divided
by the squared Gauss sum is $\varphi(q')/q'\le1$.
Distinct fractions have spacing $\gg k_0/J^2$ on the circle
since their cross difference is a nonzero multiple of $k_0$.
The additive large sieve therefore costs $H+O(J^2/k_0)$.
Use [the short interval proof of hybrid mean values](FORCED_PRIME.md#mean-squares-of-the-character-coefficients)
with intervals of logarithmic width comparable to $1/W_0$.
Their ordinary length is $O(1+N/W_0)$, the integral costs
$O(W_0^2)$ and each coefficient occurs for measure $O(1/W_0)$.
The normalized squared coefficient norm is $O(L^{O(1)}/N)$,
giving (3) since $J^2/k_0\gg1$ on a nonempty family.

For a single modulus $q'$ replace $J^2/k_0$ by $q'$ using
ordinary character orthogonality. Both bounds also hold with
the integral replaced by the sum of squared suprema on unit
time intervals. Apply the integral estimate to the polynomial
and its derivative on enlarged intervals and use Sobolev.
The derivative adds only logarithms.

### Small conductor

Use [the factor marking and Mellin transfer](JOINT_SPECTRUM.md#2-two-counts-for-the-same-level-of-coefficients).
We may set aside a repeated prime dividing $d$ on the left,
with squared norm $O(X^{.8} L^{O(1)})$ as there. This costs
$O(X^{.9}L^{O(1)})$ in the pairing, also for projected
character subsets. Every $d$ has boundedly many prime factors
above the roughness cutoff, so there are only boundedly many
assignments of marked positions for each $d$. For one such
assignment let $g$ be their product. After removing them,
the lifted primitive character $\chi$ of conductor $k\mid d/g$
has Gauss scalar at most $\sqrt k/\varphi(d/g)$.

In the norm over $\beta$ the unmarked product contributes
$\ll\sqrt X/g$ times a normalized Mellin norm. More explicitly
use the weighted transfer [equation (6) in the Gauss calculation](GAUSS_PAIR.md#mellin-transfer-without-a-power-loss)
with time weight $(1+|\tau|/(C L V))^{-10}$ for a fixed $C$.
The input polynomials are prime sums normalized by their
scales, with the remaining coprimality restrictions imposed.
The factor $g^{i\tau}$ has unit magnitude.

At least two unmarked factors have scale $\gg X^{.1929}$.
On the left any three of $a,b,\ell,r$ exceed $2Q$ in product,
and on the right so do any three primes. Keep two such
positions, bounding the others trivially. For these two, of
lengths $N_i$, an upper bound uniform in $d$ on the unit
interval $[j,j+1]$ is

$$
 U_i(\chi,j)=\sup_{j\le\tau\le j+1}
  \left|N_i^{-1}\sum_{\pi\text{ in interval}}
                   \chi(\pi)\pi^{i\tau}\right|+O(1/N_i).
$$

Take a positive constant in the error. Only boundedly many
primes were excluded by the other divisors of $d$. Thus a
bound $b_\chi$ for the normalized norm, independent of $d$,
is a constant times

$$
 \sum_{j\in\mathbb Z}(1+|j|/(C L V))^{-5}U_1(\chi,j)U_2(\chi,j).
$$

Here we used the sum of the unit interval norms to bound
their square sum norm. By Cauchy–Schwarz and (3) with $k_0=1$
on dyadic time ranges,

$$
 \sum_{k\asymp K}\ \sum_{\chi\bmod k}^{*} b_\chi\ll L^{O(1)}
 \qquad(K^2 V\ll X^{.179}< X^{.1929}). \tag{4}
$$

The star denotes primitive characters. The errors in $U_i$
satisfy the same bound since their squared sum up to time
$W_0$ costs $O(K^2 W_0/N_i^2)$. We can sum over the bounded
number of choices of the two positions. Including the Gauss
scalar, the small-side coefficient has norm at most
$L^{O(1)}\sqrt{kX}\, b_\chi/d$.

### Large conductor

Use a single prime of scale $P$ (choose $p$ or $b$) and the
remaining product of scale $R$, with
$X^{.203}\ll P\ll X^{.206}$ and $PR\asymp X$. For fixed $v$
the two normalized polynomials $A,B$ have coefficients
independent of the larger conductor $d/v$. Coprimality to $v$
may be imposed in both. Write

$$
 Z_{d,v}=\sum_{\psi\bmod d/v}^{*}
 \left(\int_{\mathbb R}
 (1+|\tau|/(C L V))^{-10}
 |A(\psi,\tau)B(\psi,\tau)|^2\,d\tau\right)^{1/2}.
$$

The sum of the norms including Gauss scalars costs at most
$L^{O(1)}\sqrt{X/(dv)}\, Z_{d,v}$. We claim

$$
 \sum_{\substack{d\asymp D\\ k\mid d,\ v\mid d}} Z_{d,v}^2
 \ll L^{O(1)}
 \frac{D\sqrt V}{vP}
 \left(1+\frac{D^2 V(k,v)}{v^2 kR}\right). \tag{5}
$$

First restrict time to $|\tau|\le W_0=2^j C L V$, $j\ge0$.
Apply Cauchy–Schwarz across characters to the supremum of
$A$ times the integrated norm of $B$. For $A$ the local
fourth moment from the polynomial $A^2$ costs
$L^{O(1)}(1+D W_0/(vP^2))$ by the single modulus estimate.
Here $D V/v\gg X^{.463}$ exceeds $P^2$. The sum of squared
suprema therefore costs $L^{O(1)}D\sqrt{W_0}/(vP)$ by
Cauchy–Schwarz with the number of characters. For $B$ sum
globally by (3) with $J=D/v$ and
$k_0=k/(k,v)$ since $k\mid d$. This proves (5) after
summing the dyadic time ranges with the decaying weight.

Taking the square root of (5), multiplying by $v^{-1/2}$
and summing in $v$ by the triangle inequality gives

$$
 \sum_{\substack{d\asymp D\\k\mid d}}
   \left(\sum_{v\mid d,\ v\le X^{.037}}v^{-1/2} Z_{d,v}\right)^2
 \ll L^{O(1)}\left(\frac{D\sqrt V}{P}+\frac{D}{k\sqrt V}\right).
 \tag{6}
$$

Indeed $D^2 V^2=X$ and $(k,v)\le v$ leave sums of $1/v$
and $1/v^{3/2}$ after taking the square roots.

The final shifted Gauss entry is bounded by $\sqrt{2d}$.
For fixed $\chi$ on the small side the product of the scalar
and norm bounds therefore costs $X L^{O(1)} b_\chi\sqrt k/D$
times the sum over $k\mid d$ of the inner expression in (6).
There are $O(D/k)$ such denominators. Cauchy–Schwarz and (6)
give the factor

$$
 \frac{\sqrt k}D\sqrt{\frac Dk}
 \left(\frac{D\sqrt V}P+\frac D{k\sqrt V}\right)^{1/2}
 \ll X^{-.09}+k^{-1/2}V^{-1/4}.
$$

Finally apply (4). This proves (2). The $k^{-1/2}$ saving
uses the shared multiple in (3). The $V^{-1/4}$ saving uses
the local fourth moment.

### Reduction to a principal character

Choose $B_0$ sufficiently large. Equation (2), summed over the
logarithmically many boxes and blocks, discards $d<Q/L^{B_0}$
or $k>L^{B_0}$ with error $o(1)$ after normalization. For
$1<k\le L^{B_0}$ on the remaining blocks, Siegel–Walfisz on
one free prime and partial summation for $|X\beta|\ll L^{B_0+1}$
give arbitrary logarithmic saving. The twist costs only a
fixed power of $L$, and removing boundedly many primes is
harmless. In particular its normalized additive sum before
the scalar is $O_A((X/g)L^{-A})$ for each $A$. Summing squares
on the numerator grid uses the factor $\varphi(d)$ and the
squared scalar $k/\varphi(d/g)^2$, so the total norm saves
arbitrary logarithms even after summing the remaining
polylogarithmic number of small characters per $d$.

For $k=1$ put back the entire opposite vector. The added
pairs outside the conductor regions were already negligible
by [the separate selections in Sections 3–5](RELATIVE_PHASE.md#4-which-input-conductors-can-remain).
In this central range a principal input automatically satisfies
the small-input cutoff, including $d>X^{.488}$ where required.
The earlier estimates apply to the subdivided boxes too.
The principal coefficient is exactly $R_d/\varphi(d)$ by
averaging over numerators. Thus the two remaining mixed terms
have precisely the form in (1) and its small-left analogue.

## 3. Distribution of the long products near the square root

Here is the arithmetic estimate we need for the opposite
vector. We use the dispersion approach of
[Fouvry and Radziwiłł, Sections 3–4](https://arxiv.org/pdf/1812.00562#page=6).
The range below is derived directly for the rough products
in this problem.

Write $m\asymp M$, $n\asymp N$, $MN\asymp X$, with

$$
 M\asymp X^{1/2-\delta},\qquad N\asymp X^{1/2+\delta},
 \qquad 0\le\delta\le.021 .
$$

The exponents may depend on $X$. Use real bounded coefficients
$\alpha_m,b_n$ from independent prime-product boxes. In addition to boundedness we need
only that $b$ is supported on integers all of whose prime
factors exceed $X^{11/150}$, and that it satisfies Siegel–Walfisz
on twists by characters of logarithmic modulus,
including restriction to units of one further modulus $\le X$.
More explicitly, for every fixed $A,C$ and every nonprincipal
character of modulus $\le L^C$ we require
$\sum_{(n,v)=1} b_n\chi(n)\ll_{A,C} N L^{-A}$ uniformly in
$v\le X$. This holds by summing on one prime of power size
and deleting the boundedly many primes dividing $v$. It also
holds with separate subinterval restrictions on the factors.

Let $a=2$ or $-2$, $Q/L^C\le D\le2Q$ for fixed $C$. Given
any $A$, choose a sufficiently large $J_0=J_0(A,C)$. If
$N\ge Q L^{J_0}$, then

$$
 \sum_{\substack{l\asymp D\\(l,2)=1}}
 \left|\sum_{mn\equiv a\bmod l}\alpha_m b_n
    -\frac1{\varphi(l)}\sum_{(mn,l)=1}\alpha_m b_n\right|
 \ll_{A,C} X L^{-A}. \tag{7}
$$

The same result holds on any fixed finite union of these
dyadic blocks. We will choose $J_0$ only after fixing all
desired logarithmic savings.

### Dispersion and its zero frequency

Take nonnegative smooth majorants $\Phi(m/M),\Psi(l/D)$ of
the two dyadic intervals, compactly supported away from zero.
For units $r\bmod l$ write
$B_l(r)=\sum_{n\equiv r\bmod l} b_n$ and
$B_l=\sum_{(n,l)=1}b_n$. Cauchy–Schwarz bounds the square of
the left side of (7) by a constant times $M D$ times

$$
 \sum_{l\ {\rm odd}}\Psi(l/D)\sum_{(m,l)=1}\Phi(m/M)
       \left(B_l(a\bar m)-B_l/\varphi(l)\right)^2 .
 \tag{8}
$$

Here $\bar m$ is the inverse modulo $l$. We seek a bound
$O_A((MN^2/D)L^{-2A})$ for (8).

Apply Poisson summation in the progression of $m$ for each
unit residue. Frequency zero contributes

$$
 M\widehat\Phi(0)\sum_{l\ {\rm odd}}\frac{\Psi(l/D)}l
       \sum_{r\in U_l}|B_l(r)-B_l/\varphi(l)|^2 .
$$

The unweighted sum of these variances over the block is
$\ll_{A'}N^2 L^{-A'}$ for any prescribed $A'$ on choosing
$J_0$ large enough. Indeed character orthogonality leaves the
nonprincipal characters, with weight $1/\varphi(l)$. Write
$l=kv$ with primitive conductor $k$. For $k\le L^{B'}$ use
Siegel–Walfisz and $\sum_{l\asymp D}1/\varphi(l)\ll L^{O(1)}$.
For larger $k$, fix $v$ and impose $(n,v)=1$ in the coefficients.
The multiplicative large sieve gives the bound

$$
 \frac{L^{O(1)}}D\sum_{v\ll D/L^{B'}} (N+(D/v)^2)N
 \ll L^{O(1)}(N^2/L^{B'}+DN).
$$

Choose $B'$ and $J_0$ large. This proves the zero-frequency
estimate without a distribution assumption at moduli of size
$Q$ for the original products.

### The nonzero frequencies

We use the following form of
[Pascadi's bilinear bound, Theorem 1.1](https://arxiv.org/pdf/2611.34917#page=2).
For complex sequences supported on $1\le u,v\le Y$ and
$0<|\theta|\ll Y^{4/3}$,

$$
 \left|\sum_{(u,v)=1} c_u d_v e(\theta\bar u/v)\right|
 \ll \|c\|_2\|d\|_2 Y^{11/12+o(1)} . \tag{9}
$$

In the applications $\theta$ is an integer. Extend shorter
sequences by zero. The smooth transforms let us restrict the
nonzero Poisson frequencies to
$0<|j|\le X^{.0001}D/M$, up to a negligible tail by repeated
integration by parts. Fixed constants in the cutoff are harmless.

For the term containing $(B_l/\varphi(l))^2$ in (8) the
nonzero frequencies carry $c_l(j)$ with
$|c_l(j)|\le(l,j)\le |j|$. Relative to $MN^2/D$ the cost
is $\ll L^{O(1)}(1+X^{.0001}D/M)^2/D$, a power saving.

For the term linear in $B_l(r)$, each $j$ gives, up to constants,

$$
 \sum_l \Psi(l/D)\frac M l\widehat\Phi(jM/l)
       \frac{B_l}{\varphi(l)}
           \sum_{(n,l)=1} b_n e(ja\bar n/l)
$$

with the oddness condition included in the $l$ coefficient.
Apply (9) with $Y\asymp N$. The two norms are bounded by
$O(\sqrt N)$ and $O(L^{O(1)}\sqrt D\,MN/D^2)$.
After summing in $j$, the cost relative to $MN^2/D$ is at most

$$
 X^{.0001+o(1)}\,\frac DM \sqrt{\frac ND}\,N^{-1/12}.
$$

The exponent apart from $.0001+o(1)$ is
$3\delta/2-(.5+\delta)/12\le-143/12000$.

For the quadratic term first take $n_1=n_2$. We bound the
original diagonal and its zero frequency separately. For
each $m,n$ the possible $l$ divide $mn-a\ne0$, so the original
diagonal is $O(MN L^{O(1)})$ by the divisor bound on average.
Indeed $\sum_{w\ll X}\tau(w)\tau(|w-a|)\ll XL^{O(1)}$ away
from $w=a$ by Cauchy–Schwarz. The zero frequency costs $O(MN)$.
The ratio $D/N$ is as small a logarithmic power as needed.

For $n_1\ne n_2$ write $n_2-n_1=h l$, where
$0<|h|\ll N/D$. This step uses the **sum over denominators**.
The roughness of $n_1$ gives $(n_1,h)=1$ since $|h|\le
X^{.021+o(1)}$. Thus $(n_1,l)=1$ is equivalent to
$(n_1,n_2)=1$. Reciprocity gives exactly

$$
 \frac{\overline{n_1}}{l}\equiv
       -h\frac{\overline{n_2}}{n_1}+\frac1{n_1 l}\pmod 1 ,
 \tag{10}
$$

where each inverse is taken modulo the displayed denominator.
Indeed $h l\equiv n_2\bmod n_1$. The last phase
$e(ja/(n_1 l))$ may be replaced by 1. Even with $O(N^2)$
pairs per $h,j$, the relative cost is bounded by
$O((N/D)(1+X^{.0001}D/M)^2/(ND))$.

It remains to separate the variables without paying an extra
factor $N/D$. Integrality and oddness of $l$ together require
$n_2-n_1\equiv h\bmod 2|h|$. Detect this with a normalized
additive character average, whose absolute weights sum to one.
The remaining coefficient from the modulus and Poisson summation
is $M/D$ times

$$
 G_j(y)=\Psi(y)y^{-1}\widehat\Phi(jM/(Dy)),\qquad
 y=\frac{n_2-n_1}{hD}.
$$

The Fourier transform of $G_j$ has bounded $L^1$ norm uniformly
in $j$. Two derivatives suffice by smooth compact support and
rapid decay of the derivatives of $\widehat\Phi$. Fourier
inversion in **one difference** introduces separate linear
phases in $n_1,n_2$, absorbed into their coefficients without
changing the norms. There is no cost depending on $N/(|h|D)$.
The support of $G_j$ already selects positive $l$ on the
correct scale.

Now apply (9) with $Y\asymp N$ and $\theta=-jah$. This
integer is nonzero and of size $\ll X^{.0001}N/M$, well
within the range of (9). The cost per $h,j$ is
$\ll(M/D)N^{2-1/12+o(1)}$. The total relative to $MN^2/D$
is at most

$$
 X^{.0001+o(1)}\,\frac ND\frac DM\,N^{-1/12}
   = X^{.0001+2\delta-(.5+\delta)/12+o(1)} .
$$

Since $2\delta-(.5+\delta)/12\le-17/12000$, the saving is
a fixed power. This proves (7).

## 4. Inserting the progression estimate into the mixed terms

For either product transform $B$ we use

$$
 |R_d(B;\beta)|\ll
 \frac{X}{L(1+X|\beta|)}+O_A(XL^{-A})
 \quad(d\le2Q,\quad X|\beta|\le L^{B_0+2}).
 \tag{11}
$$

To prove this, fix the positions of all primes dividing $d$
and their values. There are boundedly many assignments. Let
$g$ be their product with multiplicities. On this choice
$|c_d(n)|\le(d,n)\le g$, and $c_d(n)$ is constant. Choose
a free long position and sum over its prime by the prime
number theorem and partial summation. The interval sits at
scale $X/(g w)$ where $w$ is the product of the other free
positions. Integration by parts in the prime density gives
$O(X/(g w L(1+X|\beta|)))$, with arbitrary logarithmic
saving in the error. The boundedly many forbidden prime
values cost a power saving. For fixed other variables the
chosen position lies in a bounded number of intervals on
this scale. On the left this follows from retaining dyadic
boxes meeting a fixed product range. On the right each fixed
choice of other variables leaves only boundedly many mesh
cells for the chosen prime, since the mesh ratio is fixed and
the total product is comparable with $X$. The reciprocal sums
on the other prime ranges are bounded, proving (11).
In particular the $\beta$ integral of this bound on the
central range is $O_{B_0}(\log L/L)$.

For the other vector $B$ and $a=\pm2$ use

$$
 C_d(B,a;\beta)=
 \sum_{l\mid d}\mu(d/l)\,l\sum_{n\equiv a\bmod l} b_n e(n\beta).
 \tag{12}
$$

Only odd $l$ can contribute. For odd $l$ subtract the comparison
$\varphi(l)^{-1}\sum_{(n,l)=1} b_n e(n\beta)$.
For $l\le Q/L^{C_1}$ the sum of absolute discrepancies is
$\ll_A X L^{-A}$ for any desired $A$ by taking $C_1$ sufficiently
large. Here and below $|\beta|\le L^{B_0+2}/X$.

Here are details on logarithmic margins in this assertion.
Split into the original boxes and separate one long prime
from the rest. The two scales $M',N'$ have product comparable
to $X$ and are at least fixed powers of $X$. For moduli
$l\asymp D'$ and conductor $k\le L^{B'}$ the nonprincipal
character sums save arbitrary logarithms on that prime.
For the remaining primitive characters fix $v=l/k$ and use
Cauchy–Schwarz and the multiplicative large sieve on the two
factors. The cost is

$$
 \ll\frac{L^{O(1)}\sqrt X}{D'}
 \sum_{v\ll D'/L^{B'}}
 \sqrt{(M'+(D'/v)^2)(N'+(D'/v)^2)}
 \ll XL^{O(1)}
 \left(L^{-B'}+\frac1{\sqrt{M'}}+\frac1{\sqrt{N'}}+
                         \frac{D'}{\sqrt X}\right).
$$

All estimates hold with separate upper endpoints on the two
variables. Two applications of partial summation insert the
weight $e(\beta mn)$ at cost $O((1+X|\beta|)^2)$, also in (7).
Take $A$ large compared with $B_0$ and all fixed box losses,
then $B',C_1$ large. This avoids any need for a uniform bound
in individual moduli near $Q$.

The sum of comparison terms in (12) is negligible in (1).
First remove the coprimality from their inner sums. At most
boundedly many primes dividing $d$ can occur, all above
$X^{11/150}$, so the error is $O(X^{1-11/150+o(1)})$ per
$d$ after summing the divisors with their weights. The
remaining coefficient is

$$
 \sum_{\substack{l\mid d\\ l\ {\rm odd}}}\mu(d/l)l/\varphi(l).
$$

By multiplicativity this vanishes for nonsquarefree $d$ and
has absolute value $1/\varphi(d)$ otherwise. There is already
a factor $1/\varphi(d)$ outside the integral in (1).

For the discrepancies, summing over $d$ first gives the
multiplier

$$
 l\sum_{\substack{Q/L^{B_0}\le d\le 2Q\\l\mid d}}
        \frac1{\varphi(d)}
 \ll L^{O(1)} .
 \tag{13}
$$

For $l>Q/L^{C_1}$ this is $O_{C_1}((\log L)^2)$ since
$d=l v$, $v\le2L^{C_1}$ and $d/\varphi(d)\ll\log L$.
Thus the smaller moduli already save arbitrary logarithms.
For the larger ones, (7) suffices for every group with
$N\ge Q L^{J_0}$, choosing $J_0$ after $C_1$.
To apply the bounds uniformly under the integral, first
majorize (11) independently of $d$, then sum absolute
discrepancies at fixed $\beta$ before integrating.

### All of the right product

Take the short variable $qj$ and the long variable $pf$.
Their length exponents range over $[.48,.5]$ and $[.5,.52]$
up to constant factors. All hypotheses of (7) hold unless
$qj\gg Q/L^{J_0}$. In this endpoint region both $q$ and $j$
lie within a factor $O(L^{J_0})$ of their upper endpoints,
$X^{.24}$ and $X^{.26}$. By the prime number theorem

$$
 \sum_{q,j\ {\rm endpoint}}\frac1{qj}
            \ll_{J_0}(\log L)^2/L^2 .
$$

For fixed $q,j$ and odd $l\le2Q$ the progression has at
most $O(X/(qj l)+1)=O(X/(qj l))$ possible integers $pf$
because $qj\le Q$. If $(qj,l)>1$ there are none. Each $pf$
has bounded multiplicity, even when combining mesh cells.
The comparison costs $O(X/(qj\varphi(l)))$. Summing these
bounds over $Q/L^{C_1}<l\le2Q$ costs at most
$O(X(\log L)^4/L^2)$ including all endpoint products.
This step uses absolute values and works at every $\beta$.
After (13), the integral of (11) and multiplication by
$\lambda$, the normalized endpoint cost is

$$
 O((\log L)^7/L)=o(1).
$$

This proves the claimed removal of the small-left region.

### Part of the left product

For $s$ prime of exponent $U\in[.075,.119]$, choose
$a\cdot b\cdot s$ or $a\ell s$, together with its complementary
product. The three other length exponents
satisfy $A\in[.201,.202]$, $B\in[.203,.204]$,
$E\in[.1929,.2]$. One of $A+B+U,A+E+U$ always lies in

$$
 [.479,.499]\ \cup\ [.501,.521].
$$

For $U\le.09$ choose the first. Otherwise the second is in
$[.479,.521]$. If it is within $.001$ of $.5$, increasing
it by $B-E\in[.003,.0111]$ works. Make this choice on the
box scales and take the longer group for $N$. Bounded
multiplicative changes in lengths are harmless in (7).
Now $.001\le\delta\le.021$, so $N\ge Q L^{J_0}$ eventually.
This gives $\mathcal P(F_0)=o(1)$ and completes (1).

## 5. What remains

The principal term in (1) can be localized further using the
same proof. Let $f_1(m)$ be the coefficients of $F_1$ and put

$$
 E_l(\beta)=
 \sum_{m\equiv -2\bmod l} f_1(m)e(m\beta)
 -\frac1{\varphi(l)}\sum_{(m,l)=1} f_1(m)e(m\beta).
$$

For $Q/L^{C_1}<l\le2Q$ define the explicit weight

$$
 K_l(\beta)=l\sum_{\substack{v\ge1\\ Q/L^{B_0}\le lv\le 2Q}}
 \frac{\mu(v)}{\varphi(lv)}W(lv/Q,X\beta)
              \overline{R_{lv}(T;\beta)} .
$$

By (11)–(13) we have

$$
 \mathcal P(F_1)=\frac{\lambda}{C_Q}
  \int_{|X\beta|\le L^{B_0+2}} e(2\beta)
       \sum_{\substack{Q/L^{C_1}<l\le2Q\\l\ {\rm odd}}}
          K_l(\beta) E_l(\beta)\,d\beta+o(1).
$$

This displays the signs across the short list of multiples $lv$.
A sufficient bound to remove this term is

$$
 \sup_{|X\beta|\le L^{B_0+2}}
 \sum_{\substack{Q/L^{C_1}<l\le2Q\\l\ {\rm odd}}}|E_l(\beta)|
       \ll \frac{X}{L(\log L)^4}.
$$

Indeed (11) and (13) give an integrated bound
$O((\log L)^3/L)$ for the maximum weight. The grouping in
Section 4 need not exist for $F_1$. For example at $s=1$
the smaller of two complementary groups has exponent at
most $.406$, far from the range proved in (7).

The [calculation of the multiplier and the three-factor estimate](PRINCIPAL_MULTIPLES.md)
now prove this sufficient bound with arbitrary logarithmic
saving. The two Möbius signs give $\mu(v)^2$ for $(l,v)=1$.
Grouping $sr,\ell,ab$ gives the required absolute discrepancy
estimate. Thus (1) reduces to $\Delta(G_H)=\mathcal B+o(1)$.
An upper bound on the large-large contribution at the
individual shift two is still needed.

## 6. Verification

[CrossModuli.lean](BitstringSieve/CrossModuli.lean) contains
25 finite proofs, including the principal projections, spacing
and moment calculations, dispersion identities, exact inverse
switch, exponent margins and product groupings.
The analytic estimates and the application of the cited
Kloosterman fraction theorem are mathematical proofs in this
note. They have not been formalized in Lean.

[The independent checks](checks/test_cross_moduli.py) compare
both principal projections with direct sums through modulus 70,
compute the dispersion square by finite Fourier inversion
at both shifts, and check 520 ordered reciprocal phases and
the rational endpoints.
