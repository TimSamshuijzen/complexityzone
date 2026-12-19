# Can prime–semiprime pairs replace two semiprimes?

Write $R=U_S-D_{22}-D_{23}$ in the notation of
[the fifth-root test (8)](FIFTH_ROOT.md#5-a-sufficient-test-involving-only-semiprimes-on-the-double-side).
The requested $\liminf R\le1.405$ remains open. The following results address
the proposed [change of pairing (10)](FIFTH_ROOT.md#a-model-and-a-change-of-pairing).

* **Unconditionally**, that change inside the fifth-root sample would
  force an excess of at least **1.1172** in a specified count outside it.
  The factorization $m\pm2=pr$ keeps the prime $p$ fixed while the
  primality test on $r$ is relaxed. The forced excess is on composite
  $r$ with a prime divisor below the fifth root.
* A quadratic character gives a lower bound **0.03237 minus explicit
  errors** for the very block that the change would empty. On scales
  associated with sufficiently strong exceptional zeros the errors
  tend to zero. This last assertion is conditional.
* An exact identity using only composite anchors isolates a signed
  odd–even difference $J$. The proposed change increases $J$ by exactly
  1. We bound the other terms and give a second sufficient test involving
  only neighboring composites in Section 3. Section 4 proves an
  upper bound of **1.3924** under a stronger, unproved hypothesis
  on arithmetic progressions with the factor parity specified.

## 1. The marked prime and its cofactor

Put $L=\log X$, $T_X=2C_2X/L^2$, $Z=X^{1/5}$ and
$\alpha=1/(1+e)$, with $e=\exp(1)$. Work with gap-two pairs
in $(\sqrt X,X]$. Use **oriented** counts divided by $2T_X$,
summing both orientations. Thus a pair in a symmetric set is counted
once in units of $T_X$. Let $P$ denote the primes, and let $\mathcal L$
consist of products of two primes, each greater than $X^\alpha$.
This is the block of measure $\lambda$ in (10). Both $P$ and
$\mathcal L$ have mass 1 in units of $X/L$, since
$\log((1-\alpha)/\alpha)=1$. Changing the endpoints of fixed
exponent bands has negligible effect here.

Given anchor $m$ and neighbor $n=m\pm2$, mark a prime $p$ with
$$
 n=pr,\quad X^a<p\le X^b,\quad b=99/200,\quad
 t=\log p/L,\quad P^-(r)>y_p=(X^{1/2}/p)^{1/7}.                \tag{1}
$$
We use $a=\alpha$ or $1/5$. Count **each** admissible $p$.
Write $F_a(B)$ for this count with $m$ in population $B$ of
mass $h_B$. The letter $F$ without a subscript denotes the upper
linear sieve function. Exclude $r=1$ and exclude prime $r<p$,
which only changes $o(1)$ since then $n\le X^{2b}$. For prime $r$
the mark is now unique. In particular with $a=\alpha$ the prime
cofactors give precisely the selected semiprimes with least prime
at most $X^b$. Two semiprimes in such a pair satisfy $qs-pr=\pm2$
with $\gcd(p,q)=1$, so $r$ lies in one residue class modulo $q$.

For $B=P,\mathcal L$, or either exact two- or three-prime population
above $Z$, we have
$$
 \begin{split}
 l\,K(a)h_B-o(1)&\le F_a(B)\le H\,K(a)h_B+o(1),\\
 K(a)&=\log\frac{b(1/2-a)}{a(1/2-b)},\\
 l&=14e^{-\gamma}f(7)>7.86035,\qquad
 H=14e^{-\gamma}F(7)<7.86051 .                               \tag{2}
 \end{split}
$$

**Proof.** The exact tests $p\mid n$ and $d\mid r$ are the
single congruence $m\equiv\mp2\bmod pd$. Apply the ordinary
Bombieri–Vinogradov theorem for prime anchors and
[the product progression estimate](SWITCHED_SEMIPRIMES.md#5-retaining-the-two-primes-in-the-interior)
for composite anchors. For two slots use one prime on each side
of that large-sieve proof. The lengths of both groups exceed fixed
powers of $X$, and the small-conductor estimate uses an unrestricted
prime on an interval. Cut the products into boxes as in
[the anchor proof](LARGEST_PRIME.md#2-cancellation-on-larger-families).
The ordered least-prime restriction is preserved. We only need
level $X^{1/2-\epsilon}$ for arbitrarily small fixed $\epsilon$.

All factors of the squarefree odd sieve divisor $d$ are below $p$.
Thus $pd$ recovers its marked prime as its largest factor, and
the sum of absolute progression errors has no extra multiplicity.
The anchors are units at the primes of $d$. For the principal term
the restriction $p\nmid m$ may be dropped with error
$O(L^{O(1)}X^{-a})$ per anchor, by summing $1/\varphi(d)$
and using the bounded number of large factors of $m$.
Equivalently the progression proof retains the unit condition
before this removal.

The density for $p$ is $1/(p-1)$. Sieve the cofactor with the
remaining level $X^{1/2-\epsilon}/p$. The sieve parameter tends to
7 as $\epsilon\downarrow0$, uniformly since $t\le0.495$.
The product through $y_p$ contributes
$2C_2 e^{-\gamma}7/((1/2-t)L)$ asymptotically. By partial summation
the mark contributes $dt/t$. Now
$\int_a^b dt/(t(1/2-t))=2K(a)$. Fixed interior exponent boxes,
followed by refinement and removal of the level loss, give (2)
for either orientation. No distribution result for prime $r$ on
that progression is used.

### Where a missing pair would have to reappear

Let $O_B$ be the part of $F_\alpha(B)$ with
$y_p<P^-(r)\le Z$ and $r$ composite. The remaining part $I_B$
has $n$ free of primes through $Z$. Indeed $p>Z$, and a prime
cofactor below $Z$ would violate $r\ge p$. As $K(\alpha)<4.6$,
(2) gives the unconditional inequality
$$
 \boxed{\quad |(O_{\mathcal L}-O_P)-(I_P-I_{\mathcal L})|
                       \le 0.0007+o(1).\quad}                 \tag{3}
$$
It is important that the two tests have the same $p$ range and
cofactor cutoff, with the same leading anchor mass.

Suppose along a subsequence the fifth-root joint distribution
converges to (10) of the previous note, keeping the labels
$(\Omega,u)$ used there. The prime-cofactor part of
$I_P-I_{\mathcal L}$ then tends to
$$
  2\big(1-\log((1-b)/b)\big)=2(1-\log(101/99)).
$$
The factor 2 comes from doubling the mixed block and deleting
the selected semiprime block. For composite cofactors in $I_B$,
$n$ has three or four factors. Its **least** prime's mark is
determined by the labels, and these contributions agree for
$P$ and $\mathcal L$. Other marks need not have identical laws.
There are at most two of them on a triple. On a four-prime
product even three marks are impossible since $3\alpha+1/5>1$.
Repeated factors can be discarded at cost $o(1)$.
Thus the loss in this difference is at most $2(M_3+M_4)$ using
[the masses in (2)](FIFTH_ROOT.md#1-the-factor-lists-and-their-measures).
Consequently the model requires
$$
 \boxed{\quad O_{\mathcal L}-O_P\ge
  2(1-0.02001)-2(0.40610+0.014892)-0.0007-o(1)
                  \ge1.1172-o(1).\quad}                       \tag{4}
$$
In particular an isolated change leaving the two outside counts
equal is impossible. The model as originally stated gives no
values for those counts. A proof of $\limsup(O_{\mathcal L}-O_P)
<1.1172$ would rule it out for the integers, but would still have
to address other possible changes of pairing.

## 2. Lower bound on the deleted block with explicit sign errors

Let $Y=X^{2/11}$. Among integers free of primes through $Y$,
even positive factor counts are exactly the possibilities two
and four, counting multiplicity. Write $W$ for this even
population with $\mathcal L$ removed. Its mass satisfies
$$
 h_W\le\log(9/2)-1+
 \int_4^{11/2}\left(\omega(u-1)-
                 \frac{1+\log(u-2)}{u-1}\right)\,du<0.54343.
$$
This uses the [factor-list measures](FIFTH_ROOT.md#1-the-factor-lists-and-their-measures)
with their domain extended to $11/2$. In the last integral we
overcount by allowing five factors.

Take any family of primitive quadratic characters $\chi$ with
conductor $q\to\infty$ and $q=X^{o(1)}$. Define
$$
 D_\chi=\sum_{\substack{Y<p\le X/Y\\\chi(p)=1}}\frac1p,\qquad
 P_\chi=N(\mathcal L,\{p\text{ prime}:\chi(p)=1\}),
$$
where $N$ uses the oriented normalization above. Then
$$
 \boxed{N(\mathcal L,\mathcal L)+P_\chi+22D_\chi
                       \ge0.03237-o(1).}                      \tag{5}
$$
This holds for every such family. Its usefulness depends on
the size of the two error terms.

For the proof use [the shifted character estimate](SAME_PARITY.md#3-a-shifted-character-estimate)
at level tending to $1/2$. It applies with either sign of the
shift. Its bilinear proof only needs one prime separated from
the other factors, both groups longer than $X^{1/6}$ up to
fixed factors. Here each slot exceeds $Y$. Apply it to the
two-prime and four-prime boxes defining our anchors. If a
sieving prime divides an anchor in the reverse estimate,
retain the unit condition and then remove it as in (2), with
total reciprocal cost $O(L^{O(1)}/Y)$ per anchor. For small
conductors the local primes dividing $q$ are removed first as
in the cited proof. As $q<Y$ eventually, the final tests
$(1+\chi(n))/2$ on the sifted neighbors are exact indicators.

1. With anchor in $\mathcal L$ count positive-sign neighbors free
   of primes through $Y$. The lower bound is
   $(11/4)e^{-\gamma}f(11/4)=2\log(7/4)>1.11923$, up to $o(1)$.
2. With anchor in $W$ count positive-sign neighbors free of
   primes through $X^\alpha$. The upper bound is
   $h_W e^{-\gamma}F(1/(2\alpha))/(2\alpha)=2h_W$, up to $o(1)$.
   This uses the upper formula $e^{-\gamma}F(s)=2/s$ for
   $1\le s\le3$.

Classify a neighbor in the first count. If it is in $\mathcal L$
charge it to the desired block. If it is in $W$, reversing the
pair pays for it from the second count unless the original
$\mathcal L$ member has negative sign. Otherwise the neighbor has
an odd number of prime factors and positive sign. Its prime case
costs $P_\chi$. Every remaining exception has a composite member
whose character disagrees with $(-1)^\Omega$. It contains a prime
$p$ counted in $D_\chi$. Reversal uses exactly the same gap
and the normalization is preserved.

To bound the cost, mark such a prime on the exceptional composite.
For the reversed exceptions the composite has two factors. For
the forward exceptions it has three or five. After the mark these
are disjoint cofactor lengths. Put $v=1-\log p/L$. The combined
cofactor mass in units $X/(pL)$ is bounded by the mass of **all**
$Y$-rough integers through $X/p$, namely
$(11/2)\omega(11v/2)+o(1)\le11/2+o(1)$. At the endpoint
$X/p$ near $Y$ one can use the prime number theorem as an upper
bound. Away from the endpoint this is the usual uniform Buchstab
estimate. As in [the split-slot estimate](SAME_PARITY.md#4-paying-for-primes-with-the-wrong-sign),
put the restriction $\chi(p)=1$ on the marked slot, using an
unrestricted prime in a different slot for Siegel–Walfisz.
Upper-sieve its neighbor through $Y$ at level tending to $1/2$.
The multiplier is $(11/2)e^{-\gamma}F(11/4)=4$.
This gives $22D_\chi+o(1)$ **once** for the three lengths
together. Subtraction gives (5).

For example, consider the conditional case of primitive quadratic
characters with real zeros $1-1/(\eta\log q)$ of unbounded quality
$\eta$, on scales $X=q^{\sqrt\eta}$. Then $D_\chi=o(1)$ by
[Tao and Teräväinen, Proposition 3.5 (3.22)](https://arxiv.org/pdf/2109.06291#page=17).
The [prime endpoint bound](SAME_PARITY.md#5-the-prime-endpoint)
also gives $P_\chi=o(1)$ on these scales by their (3.25).
The endpoint proof still applies since all prime factors of
$\mathcal L$ exceed $X^{1/100}$. Thus the deleted block has
liminf at least 0.03237 on those scales. This argument supplies
no such family of characters in general and gives no bound of
1.405 even on these scales by itself.

## 3. A sufficient condition using only composite neighbors

Return to the original cutoff $Z$. Use indices $2,3,4$ for
exact lengths above $Z$, index 1 for a prime, and set
$$
 N_{ij}=N(i,j)=N_{ji},\quad N_i=\sum_jN_{ij},\quad
 G_{ij}=N(i,j;\,g_i),\quad G_i=\sum_jG_{ij}.
$$
The last two count with the **anchor's** weight
$g_i=2w_{P^-(m)}-1$. Its limiting value is $g(u)=u/3-1$.
Thus $U_S=\sum_{i=2,3}(N_{i1}-G_{i1})$ and
$D_{22}+D_{23}=G_{22}+G_{23}+G_{32}$. Rearrangement gives
$$
 \begin{split}
 R&=C-N_{22}-2N_{23}-H_0,\\
 C&=N_2+N_3-G_2-G_3,\\
 H_0&=(N_{33}-G_{33})+(N_{24}-G_{24})+(N_{34}-G_{34})\ge0.
 \end{split}                                                  \tag{6}
$$
The last sign follows already from $w_p\le1$.

Here is a way to handle **all** the remaining terms using (1).
In this section $a=1/5$ and the weight on the marked count is
one for a two-factor anchor and two for a three-factor anchor.
Denote by $E$ the part of $F_{1/5}(2)+2F_{1/5}(3)$ with
**composite** $r$. Each other mark gives a semiprime neighbor
with least prime at most $X^b$. Let $B_{\rm end}\ge0$ count the
missing semiprime neighbors with least prime above $X^b$, with
the same anchor weights. Then
$$
 N_{22}+2N_{23}=F_{1/5}(2)+2F_{1/5}(3)-E+B_{\rm end}.
$$
The coefficient 2 for row three uses the exact symmetry
$N_{32}=N_{23}$. To count $C$, sieve the neighbor of each
two- and three-factor anchor with weight $1-g_i$ through
$X^{1/14}$ first. Denote the result by $C_0$. Write $L_0$
for the part with $X^{1/14}<P^-(n)\le Z$. Thus $C=C_0-L_0$.
In particular $E$ and $L_0$ both concern **two composites**.
Their overlap enters with opposite signs, giving
$$
 R=C_0-F_{1/5}(2)-2F_{1/5}(3)
                +E-L_0-H_0-B_{\rm end}.                       \tag{7}
$$

The upper sieve for $C_0$ at level tending to $1/2$ has
parameter 7, so $C_0\le Hh+o(1)$ with the same $H$ as (2).
Put $h=\int_2^5(1-g)s$ and $w=M_2+2M_3$ for the two anchor
masses in (7). By the outward computation below,
$$
 Hh-lw\log(297/2)<-74.186
$$
where $K(1/5)=\log(297/2)$. This proves **unconditionally**
$$
 \boxed{R\le E-L_0-H_0-B_{\rm end}-74.186+o(1).}               \tag{8}
$$
In particular $\liminf(E-L_0)\le75.591$ suffices for the
requested $1.405$. This is an open estimate. The large constants
arise from counting every marked divisor before testing its
cofactor. The bound also permits retaining both nonnegative
corrections in (8).

The [overlap calculation](COFACTOR_OVERLAP.md) gives a lower
bound of 0.7818 on the weight cancelling between the two counts
in the limit. It also bounds the signed difference above by
78.3127 up to vanishing errors and isolates a comparison of
prime and three-prime neighbors of the same semiprime population.
The 75.591 test is still open.

For size comparison only, under a product model extended to
these smaller cutoffs, the anticipated $E-L_0$ is about 75.55.
For the initial count replace $H$ by $14e^{-\gamma}$, for the
marked count replace $l$ by $14e^{-\gamma}$, and for $C$ and
the marked semiprime count use $(1+M)h$ and
$w\log(396/101)$ respectively. The two replacements at parameter
7 are approximations using the limiting rough density. This
comparison does not imply the needed inequality.

## 4. Which signed correlation carries the change?

Let $O_i=N_{i1}+N_{i3}$ and $E_i=N_{i2}+N_{i4}$ count odd
and even numbers of prime factors of the neighbor, respectively.
In this section all members are free of primes through $Z$.
Set
$$
 J=\tfrac12(O_2-E_2)+(O_3-E_3),\quad A=N_2/2-G_2-G_3.
$$
This is a weighted correlation with the negative of Liouville's
function on the neighbor. The anchors in $J$ are all composite.
Since $N_{21}=O_2-E_3+N_{34}$ and $N_{31}=O_3-N_{33}$,
$$
 R=A+J+G_{24}+N_{34}+G_{34}-(N_{33}-G_{33}).                  \tag{9}
$$
Under the change of pairing of size $t$ in Section 6 of the
previous note, $N_{21}$ increases by $t$, $N_{22}$ decreases
by $t$, and $A$ and the corrections stay fixed. Thus $J$
increases by exactly $t$. This includes the removal of the
whole block when $t=1$.

Since $g\le2/3$, the corrections in (9) are at most
$5N_4/3-N_{33}/3+o(1)$. The positive and negative masses of
$1/2-g$ on the two-factor row are below 0.62824 and above
0.01087 respectively, with the negative part taken in absolute
value. The mass of $g$ on the three-factor row exceeds 0.16120.
Using [the unconditional anchor bounds (3)](FIFTH_ROOT.md#2-sieve-the-neighbor-through-the-fifth-root)
gives
$$
 R\le 1.7298+J-N_{33}/3+o(1).                                \tag{10}
$$
With the [additional distribution assumption (9)](FIFTH_ROOT.md#a-conditional-obstruction-at-level-085)
of the previous note, needed here only for the composite
populations with fixed lengths and bands, this improves to
$1.3781+J-N_{33}/3+o(1)$. At that level,
$\liminf(J-N_{33}/3)\le0.0269$ would suffice.

### A conditional bound below 1.405

Here is a precise strengthening of that distribution assumption
which handles both the selected block and the full score.
For either orientation $n=m\pm2$, take $\mathcal B$ to be a
composite anchor population as in (2), also permitting four
factors, with any fixed least-prime band above $Z$. Assume
along the same sequence of $X$ that, for each sign $\sigma=\pm1$,
$$
 \sum_{\substack{d\le X^{17/20}\\d\mid P_{\rm odd}(Z)}}
 \left|\#\{m\in\mathcal B:d\mid n,\ (-1)^{\Omega(n)}=\sigma\}
             -\frac{\#\mathcal B}{2\varphi(d)}\right|=o(T_X), \tag{11}
$$
where $P_{\rm odd}(Z)$ is the product of odd primes through $Z$.
This includes the $d=1$ test. Even that term asks for cancellation
with Liouville at the fixed shift. Ordinary progression estimates
without the sign condition do not supply (11).

Apply the linear sieve to each of the two nonnegative sequences
separately. At parameter $17/4$, each sifted row of mass $h$
is bounded below by $lh/2-o(1)$ and above by $Hh/2+o(1)$
**for each parity**, now writing $l=2.77415$, $H=2.84106$.
Apply the lower bound to the even neighbors of $\mathcal L$.
The only unwanted neighbors are the complementary semiprimes
and the four-factor products. Reverse and apply the upper bound
to their even neighbors, which include all $\mathcal L$ members.
This gives
$$
 N(\mathcal L,\mathcal L)
   \ge (l-H(0.38630+0.014892))/2-o(1)
   \ge 0.8171-o(1).
$$

For the score, combine the coefficients of $A$ and $J$ **before**
applying the bounds. Their weights on the anchor are

| Anchor | Odd neighbor | Even neighbor |
|---|---:|---:|
| Two factors | $1-g$ | $-g$ |
| Three factors | $1-g$ | $-1-g$ |

Let $a_2^+,a_2^-$ denote the two parts of $\int gs_2$, separated
at $u=3$, and $a_3=\int gs_3$. The positive mass in this table
is $M_2-a_2^++2a_2^-+M_3-a_3$, and the negative magnitude is
$a_2^++M_3+a_3$. Thus (9) implies
$$
 \begin{aligned}
 R&\le \frac H2(1.38630-0.20456+2(0.128767)+0.40610-0.16120)\\
  &\quad-\frac l2(0.20456+0.40608+0.16120)
                +\frac{5H}{3}(0.014892)+o(1)\\
  &\le \boxed{1.3924+o(1)} .                                   \tag{12}
 \end{aligned}
$$
In particular this would prove the requested bound along those
scales. The gap between (11) and available distribution estimates
is substantial. The exceptional-zero argument in Section 2 only
treats the block and does not establish (11).

## 5. Checks and scope

[SemiprimePairing.lean](BitstringSieve/SemiprimePairing.lean)
checks the even factor lengths, the character sign implication,
the reversal charge and numerical implication (5), the algebra
of (9), the bound on its correction, (10) with explicit input
errors, the 0.0269 criterion and the change in $J$. The progression
estimates, sieve arguments, numerical integrations and conditional
estimate (12) are outside Lean.

[The bounds script](checks/semiprime_pairing_bound.py) uses the
earlier delayed tables with spacing $10^{-5}$ and integer scale
$10^{11}$. It encloses the logarithm in the factor densities by
integrating $1/x$ with rectangles. For lower bounds on logarithms
of isolated rational numbers it uses a positive partial sum for
$\operatorname{atanh}$ after range reduction. In (3) the
unrounded tables give $H-l<0.000147$, so $4.6(H-l)<0.0007$.
Other products and
differences use opposite endpoints for the two signs.
At $Y=X^{2/11}$ the outward forward and reverse bounds give
$1.11923-2(0.54343)=0.03237$. The script also compares four
nearby cutoffs. The upper bound on the tail deliberately includes
five factors when they are possible.

[The finite experiment](checks/semiprime_pairing.py) independently
checks (7) and (9) with the finite weights. It checks the selected
block by trial division on small inputs, and compares the score to
the [earlier implementation](checks/fifth_root.py). The table uses
the finite singular series as before. At these sizes some
$y_p$ are below 2. In particular these numbers do not estimate the
asymptotic error in (3).

| $X$ | Selected block | $O_{\mathcal L}-O_P$ | $A$ | $J$ | Correction in (9) | $R$ |
|---:|---:|---:|---:|---:|---:|---:|
| $10^6$ | 0.783570 | −0.922259 | 1.008213 | 0.079716 | −0.037348 | 1.050581 |
| $10^7$ | 0.842339 | −0.899812 | 0.896980 | 0.049603 | −0.037767 | 0.908816 |
| $10^8$ | 0.885534 | −0.824448 | 0.907874 | 0.031806 | −0.048747 | 0.890934 |

Run from this directory with Python and NumPy.

~~~sh
python checks/semiprime_pairing_bound.py
python checks/semiprime_pairing.py 1000000 10000000 100000000
~~~
