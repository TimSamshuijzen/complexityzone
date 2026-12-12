# Two composite members near the end of the sieve

## Result

Let $P=p_N$. Write $D_N(\alpha,\beta)$ for the number of starts $a\ge 2$
with $a+2<P^2$ for which **both** $a$ and $a+2$ are composite and

$$
P^-(a)>p_n^\alpha,\qquad P^-(a+2)>p_n^\beta,\qquad
p_n^2\le a+2<p_{n+1}^2.
$$

Here $P^-$ denotes the least prime factor. Both cutoffs use the window of
the **larger** member. Let $E_N$ be the cumulative full-depth twin
expectation from [the survival study](SURVIVAL.md).

For all sufficiently large $P$, uniformly for $15/16\le\alpha,\beta\le1$,

$$
\boxed{\displaystyle
\frac{D_N(\alpha,\beta)}{E_N}
\ll \left(1-\alpha+\frac1{\log P}\right)
    \left(1-\beta+\frac1{\log P}\right).}
$$

The implied constant is absolute. The restriction $15/16$ gives convenient
room in the error estimates. In particular,

$$
\limsup_{N\to\infty}\frac{D_N(\alpha,\alpha)}{E_N}
\ll (1-\alpha)^2
\qquad(\alpha\uparrow1).
$$

This proves the upper bound posed at the end of the survival study. It
leaves open a matching lower bound and the leading coefficient. A shortage
of twin primes is still compatible with the bound.

**Proof status.** The argument below is unconditional. Lean checks
[Quad.quadratic_bound](BitstringSieve/Quadratic.lean) with an explicit
[Distribution](BitstringSieve/MovingPairs.lean) hypothesis on unsieved
integer points. Sections 3–4 below prove that input on paper. In particular,
the Fourier estimate and the verification of the ranges in which it applies
are outside the Lean build. The proof uses no distribution conjecture about
primes or semiprimes.

## 1. Two factor ranges

First take a common endpoint $L^2$ and integer cutoffs $z,w$. A composite
pair surviving these cutoffs gives

$$
a=cd,\qquad c=P^-(a)>z,\qquad q=P^-(a+2)>w,\qquad cd\equiv-2\pmod q.
$$

Both $c$ and $q$ are below $L$, since each is at most the square root
of its composite. We retain primality of $q$. For $c$ we keep only the
small-prime restrictions. This relaxation works even when a member has
more than two prime factors.

Split $c,q$ into bands $[C,2C)$ and $[B,2B)$ starting at $z,w$ and
doubling their lower endpoints. For fixed $q$ and $C<L$ take

$$
S=\{(c,d): C\le c<2C,\ 1\le d\le H,\ cd\equiv-2\pmod q\},
\qquad H=\lfloor L^2/C\rfloor.
$$

Every relevant start occurs as $cd$ in one of these rectangles.
Enlarging the region to a rectangle or counting a start more than once
only increases the upper bound.

For a prime sieve cutoff $R=p_m\le\min(z,w)$, keep the points for which

$$
F(c,d)=cd(cd+2)
$$

has no prime factor up to $R$. In one residue square modulo a prime
$\ell$, a surviving point has $u\ne0$ and $uv$ outside the residues
$\{0,-2\}$. The change of coordinates $(u,v)\mapsto(u,uv)$ is a bijection
on the part with $u\ne0$. Thus the fraction of good pairs is exactly

$$
1-g(\ell)=(1-1/\ell)(1-\nu_\ell(\{0,2\})/\ell).
$$

There are $3\ell-2$ bad pairs at odd primes and **three** at $2$.
The product of good fractions is $V(R)=\rho_1(R)\rho_2(R)$, with the
subscripts denoting the singleton and twin patterns. This identity concerns
the residues in a complete square. We have made no independence assumption
about prime occurrences.

## 2. What the unsieved estimate must supply

Put $X=CH(q-1)/q^2$. For squarefree $r\le R$ require the following
bound for **every** pair of residue classes modulo $r$,

$$
\left|\#\{(c,d)\in S:(c,d)\equiv(u,v)\pmod r\}-\frac X{r^2}\right|
\le \frac X{r^2}\frac rR. \tag{1}
$$

In [Grid.lean](BitstringSieve/Grid.lean), `GridLevel` specifies the
residues separately at the primes dividing $r$, which is equivalent by
the Chinese remainder theorem. Summing (1) over the disjoint bad
assignments gives, for $g(r)=\prod_{\ell\mid r}g(\ell)$,

$$
\left|\#\{(c,d)\in S:r\mid F(c,d)\}-Xg(r)\right|\le Xg(r)r/R.
$$

The sieve of [ProductSieve.lean](BitstringSieve/ProductSieve.lean)
now bounds the number surviving through $R$ by

$$
C_0 X \rho_1(R)\rho_2(R). \tag{2}
$$

Here are details of the recurrence. Write $T_n(r)$ for the count after
excluding primes through $p_n$ and requiring $r\mid F$, with all prime
factors of $r$ greater than $p_n$. For $\ell=p_{n+1}$ and $r$ supported
above $\ell$, we have $T_{n+1}(r)=T_n(r)-T_n(r\ell)$. Set

$$
A=55+163,\quad
s_n=1+\log p_n+\sum_{j=1}^n\frac{\log p_j}{p_j},\quad
W_n=V(p_n)s_n^A,\qquad f(t)=\left(\frac{6A}{A+\log t}\right)^A.
$$

The exponents come from the singleton and twin bounds in
[ClassSieve.lean](BitstringSieve/ClassSieve.lean). Multiplying their
weight inequalities gives $W_{n+1}\ge (1+2g(\ell))W_n$. Induction with
$t=R/r\ge1$ gives

$$
|T_n(r)-Xg(r)V(p_n)|\le Xg(r)f(t)W_n.
$$

At depth zero this follows from $1/t\le f(t)$, since $t f(t)$ is
nondecreasing. When $2A\log\ell\le\log t$, one can use the recurrence
at both $r$ and $r\ell$ because $r\ell\le R$ and $f(t/\ell)\le2f(t)$.
Otherwise $f(t)W_n\ge V(p_n)$ and $0\le T_{n+1}(r)\le T_n(r)$ suffice
for the two sides. With $r=1,n=m$, the bound
$s_m\le3(1+\log R)$ gives (2) with $C_0=1+(18A)^A$.

## 3. A rectangle estimate by an elementary fourth moment

We only need a power saving for prime moduli. A stronger estimate is
available in [I. E. Shparlinski, *Modular Hyperbolas*, equation (10)](https://arxiv.org/pdf/1103.2879#page=14).
For completeness, the following weaker bound suffices.

Let $q$ be an odd prime, $b\ne0\bmod q$, and let $I,J$ be intervals of
consecutive integers of lengths $U,V$. Then

$$
\#\{(x,y)\in I\times J:xy\equiv b\pmod q\}
=\frac{q-1}{q^2}UV+
O\left(q^{3/4}\log^2(2q)+\frac{U+V}{q}\right). \tag{3}
$$

To see this, write $e_q(t)=\exp(2\pi i t/q)$ and
$K(h,k)=\sum_{x\in\mathbb F_q^\times}e_q(hx+k/x)$.
Orthogonality gives

$$
\sum_{h,k\bmod q}|K(h,k)|^4=q^2 M,
$$

where $M$ counts ordered quadruples of nonzero elements with the same
pair sum and the same pair sum of inverses. If the common sum is nonzero,
the sum of inverses determines the product, so the first pair has at most
two possible matching ordered pairs. At sum zero there are $(q-1)^2$
matches. Hence $M\le3(q-1)^2$.

For $(h,k)\ne(0,0)$ the $q-1$ distinct pairs $(\lambda h,k/\lambda)$,
$\lambda\ne0$, all give the same sum by a change of variable. Consequently
$|K(h,k)|\le 3^{1/4}q^{3/4}$. For intervals of length at most $q$, Fourier
expansion of their indicators gives the main term at $(0,0)$ and sums
$K(h,bk)$ at the other frequencies, up to signs. Each unnormalized
interval transform has sum of absolute values $O(q\log(2q))$, by summing
the geometric-series bound $\min(q,q/(2|h|))$ for
$0<|h|\le q/2$ and allowing $q$ at zero. The inversion factor is
$q^{-2}$, giving the first error term.

For longer intervals, split each into full blocks of length $q$ and one
remainder. Full block pairs contribute the exact main term. A full block
paired with a remainder contributes one solution per nonzero residue in
the remainder, differing from its main term by at most one. Only the two
remainders need the Fourier bound. This proves (3).

## 4. Verification of (1) at all required scales

Fix large $P=p_N$. Choose $R=p_m$ as the largest prime at most
$P^{1/50}$. Bertrand's postulate gives $R>P^{1/50}/2$, so $m\le N$
and $\log P\le100\log R$ for large $P$. The number of bands is
controlled by

$$
J_\alpha=\left\lceil(1-\alpha)\log P/\log2\right\rceil+1,\qquad
J_\beta=\left\lceil(1-\beta)\log P/\log2\right\rceil+1.
$$

For every integer $L\le P$ with $P<L^2$ the moving-window argument
will use

$$
z=\left\lceil L/2^{J_\alpha+2}\right\rceil,\qquad
w=\left\lceil L/2^{J_\beta+2}\right\rceil.
$$

For $15/16\le\alpha,\beta\le1$ both denominators are at most
$16P^{1/16}\le16 L^{1/8}$. Thus $z,w\ge L^{7/8}/16\ge L^{4/5}$
for large $P$, uniformly over the entire range of $L$. We have

$$
R\le L^{1/25},\qquad L^{4/5}\le C,q<L,\qquad
H\le L^{6/5},\qquad CH\ge L^2/2,\qquad X\ge L/4.
$$

Fix the two classes modulo $r\le R$. Substitute $c=u+rx,d=v+ry$.
The new variables range over intervals of lengths $U=C/r+O(1)$ and
$V=H/r+O(1)$. Since $r<q$, translation modulo $q$ by
$ur^{-1}$ and $vr^{-1}$ turns the congruence into a product equal to
$-2r^{-2}\bmod q$. This residue is nonzero. Translations can be made
with any integer representatives, so (3) applies directly.

The difference between its main term and $X/r^2$ is
$O((C+H+1)/q)=O(L^{2/5})$. The same bound handles $(U+V)/q$.
Together the errors are $O(L^{3/4}\log^2(2L))=O(L^{4/5})$.
The allowed error in (1) is at least

$$
\frac X{rR}\ge \frac{L^{23/25}}4.
$$

The exponent gap proves (1) with the stated constant one for all sufficiently
large $P$, simultaneously in every parameter. This proves the exact
hypothesis `Distribution` used in Lean. In particular there is no need to
accumulate an additional error over the rectangles.

## 5. Summing the bands and restoring the moving cutoffs

For $q\in[B,2B)$ the quantity $X$ is at most $L^2/B$. The elementary
prime count in [FactorBands.lean](BitstringSieve/FactorBands.lean)
gives at most $10B/\log R$ such primes when $B\ge R$.
Also $\rho_1(R)\log R\le1$. For the latter, sieve the harmonic sum
up to $R$. At each prime $\ell$ the deleted part is at most $1/\ell$
times the previous sum, by dividing the deleted integers by $\ell$.
Only the term at one survives.

Consequently (2) summed in a single pair of bands costs at most

$$
10 C_0 \frac{L^2\rho_2(R)}{\log^2 R}.
$$

There are at most $(J_\alpha+2)(J_\beta+2)$ pairs of bands, since
$2^{J_\alpha+2}z\ge L$ and $2^{J_\beta+2}w\ge L$.
This is the source of the **product** in the final bound.

To verify the moving cutoffs, split the starts with $a+2<L^2$ according
to whether $4p_n\ge L$. In that case,

$$
p_n \le 2^{J_\alpha}\lfloor p_n^\alpha\rfloor
\quad\Longrightarrow\quad
z\le\lfloor p_n^\alpha\rfloor.
$$

Indeed $p_n^{1-\alpha}\le P^{1-\alpha}$ and
$\lfloor t\rfloor\ge t/2$ for $t\ge1$. The argument for $w$ is identical.
Thus these starts are covered by the fixed-cutoff estimate. In the other
case Bertrand gives $p_{n+1}\le2p_n\le\lfloor L/2\rfloor$, and the start
can be counted at the next smaller endpoint. Starting at $L=P$ and
halving until $L^2\le P$ gives a geometric sum of squares bounded by
$2P^2$. The remaining initial segment contributes at most $P$.

Finally $\rho_2(R)\ll\rho_2(P)$ follows from monotonicity of
$\rho_2(p_n)s_n^{163}$ and $s_N/s_m\le300$. The same weight at zero
gives $\rho_2(P)\ge[3(1+\log P)]^{-163}$, so the initial $P$ is
$O(P^2\rho_2(P)/\log^2 P)$. Using the telescoping lower bound
$E_N\ge(P^2-1)\rho_2(P)$ and
$J_\alpha+2\le4(1+(1-\alpha)\log P)$, and likewise for $\beta$,
proves the result. The constants are far too large to predict finite counts.

### Consequences

* To first order in $1-\alpha$, the loss from the common power cutoff
  is accounted for by pairs with exactly one composite member. The error
  after dropping double composites is at most quadratic in the iterated
  limit. The earlier linear bound on the total loss alone could not show this.
* For fixed $d\ge2$ the number of double composites surviving $p_n/d$
  is $O_d(E_N/\log^2 P)$. For $p_n\ge\sqrt P$, use
  $\alpha=\beta=1-2\log d/\log P$, for which $p_n^\alpha\le p_n/d$.
  Earlier windows have $a+2<4P$ and their total length is absorbed as above.
* An exact inclusion–exclusion check is possible. If $B(u,v)$ counts
  all survivors at powers $u,v$, then for windows from $5^2$ onward
  $D(\alpha,\beta)=B(\alpha,\beta)-B(1,\beta)-B(\alpha,1)+B(1,1)$.
  The bound controls this mixed difference without estimating any of the
  four counts asymptotically.

## 6. Numerical test with two independent choices of cutoff

[The joint experiment](checks/quadratic.py) follows $6k-1,6k+1$
separately. The tested exponents start at $0.80$, for which every window
from $5^2$ already excludes factors 2 and 3. The code compares
$q^{100}$ with $p_n^i$ using integers. It records the last tested
stage that each member survives, then sums the resulting two-dimensional
histogram. The exponents in the experiment include values outside the
proved uniform range. The endpoint $P=100003$ means the last member is
in $[25,10000600009)$, with $E=34{,}539{,}484.4884$ for this range.

Write $PP,CP,PC,CC$ for counts by primality of the smaller and larger
members in that order. The scaled column is $CC/[E(1-\alpha)(1-\beta)]$.
The final column is the odds ratio $CC\cdot PP/(CP\cdot PC)$.

| $\alpha$ | $\beta$ | $CC$ | Scaled | Odds ratio |
| ---: | ---: | ---: | ---: | ---: |
| 0.90 | 0.90 | 1,091,717 | 3.1608 | 0.9981 |
| 0.90 | 0.95 | 544,271 | 3.1516 | 0.9966 |
| 0.95 | 0.90 | 545,631 | 3.1595 | 0.9998 |
| 0.95 | 0.95 | 271,845 | 3.1482 | 0.9976 |
| 0.95 | 0.99 | 54,358 | 3.1476 | 0.9949 |
| 0.97 | 0.97 | 97,816 | 3.1467 | 0.9977 |
| 0.98 | 0.98 | 43,279 | 3.1326 | 0.9922 |
| 0.99 | 0.99 | 10,716 | 3.1025 | 0.9790 |

The scaled count ranged from 3.1025 to 3.2210 across all 100 combinations.
A separate enumeration of products of two primes reproduced all 100
double-composite counts at this endpoint. For these exponents each surviving
composite has just two prime factors counted with multiplicity. Indeed
$p_n^{2.4}>4p_n^2$ for $p_n>32$, and checking the next allowed factor
in the smaller windows gives the same conclusion.

### A stronger question

For a single member the rough-number model in the
[survival study](SURVIVAL.md) suggests a composite-to-prime ratio
$\lambda(\alpha)=\log((2-\alpha)/\alpha)$ for $2/3<\alpha\le1$.
If these ratios carried over to the mixed pairs and the odds ratio
tended to one, we would expect
$CC\sim PP\,\lambda(\alpha)\lambda(\beta)$ for fixed exponents below one.
Combining that prediction with the Hardy–Littlewood prediction
$PP/E\to e^{2\gamma}/4$ gives a limiting scaled coefficient
$e^{2\gamma}\approx3.1722$ as the exponents tend to one.
This is a heuristic. The observed counts are nested and the bound above
does not determine the coefficient. The [follow-up on the linear term](MIXED.md)
bounds both mixed counts and isolates the cancellation needed for the
expected constant at gap two. Section 7 relates their sum to the original
sieve losses via the quadratic bound above.

### Reproduce

From the Lean directory, with Python and NumPy,

```sh
python -B checks/test_quadratic.py
python -B checks/quadratic.py 1009 3163 9973 31607 100003 --grid
lake build
```

The tests compare the joint histogram with trial division, the diagonal
with the earlier survival program, and the local residue counts with
direct enumeration for small squarefree moduli.
