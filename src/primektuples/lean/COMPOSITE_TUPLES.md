# A signed count with at least two composites for every pattern

This is a route back from the [gap-two sign problem](HYBRID_SIGNS.md#5-the-part-that-still-sees-the-twin-discrepancy)
to the full pattern in the paper. I obtain a comparison
with **no all-prime or one-composite starts in the new sum**.
It allows every member to be restricted to numbers with
few prime factors, with a quantitative error from that
restriction. The remaining signed asymptotic is open.

For twins the new sum tests only composites. At $k>2$
it still uses primality information at up to $k-2$ positions.
The result below is a mathematical argument for review.
[CompositeTuples.lean](BitstringSieve/CompositeTuples.lean)
checks the finite identity, a covering lemma, exponent
comparisons and the limit transfer **given** the analytic
estimate for the correction. The analytic estimates
themselves are outside Lean.

## 1. Statement

Let $\mathcal H$ be any fixed set of $k\ge2$ distinct
nonnegative integers and $P$ the indicator of primes.
On $X<n\le2X$ put $L=\log X$ and choose constants
$$
     0< b/(k-1)<a<c,\qquad kc+b<1,\qquad (k-1)c+b<1/2.                 \tag{1}
$$
For **every** $k$ this works for any $0<b<1/4$ by
choosing $a,c$ close enough to $b/(k-1)$. Indeed
$k b/(k-1)+b\le 3b$. For $k=2$ one may instead use
$$
          (b,a,c)=(0.2600,0.2605,0.2610)                         \tag{2}
$$
by the factored-modulus estimate in Section 3.
Take a fixed smooth function $F$ equal to one on $[0,a]$,
zero on $[c,\infty)$, with $0\le F\le1$. Use the ordinary
Möbius function including on integers with square factors,
and define
$$
 A_X(m)=\sum_{d\mid m}\mu(d)F(\log d/L),\qquad
 t(n)=\#\{i\in\mathcal H:n+i\text{ is composite}\},
$$
$$
 W_X(n)=\begin{cases}
 (t(n)-1)\displaystyle\prod_{i\in\mathcal H} A_X(n+i)&t(n)\ge2,\\
 0&t(n)<2.
 \end{cases}
$$
Here primes have weight one on the interval. Any nonprime
member at a contributing start is at most $3X$ and has
largest prime factor at most $3X^{1-a}$. Indeed if $p$
is larger then $m=pv$ with $1<v<X^a$, and the terms
containing $p$ vanish while $\sum_{d\mid v}\mu(d)=0$.

Write $N_{\mathcal H}(X)$ for the number of prime-tuple
starts on this interval. Let $s\ge10$ be real and set
$Y=X^{1/s}$. Call a start rough if no prime through $Y$
divides $D(n)=\prod_{i\in\mathcal H}(n+i)$. For every
fixed $J>0$ I get
$$
 \boxed{N_{\mathcal H}(X)=\sum_{X<n\le2X\atop n\ \rm rough}W_X(n)
     +O_J(X/L^J)+O\left(\frac{X}{L^k}
                   \exp(-b s(\log s+\log\log s)+O(s))\right).}               \tag{3}
$$
The constants can depend on the fixed pattern and profile.
The errors are uniform in $s$. With no roughness condition
the first error alone suffices. For fixed $s$ and large $X$
each retained member has at most $\lfloor s\rfloor$ prime
factors with multiplicity. Indeed a product of $\lfloor s\rfloor+1$
factors above $Y$ eventually exceeds $3X$.
At fixed $s$ one may also exclude repeated prime factors
at an additional cost $o_s(X/L^k)$ by summing square
divisors with base above $Y$ and using the divisor bound.

This has two forms useful for the conjecture.

* At fixed desired precision the factor counts are bounded
  independently of $X$. The loss as $s$ grows is smaller
  than every fixed exponential in $s$.
* For $s=C\log L/\log\log L$ with fixed $C>0$ the second
  error is $O(X/L^{k+bC-o(1)})$. Thus one can prescribe
  an arbitrary log saving by choosing $C$ and $J$.

For admissible $\mathcal H$ let $\mathfrak S(\mathcal H)$ be
its singular series. A sufficient and necessary condition
for `HardyLittlewood` in the paper is
$$
 \lim_{s\to\infty}\limsup_{X\to\infty}
 \left|\frac{L^k}{\mathfrak S(\mathcal H)X}
     \sum_{X<n\le2X\atop n\ \rm rough} W_X(n)-1\right|=0.       \tag{4}
$$
There is no claim of an inner limit for one fixed $s$.
The necessity follows by subtraction at $X,2X$. Conversely
(3) and (4) give the dyadic asymptotic. Sum the dyadic
pieces of a prefix down to its square root, bounding
smaller starts trivially. Replacing the local inverse
log powers by the endpoint value in the main terms gives
relative error $O(1/\log X)$ by the geometric series with
weights $1+j$ for piece $j$. This gives the prefix
asymptotic with exactly the constant of the paper.

## 2. Finite cancellation

Abbreviate $A_i=A_X(n+i)$ and $P_i=P(n+i)$. The exact identity is
$$
 W_X(n)=\prod_i P_i+\mathcal E(n),\qquad
 \mathcal E(n)=(k-1)\prod_i A_i-\sum_i P_i\prod_{j\ne i}A_j .    \tag{5}
$$
Each nonzero term in the sum over $i$ is the whole
product of the $A_i$ since $P_i=1$ implies $A_i=1$.
There are $k-t(n)$ such terms. At $t=0$ the correction
cancels the prime indicator, at $t=1$ it vanishes, and
at $t\ge2$ it gives exactly the desired weight.

In particular, at $k=2$ the new weight is the product
of $A_X-P$ at the two members. For the gap two the
[earlier normalized sign test](HYBRID_SIGNS.md#5-the-part-that-still-sees-the-twin-discrepancy)
on the dyadic interval consequently satisfies
$$
 \frac{L^2}{\mathfrak S X}\sum_{X<n\le2X}B_w(n)(\mu H)(n+2)
  =2-\frac{2L^2}{\mathfrak S X}\sum_{X<n\le2X}W_X(n)+o(1).
$$
Here $H$ is the squarefree complementary weight and
$w=10^{-3}L^{-1/2000}$. This follows by the two comparisons
with the same prime count. The [divergence of the absolute tail](HYBRID_SIGNS.md#4-consequences-at-the-fixed-shift)
applies to the old sign test. The new weight is absolutely
summable on the normalized scale by Section 5.

### 2.1. Marked starts

Let $\mathcal D$ be the squarefree $u\le X^b$ supported on
primes through $Y$, including 1. I claim that for every $J$
$$
 \boxed{\sum_{u\in\mathcal D}\left|
     \sum_{X<n\le2X\atop u\mid D(n)}\mathcal E(n)\right|
                    \ll_J X/L^J .}                             \tag{6}
$$
Under (1) the prime support restriction on $u$ can even
be dropped. Under (2) we first take $s\ge1000$ in (6).
The $u=1$ term works without this qualification. Since
$\prod P_i$ vanishes for $u>1$ on marked starts, (6)
actually estimates signed masses of **the new weight**
on all those nonempty divisibility restrictions. The
absolute value is taken after summing the starts but
before summing the markers. In particular selection by
the size or sign of an averaged contribution is allowed.

## 3. Distribution and residue counts for (6)

It suffices to treat the $k+1$ summands of the correction
separately. For the all-divisor product expand all $k$
weights. In a one-prime sum with prime position $i_0$
expand just the other $k-1$. Denote the expanded positions
by $I$. Crucially $I$ is nonempty in both cases.

For each $\ell\mid u$ choose one forbidden residue
$n\bmod\ell$ among the distinct values of $-i$ for
$i\in\mathcal H$. These choices partition the marked
starts. They form one class modulo $u$ for each assignment.
The expanded divisors $d_i$ are squarefree and at most
$X^c$. Discard incompatible congruences, and put
$q=\operatorname{lcm}(u,(d_i)_{i\in I})$ for each remaining
list. In the one-prime term discard also any class not
giving a unit for $n+i_0$ modulo $q$. Such a class contributes
zero since every prime divisor of $q$ is less than $X$.

For the all-divisor sum the count in this class is $X/q+O(1)$.
The total rounding cost including markers and assignments
is $O(X^{kc+b+o(1)})$, absorbed by (1) or (2).
For the one-prime sum replace the count by
$$
      \frac{\pi(2X+i_0)-\pi(X+i_0)}{\varphi(q)}.
$$
The error summed in absolute value over all the expansions
is $O_J(X/L^J)$. Indeed under (1), $q\le X^{(k-1)c+b}$
lies strictly in the [Bombieri–Vinogradov range](https://kskedlaya.org/18.785/bombieri.pdf),
using partial summation for the count of primes.
The number of expansions per $q$ is at most
$\tau(q)^{O_k(1)}$, by assigning membership at each prime.
This fixed divisor weight is harmless by Cauchy, using the
unweighted theorem with arbitrary log saving,
the trivial error $O(X/\varphi(q))$ for $q<X$,
and $\sum_{q\le X}\tau(q)^B/\varphi(q)\ll_B L^{O_B(1)}$
by Euler products. The same argument applies to the
extension below.

### 3.1. Why the exponent 0.26 is available for two positions

For (2) the residue of the prime is the **fixed nonzero**
difference of the two offsets modulo $q$. Indeed every
marked prime must hit the other position, or else the
prime position is not a unit. The divisor from the
expansion also hits that other position.

Use Bombieri–Vinogradov for $q\le X^{0.49}$. Above this
range $u\ge q/X^c>X^{0.229}$. All its prime factors are
at most $X^{0.001}$. Multiplying them until first crossing
$X^{0.046}$ supplies a divisor $q_1$ of $q$ with
$$
      X^{0.046}<q_1\le X^{0.047},\qquad
      q_2=q/q_1\le X^{0.521-0.046}=X^{0.475}.
$$
The same argument is formalized in the finite lemma
`crossing`. Sum the absolute error over the larger list
of all such products, using [Maynard, Theorem 1.1](https://arxiv.org/pdf/2006.06572#page=3).
The three required strict inequalities on exponents are
$$
 \begin{aligned}
 .047+2(.475)&=.997<1,\\
 12(.047)+7(.475)&=3.889<4,\\
 20(.047)+19(.475)&=9.965<10 .
 \end{aligned}
$$
The margins permit a fixed positive parameter in that
theorem, also at the shifted endpoints. Only one
factorization per $q$ is required. Multiplicities are
absorbed as above. This step uses the fixed residue
for $k=2$ and is not asserted for general $k$.

## 4. Cancellation of the model terms

The flat part of $F$ makes each of the model sums from
Section 3 negligible, even for marked starts. Here are
details allowing arbitrary fixed collisions among the
offsets. Write $r(q)=1/q$ in the all-divisor case and
$r(q)=1/\varphi(q)$ in the one-prime case. Remove the
common factor $X$ or the prime count, respectively.
The remaining coefficient for one compatible list is
$r(q)\prod_{i\in I}\mu(d_i)$ before the cutoff functions.

Put $M$ equal to the product of the finitely many primes
dividing a nonzero offset difference, including 2 in
$M$ in any case. For a fixed $u$ and one assignment of
residues introduce Dirichlet variables $z_i$ on the $d_i$.
Extract $r(u)$, setting aside any assignment already
forcing a nonunit at the prime position. At an unmarked
prime $\ell\nmid M$ only a single position may be
divisible, so the local series is
$$
     1-r(\ell)\sum_{i\in I}\ell^{-z_i}.
$$
At a marked prime the local polynomial is
$\prod_{i\in I_\ell}(1-\ell^{-z_i})$ where $I_\ell$ are
the expanded positions compatible with the selected
residue. There is no further density factor, since
$\ell$ is already in $u$. At unmarked primes of $M$
use the finite polynomial obtained by listing compatible
subsets and retaining the unit test if needed.

Keep all marked polynomials separate, and take a factor
$\prod_{i\in I}\zeta(1+z_i)^{-1}$ out of the remaining
series. Write $g(\mathbf e)$ for the coefficients left over,
including the compensating geometric series at marked
primes. For $\lambda=1/\log L$ and large $X$,
$$
     \sum_{\mathbf e}|g(\mathbf e)|(\prod e_i)^\lambda
                    \ll_{\mathcal H} L^{O_k(1)}.                \tag{7}
$$
In fact the unmarked regular factors have total weighted
nonconstant coefficient mass $O_k(\ell^{-2+2\lambda})$
since $r(\ell)=1/\ell+O(1/\ell^2)$. The exceptional
fixed factors cost a bounded amount. The marked geometric
factors cost at most $\prod_{\ell\mid u}(1-\ell^{-1+\lambda})^{-k}$.
For primes up to $L^2$ use $\ell^\lambda\le e^2$ and
the harmonic sum over primes. For larger primes use
$\omega(u)\ll L$ and $(L^2)^{-1+\lambda}=e^2/L^2$.
This proves (7). The argument can be read as a formal
coefficient convolution before taking finite cutoffs.

Expand the marked polynomials. Each resulting tuple
$(v_i)$ has $v_i\mid u$ even at the collision primes.
The coefficient cost is at most $2^{k\omega(u)}$.
Here the joint constraint is stronger than $v_i\mid u$.
Outside $M$ a marked prime can hit at most one position.
Thus
$$
     \prod_{i\in I} v_i\le M^{k-1}u\le M^{k-1}X^b .
$$
We can charge a budget $\ell$ per regular marked prime
and $\ell^k$ at a collision. Put $\eta=(a-b/(k-1))/3>0$.
Since $|I|\ge k-1$, some $v_i<X^{a-2\eta}$ for large $X$.
This is the product argument in `small_shift`. Requiring
every shift to be small would unnecessarily restrict
the marker exponent to $b<a$.

With these choices and $\mathbf e$ fixed, the remaining
sums separate into
$$
      \prod_{i\in I}
      \sum_{d\ge1}\frac{\mu(d)}d
              F\left(\frac{\log(v_i e_i d)}L\right).
$$
The part $\prod e_i>X^\eta$ is negligible to any
log power by (7), costing at most $O(L^k)$ inside.
On the rest the cutoff at the selected position is
identically one for $d\le X^\eta$. Partial
summation with the [classical Mertens function bound](https://arxiv.org/abs/2208.06141)
and $\sum_{d\ge1}\mu(d)/d=0$ now gives $O_A(L^{-A})$
there for every fixed $A$. The cutoff has bounded
variation uniformly in these shifts. Bound all the
other variables trivially by $O(L)$ each.

Finally sum the assignment costs and the prefactors.
For any fixed $C$, $\sum_{u\le X^b} C^{\omega(u)}r(u)$
over squarefree $u$ is bounded by a fixed power of $L$
by the Euler product. This proves (6). In particular
(5) and $u=1$ give the unfiltered comparison.

## 5. Absolute mass and the cost of the missing divisor products

Inclusion-exclusion through $X^b$ in (6) makes the signed
part small. To pass to the actual roughness condition
we also need an **absolute** estimate. We give it in
detail because absolute moments for a sharp divisor
cutoff can behave differently.

### 5.1. A pointwise majorant

Extend $F$ smoothly to a compactly supported function
on the real line by keeping it constant just to the left
of zero and then cutting it off. Its Fourier transform
decays faster than any power by integration by parts.
Fourier inversion factors the divisor sum as an integral
with multiplier $\prod_{\ell\mid m}(1-e^{it\log\ell/L})$.
For frequencies $t_i$ at the $k$ positions, put
$$
       T=1+\max_i |t_i|,\qquad
       f(\ell)=\min(1,T\log\ell/L).
$$
Each local multiplier has absolute value at most
$2 f(\ell)$. For primes hitting more than one position
use $f(\ell)^j\le f(\ell)$ for integers $j\ge1$.
Thus to bound $\prod |A_X(n+i)|$ we can integrate
$$
       \prod_{\ell\mid D(n)} 2^k f(\ell)
$$
against a constant times $\prod_i|\widehat F(t_i)|dt_i$.
This bound applies to prime entries as well. Since
$|W_X|\le k\prod |A_X|$ and
$|\mathcal E|\le 2k\prod |A_X|$, it suffices to treat
the positive majorants with any fixed additional factor
$C^{\omega(D(n))}$. A polynomial loss in $T$ is integrable.

### 5.2. An estimate with one prescribed product

For fixed $C\ge1$ and squarefree $d\le X^{2/5}$ we claim
$$
 \sum_{X<n\le2X\atop d\mid D(n)}
       \prod_{\ell\mid D(n)} C f(\ell)
 \ll_{C,\mathcal H} \frac{X}{L^k}(2+T)^{O_{C,k}(1)}
                           \prod_{\ell\mid d}\frac{C_1 f(\ell)}{\ell}.
                                                                    \tag{8}
$$
Here $C_1$ is fixed independently of $d,T,X,s$. A finite
set of small or collision primes may be ignored during
the proof. For those required in $d$, first factor out
their $C f(\ell)$ and then drop the divisibility test
at a bounded cost in (8). Ignore all primes at most
$2k$ and all divisors of $M$ in this manner. Every
remaining prime has exactly $k$ roots of $D$.

We recall a short upper sieve in the form needed here.
For a squarefree $e\le X^{1/2}$ on the remaining primes,
count starts with $e\mid D(n)$ and no other remaining
prime through $Z$ dividing $D(n)$. Uniformly for
$2\le Z\le X^\delta$, where $\delta=1/(1000(k+1))$,
the count is at most
$$
 \ll_{\mathcal H} \frac{X}{(\log Z)^k}
                     \prod_{\ell\mid e}\frac{k(1+C_2/\ell)}{\ell}.  \tag{9}
$$
Indeed, in each of $k^{\omega(e)}$ progression classes
the forbidden density at an additional prime is $k/\ell$.
Use the [Selberg square calculation](EVEN_PAIRS.md#33-the-upper-sieve)
at level $R=X^{1/20}$ on the additional primes.
The full product measure has mean log divisor at most
$k\log Z+O_k(1)$, so at least half the mass lies below
$R$ for large $X$. This gives the stated main bound by
the prime harmonic sum. Each expanded index $v\le R^2$
has rounding cost at most $k^{\omega(v)}$ per progression,
and the coefficients are $X^{o(1)}$. Thus
$O(R^2 X^{o(1)})$ per class fits (9) since $X/e\ge X^{1/2}$.

Group starts by the number $j$ of remaining distinct
prime factors of $D(n)$ outside $d$. Set
$Z=X^{\delta/(j+1)}$. This tends uniformly to infinity,
since $j!\le D(n)\le X^{k+1}$ for large $X$. Extract the
squarefree product $a$ of those primes through $Z$, of
size at most $X^\delta$. For the others let $l$ be their
number. The product of the smallest
$\lfloor\delta l/(k+1)\rfloor$ of them is at most
$X^\delta$. Consequently
$$
      (2C)^l \ll_{C,k}
         \sum_{\substack{v\mid D(n),\ v\le X^\delta\\
                    (v,d)=1,\ P^-(v)>Z,\ v\ \rm squarefree}}
                            C_3^{\omega(v)}
$$
by taking $C_3=(2C)^{(k+1)/\delta}$, with the unit
allowed. Use $2C$ in place of $C$ on all $j$ primes and
restore $2^{-j}$. Apply (9) with $e=dav$, which is at
most $X^{2/5+2\delta}$. Sum over $v$ and $a$ separately
after dropping their size conditions inside the bounds
on the resulting sums. The $v$ cost is polynomial in
$j+1$ by
$\sum_{Z<\ell\le X}1/\ell\le\log(L/\log Z)+O(1)$.
The $a$ cost is polynomial in $2+T$ because
$$
           \sum_{\ell\le 3X}\frac{f(\ell)}{\ell}
                 \ll 1+\log(2+T).                               \tag{10}
$$
For (10) split at $\log\ell=L/T$ and use the log-weighted
and ordinary prime harmonic sums. The factors from $d$
give the product in (8). Since $(\log Z)^{-k}$ costs
only a further polynomial in $j+1$ times $L^{-k}$,
summing with $2^{-j}$ proves (8). In particular $d=1$
and Fourier integration give a uniform bound $O(X/L^k)$
for the absolute masses in Section 5.1.

### 5.3. Completing the restriction

Let $S(n)$ be the product of the distinct primes through
$Y$ dividing $D(n)$. Put
$$
      U(n)=\sum_{d\mid S(n),\ d\le X^b}\mu(d).
$$
By (6) the sum of $U\mathcal E$ is $O_J(X/L^J)$. For
(2) we first work with $s\ge1000$. If $S(n)\le X^b$,
then $U(n)$ equals the roughness indicator. Otherwise
the discrepancy is at most $2^{\omega(D(n))}$ and there
is a divisor
$$
          d\mid S(n),\qquad X^b<d\le X^{b+1/s}\le X^{2/5}.
$$
Multiply successive prime factors until crossing $X^b$.
This is the second use of `crossing`.

Apply Section 5.1 absorbing the extra factor of two
per prime. Use (8) and sum over all these possible $d$.
Set $V=\log Y$ and $\lambda=\log s+\log\log s$.
We may suppose $V\ge\tfrac12\log s$. Indeed if $Y<2$
there is nothing to bound, and for $2\le Y<\sqrt{s}$
we have $\log S(n)\le Y\log Y<b s\log Y$ for sufficiently
large $s$. For bounded $s$ the condition on $V$ holds
for sufficiently large $X$.

On the specified divisors $d^{\lambda/V}>\exp(b s\lambda)$,
so the total additional cost in (8) is at most
$$
 e^{-b s\lambda}
 \prod_{\ell\le Y}\left(1+\frac{C_1 f(\ell)e^{\lambda\log\ell/V}}{\ell}\right)
 \le (2+T)^{O(1)}\exp(-b s\lambda+O(s)).                         \tag{11}
$$
To verify this, use (10) on the unweighted part of the
logarithm of the product. For the increment we can
drop $f$. On $\log\ell\le V/2$, convexity bounds
$e^{\lambda\log\ell/V}-1$ by $2e^{\lambda/2}\log\ell/V$,
costing $O(e^{\lambda/2})$ after summing with $1/\ell$.
On $V/2<\log\ell\le V$ use intervals in $\log\ell$
of length $V/\lambda$ downwards from $V$. Each costs
$O(1/\lambda+1/V)$ in prime harmonic mass since
$\sum_{\ell\le z}(\log\ell)/\ell=\log z+O(1)$.
The exponentials decrease geometrically, so this part
costs $O(e^\lambda/\lambda)=O(s)$, as $V\gg\lambda$.
This proves (11).

Integrate the polynomial loss in $T$. Since the roughness
test retains every prime tuple, (5) now gives (3).
Under (2) for $10\le s<1000$ the absolute bound for
$\mathcal E$ from (8) suffices on enlarging the constant
in the exponent. No useful numerical bound in this
limited range is implied.

### 5.4. Two other consequences

* The whole argument works if at each prime through
  $Y$ we exclude **any subset** of the roots of $D$.
  One can choose these subsets depending on $X$. In
  Section 3 simply retain assignments to those roots.
  All estimates in (6) hold before summing over the
  assignments, with absolute values outside the sum
  over starts in each assignment. In the definition of
  $S(n)$ retain only primes hitting a selected root.
* For every fixed $z>1$ and integer $m\ge0$, the mass
  of $|W_X|$ on $\omega(D(n))\ge m$ is
  $O_{z,\mathcal H,F}(z^{-m}X/L^k)$, even without the
  roughness restriction. This follows by absorbing
  $z^{\omega(D)}$ in (8). This counts **distinct**
  prime factors. The constant here depends on $z$.

## 6. The link to the formal conjecture

In [the Lean file](BitstringSieve/CompositeTuples.lean)
`point` proves (5) for arbitrary weights equal to one
on primes. The theorem `transfer` sums it over the
exact range of `tupleCount`, including zero. The
theorem `hardyLittlewood_iff` uses the actual definition
of `HardyLittlewood`, with the normalized correction
tending to zero as a hypothesis. The other finite lemmas
verify the two product arguments and exponent comparisons.

For the analytic application at prefix endpoint $x$ use
the local $A_X$ and either no restriction or the rough
indicator with $s=C\log L/\log\log L$ on each dyadic
piece down to $\sqrt x$. On the remaining small starts
take the prime indicators themselves for the weights
and keep every start. The correction there is bounded.
For bounded $x$ one may make the latter choice throughout.
For fixed admissible $\mathcal H$ the singular series
is positive. The estimates above and dyadic summation
therefore supply the vanishing correction in ordinary
mathematics. They leave the signed main term in (4)
to be established.

## 7. Numerical checks

[The program](checks/composite_tuples.py) uses the profile
$$
 F(t)=\frac{e^{-1/(1-z)}}{e^{-1/(1-z)}+e^{-1/z}},
 \qquad z=\frac{t-a}{c-a},\qquad a<t<c
$$
with the constant extensions from Section 1. The $(a,c)$
pairs in increasing order of $k$ are $(.2605,.261)$,
$(.15,.165)$, $(.11,.125)$ and $(.07,.08)$. For example
the last three allow $b=.16,.12,.09$ respectively by
(1). The numerical weights depend only on $a,c$.

These are raw sums on $10^7<n\le2\cdot10^7$, rounded
to whole units. Shifted members can exceed the right
endpoint. [The archive](checks/composite_tuples.csv)
also records smaller intervals, the separate terms in
(5), the split by $t$ and absolute masses. In the file
$s=0$ denotes no restriction.

| Offsets | Prime tuples | Signed sum | Signed sum at $s=12$ | Signed sum at $s=8$ |
| --- | ---: | ---: | ---: | ---: |
| 0, 2 | 48,427 | −86,803 | −48,025 | 17,045 |
| 0, 2, 6 | 6,343 | −164,241 | −10,605 | 290,002 |
| 0, 2, 6, 8 | 569 | 657,745 | 607,018 | 277,712 |
| 0, 4, 6, 10, 12, 16 | 13 | 6,515,261 | 6,515,261 | 162,270 |

The finite approximation is very poor. At $k=6$ even
$X^c$ is only about $3.63$ here. At $k=2$ the whole
transition spans less than one integer. The $s=8$
column is an extra experiment outside the stated range.
[The tests](checks/test_composite_tuples.py) check the
arithmetic and exact finite cancellations. None of these
sizes gives evidence for the limiting estimate in (4).

The [integer version](BAND_COUNTS.md) gives a different
truncation bound and a way to test how much these
comparisons can detect in other sets of integers.
