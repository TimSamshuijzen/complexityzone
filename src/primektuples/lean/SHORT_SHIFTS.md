# Short prime shifts and the discrepancy at gap two

The [determinant study](DETERMINANT.md#31-a-comparison-family-with-the-gap-two-model)
compares $D_2$ with $D_{2\ell}$ for prime $\ell$ beyond $\sqrt X$.
Here is a different comparison. Fix a possible **partner** $b$ and
count the prime shifts that take it back to a composite trial.
Averaging in this order gives two results.

* The hit rate has an explicit mean-square approximation over $b$
  already for shifts of size $X^{2/15+\varepsilon}$. This evaluates
  the **signed mean** of the counts over the shifts, simultaneously
  for every bounded test on partners. The estimate for the mean
  of the **absolute** errors in the earlier study still needs its
  longer range.
* At gap two itself, replace the trial indicator by its observed
  frequency within each short interval and residue class. The
  resulting sum has a computable main term. For growing primorial
  moduli the original problem is exactly cancellation of the
  within-cell covariances. Partners in such a comparison can be
  kept in the same prime-square window. Section 2.1 gives a fixed-gap
  asymptotic for the change in covariance from adding one prime
  to the modulus, without assuming the gap-two prediction.

The second result does not assume the first as a hypothesis. Both
use the estimate in Section 3. The analytic arguments are on paper.
The [Lean module](BitstringSieve/MixedShortShifts.lean) checks the finite
identities and the conditional limit argument. The covariance at
gap two is still open.

## 1. Count hits at a fixed partner

Use the [original mixed trials](MIXED.md), one orientation at a time.
Write $P=p_N$, $X=P^2$, $L=\log X$, and take
$L^{-A}\le 1-\alpha\le 1/10$ with $A>0$ fixed. Set
$\lambda=\log((2-\alpha)/\alpha)$. For $3\le n<N$ take
$p_n^2\le a+2<p_{n+1}^2$. In CP put $c=a$, $\eta=1$, and in PC
put $c=a+2$, $\eta=-1$. Let $f(c)$ indicate that $c$ comes from
such a start, is composite and has least prime factor exceeding
$p_n^\alpha$. Extend $f$ by zero. Write $b_0=c+2\eta$. Set

$$
 \mathfrak S=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),
 \quad R=\sum_{f(c)=1}\frac1{\log b_0}\sim\frac{\lambda X}{L^2},
 \quad Z=\mathfrak S\lambda X/L^2 .
$$

Letters $p,\ell$ in prime sums or products denote primes. Keep $f$
fixed and move only the partner. Put $C_h(G)=\sum_c f(c)G(c+\eta h)$
for tests $|G|\le1$ vanishing on $b\le1$. Three tests will recur.

| Count | $G(b)$ on its support |
| --- | --- |
| $M_h$ | $1$ for prime $b$ |
| $D_h$ | $2\log d/\log b$ for $b=ds$ with distinct primes $d<s$ |
| $E_2(h)$ | the same weight for $d<s$ coprime whole prime powers |

All are zero elsewhere. Define

$$
 \begin{aligned}
 m(b)&=\mathbf1_{[3,X)}(b)\lambda/\log b,\qquad
 \rho(p)=\frac{p-1}{p-2}\quad(p>2),\\
 \sigma(b)&=\mathbf1_{b\ {\rm odd}}\mathfrak S
                   \prod_{p\mid b,\ p>2}\rho(p)\quad(b\ge1),\\
 K_\eta(b)&=\frac1{|\mathcal P|}\sum_{\ell\in\mathcal P}
                 f(b-2\eta\ell),\qquad
 \mathcal P=\{\ell\ {\rm prime}:Y<\ell\le 2Y\}.
 \end{aligned}
$$

Interpret $m$ as zero outside its specified interval. At an odd prime
$p$ the shift parameter runs over the $p-1$ nonzero classes. If
$p\nmid b$ exactly one class makes $b-2\eta\ell$ divisible by $p$.
If $p\mid b$ none does. This gives the ratio $\rho(p)$.

**Partner estimate.** Fix $\varepsilon,\tau>0$. Uniformly for
$X^{2/15+\varepsilon}\le Y\le X^{1-\tau}$ and for every fixed $J>0$,

$$
 \sum_{1\le b\le 2X}|K_\eta(b)-m(b)\sigma(b)|^2
       \ll_{A,\varepsilon,\tau,J} X L^{-J}.                 \tag{1}
$$

The implied constants below may depend on the fixed parameters.
Exchanging the sums and applying Cauchy–Schwarz gives, with a larger
saving in (1),

$$
 \mathbb E_{\ell\in\mathcal P} C_{2\ell}(G)
   =\sum_{b\ge1}G(b)K_\eta(b)
   =\sum_{b\ge1}G(b)m(b)\sigma(b)+O_J(XL^{-J}).             \tag{2}
$$

Even a test selected after seeing the hits is allowed. For example,
partition the partners into any intervals and choose the sign on
each to add the absolute errors of the interval sums. For
$Y\le X^{1/2-\varepsilon}$ one may also keep the partner in the
original trial window, or group by that window. Only trials within
$4Y+2$ of a boundary can change the sum. There are $O(PY)$ of
these, negligible to every log order. This window statement concerns
the sum of absolute errors **after** averaging over shifts.

For the three tests (Section 5),

$$
 \mathbb E_{\ell\in\mathcal P}\big(M_{2\ell},D_{2\ell},E_2(2\ell)\big)
 =\mathfrak S R\big(1,B^{(1)}_{2,X},B_{2,X}\big)
       +O_J(XL^{-J}).                                      \tag{3}
$$

Here the [size models](DETERMINANT.md#3-individual-gaps-outside-a-small-exceptional-set)
are computed from the **original** partners. Both tend to $2\log 2$.

### What can still go wrong at two?

Let $F(b)=f(b-2\eta)$. Subtracting (2) from the exact count leaves

$$
 C_2(G)-\mathbb E_\ell C_{2\ell}(G)
       =\sum_{b\ge1} G(b)\big(F(b)-K_\eta(b)\big).
$$

For any of the three tests its predicted leading term at two holds
if and only if this sum is $o(Z)$. For any fixed $B,D>0$, all but
$O_{B,D}(XL^{-D})$ odd $3\le b<X$ have
$|K_\eta(b)/(m(b)\sigma(b))-1|\le L^{-B}$, by (1) and
$m(b)\sigma(b)\gg L^{-A-1}$ there. Even assigning unit weight to
each exceptional $b$ costs $o(Z)$ for large $D$. The endpoints
outside this range cost $O(Y+1)$, and even partners never occur.
Thus any discrepancy of order $Z$ must persist among partners with
ordinary hit rates. The estimate allows $F$ to select a biased
subset of those partners.

## 2. A local test at the original gap

Partition $[0,X)\cap\mathbb Z$ into consecutive intervals of length
at least $H=X^{2/15+\varepsilon}$ and at most $X^{1-\tau}$. A
shorter final interval is allowed. Split each interval by residue
modulo an even primorial $W\le L^C$, for fixed $C$. Write $\Pi$
for averaging within each nonempty cell $S$. The intervals may be
chosen after seeing the data. Uniformly in such partitions,

$$
 \sum_{0\le b<X}\left|\Pi F(b)-
   m(b)\frac W{\varphi(W)}\mathbf1_{(b-2\eta,W)=1}\right|^2
     \ll_J XL^{-J}.                                        \tag{4}
$$

One can take intervals of length $\lceil H\rceil$ separately in each
prime-square window when $0<\varepsilon<1/2-2/15$. Discard the
last incomplete piece per window at cost $O(PH)$ integers, which
is negligible even with log powers. In PC translate the boundaries
by $-2$ to use the original larger member. This gives comparisons
with separation at most $\lceil H\rceil$ inside the same window.

Set
$\mathfrak S_W=2\prod_{2<p\mid W}(1-1/(p-1)^2)$.
In $B_{2,X}$ and $B^{(1)}_{2,X}$ replace $\rho(p)$ by $1$ for
$p\nmid W$ to obtain $B^W_{2,X}$ and $B^{W,(1)}_{2,X}$.
Define the empirical baseline
$A_W(G)=\sum_b\Pi F(b)G(b)=\sum_S |S|\bar F_S\bar G_S$.
By (4) and the progression calculation in Section 5, in the order
$M,D,E_2$ these three baselines are

$$
 \mathfrak S_W R\big(1,B^{W,(1)}_{2,X},B^W_{2,X}\big)
       + O_J(X L^{-J}).                                    \tag{5}
$$

In particular the main term is independent of the precise intervals.
For **fixed** $W$ the difference between $\mathfrak S_W$ and
$\mathfrak S$ matters. For $W\to\infty$ through primorials under
the log bound, $\mathfrak S_W\to\mathfrak S$ and the difference
between the two versions of each size model is $o(1)$, since the
omitted multipliers are uniformly $1+o(1)$.

For every finite partition there is an exact identity

$$
 \begin{aligned}
 C_2(G)-A_W(G)
 &=\sum_S\sum_{b\in S}(F(b)-\bar F_S)(G(b)-\bar G_S)\\
 &=\sum_S\frac1{2|S|}\sum_{b,t\in S}
              (F(b)-F(t))(G(b)-G(t)).                       \tag{6}
 \end{aligned}
$$

Expand the products or use the Lean lemmas `decompose` and
`differences`. For growing $W$, (5) now makes cancellation to
$o(Z)$ in (6) **equivalent** to the predicted fixed-gap limit
for the chosen test. Only pairs with exactly one trial contribute
to the second line. Thus for $D_2$ the outstanding question is
whether that member of the pair systematically scores differently
on the product-of-two-primes test. Taking absolute values before
summing over the cells would be a stronger requirement.

### 2.1 What changes when one prime is added?

There is an unconditional fixed-gap consequence even for small
moduli. Write $V_W(G)$ for (6), and take two partitions of the
same domain. For $p$ the next prime after those in $W$, with
$Wp\le L^C$, the unknown count cancels **exactly** in the difference

$$
 V_{Wp}(G)-V_W(G)=A_W(G)-A_{Wp}(G).
$$

For the three tests let $T_W$ denote, respectively,
$1,B^{W,(1)}_{2,X},B^W_{2,X}$. Let $U_p$ denote the contribution
to $T_W$ of the smaller blocks of base $p$, with $U_p=0$ for
the prime test. These blocks currently have multiplier one.
Since $T_{Wp}=T_W+U_p/(p-2)$ and
$\mathfrak S_{Wp}=\mathfrak S_W(1-1/(p-1)^2)$, (5) gives

$$
 \boxed{V_{Wp}(G)-V_W(G)
 =\frac{\mathfrak S_W R}{(p-1)^2}(T_W-pU_p)
       +O_J(XL^{-J}).}                                     \tag{6a}
$$

The correction $-pU_p$ matters at finite sizes. Uniformly here
$pU_p=o(1)$. Indeed for $b_0\ge\sqrt X$ its pointwise size before
averaging is $\ll (\log p/L)\sum_{j\ge1}j/p^{j-1}\ll\log p/L$.
The remaining partners cost $O(\sqrt X)$ times log powers before
division by $R$, since $p\le L^C$. Both block versions of $T_W$
tend to $2\log 2$ uniformly, even for fixed $W$. Their difference
from the full local weighting is bounded for $b_0\ge\sqrt X$ by
a constant times
$L^{-1}\sum_{p>2,j\ge1}j\log p/(p^j(p-2))=O(1/L)$.

Consequently, in the order $M,D,E_2$,
$$
 \frac{(p-1)^2}{\mathfrak S_W R}
       (V_{Wp}-V_W) \longrightarrow (1,2\log 2,2\log 2).
$$

In particular each such step is eventually positive. Choose $J$
large enough to absorb $(p-1)^2$ and $X/R$. With identical interval
boundaries, this measures the change from splitting each cell by
one more prime. It also holds with different admissible boundaries.
It controls increments, leaving the absolute level at gap two open.

The [accumulation study](ACCUMULATION.md) takes a single interval
covering the whole sample, follows the chain to singleton residue
classes and evaluates the sum of steps up to primorials of size
$X^{13/15-\varepsilon}$. It also isolates the remaining discrepancy
by the conductors of the two characters in the residue expansion.

## 3. Why the short scale works

Write $e(x)=e^{2\pi i x}$ and
$\widehat f(\theta)=\sum_n f(n)e(n\theta)$. The needed estimate
is **only near rationals with small denominators**. For fixed
$D,E>0$, there is $B$ such that, for $Q=L^B$, every reduced
$a/k$ with $k\le L^E$ and $H\ge X^{2/15+\varepsilon}$ satisfy

$$
 \int_{Q/X<|\beta|\le L^E/H}
       |\widehat f(a/k+\beta)|^2\,d\beta
       \ll X L^{-D}.                                       \tag{7}
$$

The same holds for any larger fixed $B$. We may decrease
$\varepsilon$ so that $0<\varepsilon<1/20$.
The key numerical identity is $(13/15)(30/13)=2$. The first
factor bounds the height exponent in the Mellin integral and the
second comes from a zero-density estimate. A separate estimate for
large values avoids needing a uniform power saving at the line
$\Re s=1$.

### 3.1 Reduction to two Dirichlet polynomials

Use the [trial grid](DETERMINANT.md#1-trial-convention-and-normalization).
Discard $c<X/L^F$ for large fixed $F$. This costs $O(X/L^F)$
in squared norm by Parseval. The trial region on the rest is
$pq=c$, $c^{\alpha/2}<p\le\sqrt c$, up to errors smaller than any
prescribed log power in squared norm. A geometric grid of relative
mesh $L^{-K}$ loses $O(XL^{1-K})$ integer pairs at the boundaries.
Choose $F,K$ first to absorb these errors. The retained rectangles
lie in
$$
 p\asymp M,\quad q\asymp N,\quad U=MN\asymp pq,\quad
 X/L^{F+2}\le U\ll X,\qquad M\ge X^{0.43},\quad N\ge X^{0.49}.
$$
Here $M,N$ are local size parameters. Each interval can be put in
a dyadic interval of the corresponding scale. Split both variables
into reduced classes modulo $k$, making the rational phase constant.
There are only log powers of rectangles and class pairs. It suffices
to save any prescribed log power for one pair.

Smooth the two interval indicators with transition widths $M L^{-K'}$
and $N L^{-K'}$, taking $K'$ sufficiently large after the grid.
Use weights $\Lambda(n)/\log n$ in the reduced classes, with
$\Lambda$ the von Mangoldt function. Smoothing changes at most
$O(UL^{-K'}+M+N)$ integer pairs. Higher powers add at most
$O((\sqrt M N+M\sqrt N)L)$ pairs. The multiplicity at a product
of two prime powers is at most $O(L)$ by unique factorization, so
Parseval absorbs both changes, including the log losses above.
The smooth weights $w_M,w_N$ (before multiplying by $\Lambda$)
are supported in $[M/2,3M]$, $[N/2,3N]$ respectively and include
$1/\log n$. Their fixed-order logarithmic derivatives
$(x\partial_x)^j w$ are bounded by $L^{O_j(1)}$.

Write $A(t)=\sum_m a_m m^{it}$ and $B_0(t)=\sum_n b_n n^{it}$
for the resulting sums in the two classes. The coefficients have
absolute value at most one. Set $T_0=UQ/X$, $T_1=UL^E/H$.
Assume $T_0\le T_1$. As in the
[Mellin calculation](DETERMINANT.md#41-a-local-fourier-estimate),
insert a smooth cutoff $\psi(mn/U)$ supported in $[1/8,12]$,
equal to one on $[1/4,9]$. The kernel at $\gamma=U\beta$ is

$$
 \int_0^\infty \psi(z)e(\gamma z)z^{-it}\frac{dz}{z}.
$$

Repeated integration by parts in $\log z$ bounds this by
$O_j((|\gamma|+|t|)^{-j})$ outside
$c_0T_0\le|t|\le C_0T_1$ for suitable positive constants.
Integrating the tail first in $t$, then its square in $\gamma$,
costs $O_j(UT_0^{3-2j})$ in (7). For the rest, Plancherel in
$\gamma$ and then in $\log z$ reduces the squared estimate to

$$
 \ll \frac1U\int_{c_0T_0\le |t|\le T}|A(t)B_0(t)|^2\,dt,
 \qquad T=X^{13/15-\varepsilon/2}\ge C_0T_1.                \tag{8}
$$

We show that the integral before division is $\ll U^2 L^{-D'}$
for arbitrary $D'$ by taking $B$ large enough.

### 3.2 Small heights and large values

On the entire range of (8), $|A(t)|\ll M L^{-D''}$ for any fixed
$D''$ once $B$ is large. Apply the prime polynomial bound from
[Matomäki, Radziwiłł and Tao, (29) and Lemmas 2.6–2.7](https://arxiv.org/pdf/1707.01315#page=19)
to $\Lambda$ in a progression, then use partial summation for the
smooth weight and the factor $m^{1/2}$. The modulus is at most
a log power, $|t|$ is at most a fixed power of $M$ and the lower
threshold $c_0 T_0\gg L^{B-F-2}$ can exceed any fixed log power.
For $|t|\le X^{1/10}$ we have
$\int |B_0(t)|^2dt\ll N^2 L$ by expanding the square and using
$|\log(n/n')|\gg |n-n'|/N$ off the diagonal. This handles these
heights.

On $|t|\le T$ we also have

$$
 \int_{|t|\le T,\ |B_0(t)|\ge N^{0.96}} |B_0(t)|^2dt\ll N^2L^2 .
                                                               \tag{9}
$$

Indeed select $r$ points $t_i$ separated by at least one with
$|B_0(t_i)|\ge V\ge N^{0.96}$. Align the phases and apply
Cauchy–Schwarz in $n$. Extending the unweighted sum to the entire
support interval gives

$$
 r^2V^2\ll N\sum_{i,j}
   \left|\sum_{N/2\le n\le3N} n^{i(t_i-t_j)}\right|
   \ll N(rNL+r^2\sqrt T).
$$

For $1\le |u|=|t_i-t_j|\le cN$ the first derivative estimate gives
$O(N/|u|)$ for small enough $c$. The spacing sums this to $O(NL)$
per point. For larger separations the second derivative estimate
gives $O(\sqrt{|u|}+N/\sqrt{|u|})=O(\sqrt T)$. The diagonal costs
$O(rN)$. Since $N\sqrt T\ll N^{1.90}$, absorb the last term and
get $rV^2\ll N^2L$. A maximal such set covers the level set by
intervals of radius one. Sum over dyadic $V$ to prove (9). With
the supremum estimate for $A$, this part also saves arbitrary
log powers.

### 3.3 The remaining heights

Take $a_*=\varepsilon/1000$, $\Delta=X^{a_*}$.
For $X^{1/10}\le |t|\le T$, let $\sigma_t$ be the maximum of
$1/2$ and the real parts of nontrivial zeros $\rho=\beta+i\gamma$
of Dirichlet $L$-functions for characters modulo $k$ with
$|\gamma+t|\le\Delta$. Then

$$
 |A(t)|\ll L^{O(1)}\Delta M^{\sigma_t},\qquad
 |B_0(t)|\ll L^{O(1)}\Delta N^{\sigma_t}.                    \tag{10}
$$

For detail, expand a reduced class in characters and pass to inducing
primitive characters. The omitted powers of primes dividing $k$
cost at most log powers. For a primitive character apply Mellin
inversion to $w_M$ with $-L'/L(s-it,\chi)$ and move the line from
$2$ to $-1/2$. In that strip the transform of $w_M$ is
$\ll_j M^{\Re s} L^{O_j(1)}(1+|\Im s|)^{-j}$ by integration by
parts. The new vertical line costs $O(M^{-1/2} L^{O(1)})$ by the
functional equation. The pole for the principal character and the
possible trivial zero at zero are evaluated at heights $t$ and
are negligible. The nontrivial zeros contribute the transform at
$\rho+it$. The standard unit-interval zero count
$O(\log(k(2+|\gamma|)))$ follows from the Dirichlet zero-counting
formula. Thus the tail beyond $\Delta$ is negligible by taking
$j$ large depending on $\varepsilon$. Inside $\Delta$ there are
$O(\Delta L)$ zeros per character. This proves (10), also for
the second weight. One can take the horizontal segments along
heights avoiding zeros by an inverse log power and let them tend
to infinity.

Use [Chen, Gupta and Li, Theorem 1.2, version 2](https://arxiv.org/pdf/2507.08296v2#page=3)
with height $2T$. The modulus $k\le L^E$ is $2T$-smooth. For
each fixed $1/2<s<1$ their bound for zeros with real part at least
$s$ and height at most $2T$ gives

$$
 \begin{aligned}
 \operatorname{meas}\{ |t|\le T:\sigma_t\ge s\}
 &\ll \Delta\sum_{\chi\bmod k} N(s,2T,\chi)\\
 &\ll X^{a_*+(2-15\varepsilon/13)(1-s)+o(1)} .
 \end{aligned}                                               \tag{11}
$$

Here $\sigma_t$ can be defined by the same rule for all $|t|\le T$.
Both signs of the height are covered by conjugating characters.
The last bound holds at $s=1/2$ just from the length $2T$.

It remains to consider $|B_0(t)|<N^{0.96}$. On $\sigma_t\ge0.99$,
(11) and the trivial bound for $A$ give an integral divided by $U^2$
of size $\ll X^{a_*+0.02+o(1)}N^{-0.08}$, a power saving.
Partition $[1/2,0.99)$ into a fixed number of intervals of length
at most $a_*$. For an interval starting at $s$, (10) bounds the
squared product divided by $U^2$ by
$X^{6a_*-2(1-s)+o(1)}$. Multiplication by (11) gives exponent at most

$$
 7a_*-\frac{15\varepsilon}{13}(1-s)+o(1)<0
$$

for large $X$. This finishes (8) and hence (7). The separate
large-value argument is important here. The $o(1)$ in the
zero-density exponent only has to be absorbed on a fixed grid
bounded away from one.

## 4. Deducing the two mean-square approximations

The central arcs use the [trial progression estimate](DETERMINANT.md#43-the-rational-arcs).
For fixed $E,B$ and any $D$, uniformly for reduced $a/k$,
$k\le L^E$, $|\beta|\le Q/X$, one has

$$
 \widehat f(a/k+\beta)=\frac{\mu(k)}{\varphi(k)}\widehat m(\beta)
                                     +O_D(X L^{-D}).         \tag{12}
$$

Here $\mu$ is the Möbius function. To use the full $f,m$ take a
fresh lower cutoff and grid as fine as needed **after** $B$ has
been fixed. Siegel–Walfisz on both factors makes the product uniform
on the units, whose phase average is $\mu(k)/\varphi(k)$. Partial
summation costs at most $O(1+Q)$. Independently, bounded variation
gives $|\widehat m(\beta)|\ll\min(X,\|\beta\|^{-1})$, with
$\|\cdot\|$ distance to the nearest integer.

### 4.1 The prime shifts

On the integers the Fourier transform of $K_\eta$ is $\widehat f$
times $V(\theta)=\mathbb E_{\ell\in\mathcal P}e(2\eta\ell\theta)$.
Outside the arcs
$$
 \theta=a/k+\beta,\quad k\le L^E,\quad |\beta|\le L^E/Y
$$
we have $|V|\ll L^{-D}$ by choosing $E$ large depending on $D$.
Indeed approximate $2\eta\theta$ by a reduced fraction of
denominator $q\le\lfloor Y/L^{E/2}\rfloor$ with error at most
$1/(q\lfloor Y/L^{E/2}\rfloor)\le1/q^2$. If $q\le L^{E/2}$ we
are in the stated arcs, allowing for the factor two. Otherwise use
[Vaughan's estimate as stated by Srivastav, Section 1](https://arxiv.org/pdf/2505.07803#page=2)
for the $\Lambda$ sum,
$O((Y/\sqrt q+Y^{4/5}+\sqrt{qY})L^{O(1)})$ on the dyadic range.
Remove higher powers, partially sum and divide by
$|\mathcal P|\asymp Y/\log Y$. Parseval and $\sum f^2\le X$ now control the
complement. Within these arcs but outside $|\beta|\le Q/X$ use
$|V|\le1$ and (7) with $H=Y$, increasing the saving for the
$O(L^{2E})$ arcs.

Write $c_k(b)=\sum_{a\bmod k}^* e(ab/k)$. On the central arcs
Siegel–Walfisz on the shifting primes gives
$V(a/k+\beta)=c_k(2)/\varphi(k)+O_D(L^{-D})$ for arbitrary $D$,
since the additional phase costs $O(QY/X)$. Combine with (12).
The total central length is $O(L^{2E}Q/X)$, so errors here can be
made arbitrarily small in squared norm. Extend each translated
$\widehat m(\beta)$ to the entire circle. Its squared tail costs
$O(X/Q)$ per arc by bounded variation. The triangle inequality in
$L^2$ costs at most $O(L^{4E}X/Q)$ in squared norm, absorbed by
choosing $B$ sufficiently large. On inversion the model becomes

$$
 m(b)\sum_{k\le L^E}
       \frac{\mu(k)c_k(2)c_k(b)}{\varphi(k)^2}.
$$

For $b\ge1$ the absolute tail is at most
$$
 L^{-E/2}\sum_{k\ge1}
    \frac{\sqrt k\,|\mu(k)c_k(2)c_k(b)|}{\varphi(k)^2}
 \ll L^{-E/2}\prod_{p\mid b}(1+C_1/\sqrt p).
$$
Indeed the odd local summands are $O(p^{-3/2})$ for $p\nmid b$
and $O(p^{-1/2})$ otherwise. The product has bounded mean square
over $1\le b\le 2X$ by expanding its square over squarefree
divisors $d$ and using frequency at most $1/d$. Complete the series.
The factor at two is $1-c_2(b)$, and each odd factor is
$1+c_p(b)/(p-1)^2$. Their product is exactly $\sigma(b)$. This
proves (1). In order, choose $E$ for the tail and the prime sum,
then the saving in (7), then $B$ for (7) and the Fourier tails,
and finally the accuracy in (12).

### 4.2 The empirical frequencies

On all integers put
$$
 w(b)=\frac W{\varphi(W)}\mathbf1_{(b-2\eta,W)=1},\qquad
 U_0(b)=F(b)-w(b)m(b).
$$
For any fixed $D,D_1>0$, the integral of $|\widehat U_0|^2$
over the union of
$|\theta-a/W|\le L^{D_1}/H$ on the circle is $\ll X L^{-D}$.
To see this, reduce each $a/W$ to $a'/k$. The periodic coefficient
of $w$ at that frequency, with the positive sign convention, is
$$
 \frac1W\sum_{r\bmod W}w(r)e(ar/W)
       =e(2\eta a/W)\frac{\mu(k)}{\varphi(k)}.
$$
The units modulo $W$ map uniformly onto the units modulo $k$.
Expand $w$ in these $W$ frequencies. Near $a/W$ the corresponding
term of $\widehat{wm}$ is that coefficient times $\widehat m(\beta)$.
All other terms together are $O(W^2)$ by separation and bounded
variation, negligible in squared integral on these narrow arcs.
For $|\beta|\le Q/X$ the matching term cancels (12) multiplied by
$e(2\eta\theta)$ for the translate $F$. Replacing that phase by
$e(2\eta a/W)$ costs $O(Q)$ pointwise. Outside the central arcs
use (7) with $E$ large enough for $W$ and $D_1$, and the
$O(X/Q)$ tail estimate for $\widehat m$. This proves the assertion.

Here is why this frequency bound allows **arbitrary interval
boundaries**. Initially omit any short final interval. Let $v$ be
any sequence of squared norm one, constant on each retained cell,
zero elsewhere. For $Ws\le H/2$,
$$
 \sum_b |v(b+Ws)-v(b)|^2\ll Ws/H .
$$
Only the first or last $s$ positions of each residue class inside
each interval can enter such differences. Each populated cell has
at least $\lfloor H/W\rfloor$ positions. Bound the square of a
difference by twice the sum of the two squares.

Average this inequality for $1\le s\le S_0=\lfloor H/(W L^d)\rfloor$
with $d$ a large fixed constant. By Parseval the mass of
$|\widehat v|^2$ on $\|W\theta\|>2/S_0$ is $O(L^{-d})$, since the
geometric average of $e(Ws\theta)$ has modulus at most $1/4$ there.
The remaining frequencies are within $O(L^d/H)$ of some $a/W$.
Apply Cauchy–Schwarz on the two regions, using the bound just proved
on the latter and $\|U_0\|_2^2\ll X L^{2C}$ globally. Choosing
$d,D_1,D$ in that order gives
$|\langle v,U_0\rangle|^2\ll_J X L^{-J}$. Taking the supremum
proves the same bound for the squared norm of the projection of
$U_0$.

Finally $w$ is constant within each cell. Replacing $\Pi(wm)$ by
$wm$ costs $\ll L^{2C}X^{1-\tau}$ in squared norm, by summing
the squared oscillations of $m$ over disjoint intervals and using
bounded total variation. The omitted interval contributes at most
$O(H L^{2C})$ when $H\le X^{1-\tau}$. This proves (4). The same
proof works after omitting many incomplete pieces of total length
$O(PH)$ in the window construction of Section 2.

## 5. Evaluating the models

For clarity define
$$
 B_2(t)=\sum_{\substack{d=p^j<\sqrt t\\p>2,\ j\ge1}}
       \frac{2\log d}{d\log(t/d)}\rho(p),\qquad
 B_{2,X}=\frac1R\sum_{f(c)=1}\frac{B_2(b_0)}{\log b_0}.
$$
The superscript $(1)$ keeps only $j=1$. Write $\rho_W(p)=\rho(p)$
if $p\mid W$ and $1$ otherwise, giving the versions with superscript
$W$. We detail both (3) and (5) since a missing local factor would
change the meaning of the covariance.

For (3) the weight is $m(b)\sigma(b)$. At a large prime $b$,
$\sigma(b)=\mathfrak S(1+O(1/b))$. For $b=ds$ odd, $d=p^j<s$
and $s$ prime of a different base, it equals
$\mathfrak S\rho(p)(1+O(1/s))$. For (5) the weight is $m(b)w(b)$.
Average $w(ds)$ over unit classes of the prime $s\bmod W$.
The factor at two is 2. At an odd prime $l\mid W$ it is

$$
 \frac l{l-1}
 \begin{cases}
  (l-2)/(l-1),&l\nmid d,\\
  1,&l\mid d .
 \end{cases}
$$

Indeed precisely one unit class is forbidden when $d$ is
invertible, and none when $l\mid d$. Hence the product for odd
$d=p^j$ is $\mathfrak S_W\rho_W(p)$, and for $d=1$ it is
$\mathfrak S_W$. Even partners have weight zero in both models.

Here are error details. Discard $b<X/L^{F'}$ for sufficiently large
$F'$ at the requested log accuracy, using
$\sigma(b),w(b)\ll L^{O(1)}$ on the support. The bound for $\sigma$ follows from the
prime harmonic sum. Higher powers as the larger block contribute
at most
$\ll L^{O(1)}\sum_{d\le\sqrt X}(X/d)^{1/2}\ll X^{3/4}L^{O(1)}$.
Allowing equal prime bases when summing over prime $s>d$ adds
nothing since $p\le d$. On the retained range $s>\sqrt b$, so
the $O(1/s)$ errors also save a power. Apply the prime number
theorem or Siegel–Walfisz in modulus $W$ to $s$ with $d$ fixed.
The interval has upper endpoint $X/d$ and the smooth weights
have variation bounded by log powers. Thus the error can be taken
$\ll (X/d)L^{-D}$ with $D$ arbitrarily large, summable over $d$.
With real integration variable $x$ for $s$, set
$t=d\cdot x$. The density $\mathrm dx/\log x$ becomes
$\mathrm dt/(d\log(t/d))$. Including the score and $m(t)$ now yields,
in the full case,

$$
 \mathfrak S\int_3^X \frac{\lambda B_2(t)}{\log^2t}\,dt
   \quad\text{or}\quad
 \mathfrak S_W\int_3^X \frac{\lambda B^W_2(t)}{\log^2t}\,dt.
$$

For $D$ restrict to $j=1$ and for $M$ use $1$ in place of the
size function. By [partial summation on the trial grid](DETERMINANT.md#44-the-factor-at-a-prime-dividing-the-smaller-block)
the integrals without the leading singular factor equal the
corresponding $R$ times the size model up to $O_J(XL^{-J})$.
Indeed the weights $B_2(t)/\log t$ and $B^W_2(t)/\log t$ have
variation bounded by a log power, uniformly in $W$, by summing
the variations of the individual terms including their jumps at
$d^2$. The offset of two in $b_0$ is harmless by the same bound.
This proves (3) and (5). The limit $2\log2$ of the two size
functions follows from the [two-block calculation](TWO_BLOCK.md).

## 6. Numerical checks

[Short shifts](checks/short_shifts.csv) and [cell comparisons](checks/short_cells.csv)
use the common denominator $\mathfrak S R$ for each trial set.
The numerical $\mathfrak S$ uses primes through $10^6$.
The shift table takes $Y$ equal to the integer parts of
$X^{1/6},X^{1/4},X^{1/3},P/2$. For the finite comparison its
`model` columns average
$$
 \frac{\mathfrak S(2\ell)}{\mathfrak S}
        (1,B^{(1)}_{2\ell,X},B_{2\ell,X})
$$
over the actual shifts, using the [individual determinant model](DETERMINANT.md#3-individual-gaps-outside-a-small-exceptional-set).
This includes the factor $\rho(\ell)$ and omits the smaller blocks
with base $\ell$. These corrections tend to zero faster than any
inverse log power in the range of (1), since $\ell>Y$ and the
omitted terms are $O(L/\ell)$ on each partner. At the numerical
endpoints they are visible.

Here is CP with $P=9973$, $\alpha=0.99$. Coverage is the share
of odd $X/2\le b<X-2P$ receiving any hit. The mass ratio is
$\sum K_\eta/\sum m\sigma$ there. Relative RMS is the root mean
square of $K_\eta-m\sigma$ divided by the mean of $m\sigma$ on the
same set. Counts use the entire trial set.

| $Y$ | primes | coverage | mass ratio | relative RMS | mean $D_{2\ell}/(\mathfrak S R)$ | finite model |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 21 | 5 | 1.11% | 1.0135 | 9.556 | 1.27831 | 1.27770 |
| 99 | 20 | 4.38% | 1.0135 | 4.771 | 1.25236 | 1.25476 |
| 463 | 67 | 13.88% | 1.0135 | 2.598 | 1.24904 | 1.25166 |
| 4986 | 562 | 69.16% | 1.0136 | 0.889 | 1.24875 | 1.25164 |

The mass ratio is nearly unchanged because moving the same trials
only changes the interior total through its two endpoints. Even
the longest sample leaves about 31% of those partners unhit.
Agreement of the aggregate four-prime count with its finite model
at this endpoint says little about pointwise accuracy in (1).

The cell table takes consecutive intervals starting at zero, including
a final partial interval, and splits them modulo $W$. Columns ending
in `base`, `cov` and `model` give the empirical baseline, (6) and
the finite prediction (5), respectively. For comparison with (6),
subtract the predicted baseline from the single-gap size model
$B^{(1)}_{2,X}$ for $D$. This gives the column headed “predicted
difference” below. Using that size model at gap two is conjectural.

| side | $W$ | width | $D_2/(\mathfrak S R)$ | baseline | covariance | predicted difference | covariance minus prediction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CP | 6 | 12288 | 1.24213 | 1.36921 | −0.12708 | −0.12908 | +0.00200 |
| CP | 30 | 61440 | 1.24213 | 1.29825 | −0.05612 | −0.05754 | +0.00142 |
| PC | 6 | 12288 | 1.25690 | 1.38408 | −0.12718 | −0.12907 | +0.00189 |
| PC | 30 | 61440 | 1.25690 | 1.31711 | −0.06021 | −0.05753 | −0.00268 |

These rows use the same $P,\alpha$ and 2048 positions per full
residue cell. The negative covariance is largely predicted by
the difference in local factors. The last column also contains
the error of the empirical baseline. For example, in the second
row the fixed-gap difference from its size model is $-0.00945$,
the baseline difference is $-0.01087$, and subtracting gives
$+0.00142$. A small remainder here cannot establish cancellation
at gap two. Testing how the corrected differences change with
window, orientation and width is a way to look for residual bias.

### Adding the prime 5 with interval boundaries held fixed

Use both moduli at width 61440 and the same $P,\alpha$.
The table reports the increment $V_{30}-V_6$ in units of
$\mathfrak S R$, with the prediction from (6a). This comparison
uses neither the observed gap-two count nor a conjecture for it.

| side | test | measured increment | finite prediction |
| --- | --- | ---: | ---: |
| CP | $M$ | 0.07133 | 0.07101 |
| CP | $D$ | 0.07101 | 0.07154 |
| CP | $E_2$ | 0.07569 | 0.07638 |
| PC | $M$ | 0.06660 | 0.07101 |
| PC | $D$ | 0.06680 | 0.07154 |
| PC | $E_2$ | 0.07238 | 0.07638 |

For $D$, using the limit in place of the finite prediction would
give $2\log 2\cdot\mathfrak S_6/(16\mathfrak S)\simeq0.09843$.
That change alone is larger than either observed error.

### Reproduction and verification

From this directory with NumPy and Numba installed, run

```text
python -B checks/short_shifts.py
python -B checks/short_shifts.py --cells
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The first two commands print the CSV tables to standard output.
[Direct tests](checks/test_short_shifts.py) enumerate both signs
of the shifts, factor the partners, check the local factors and
compute the covariance from centered values including partial
cells. The stored gap-two columns are compared with the earlier
mixed and determinant experiments.

[MixedShortShifts.lean](BitstringSieve/MixedShortShifts.lean)
proves `exchange` and `transfer` for any finite output map. Use the
trial set for `A`, the shifting primes for `T` and the shifted
partner for `out`, sending nonpositive partners to zero with test
zero. It also proves (6) for disjoint cells and `limit_iff` given
a baseline limit. `cov_sub_cov` and `prime_step` check the exact
cancellation and algebra in (6a). Equations (1)–(5), their asymptotic
consequences and the Fourier estimates are arguments outside Lean.
