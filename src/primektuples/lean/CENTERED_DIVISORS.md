# Centering the logarithm at the square root

The [earlier even-pair comparison](EVEN_PAIRS.md)
already transfers the gap-two problem to two signed
composite weights and gives a quantitative error.
Here we return to that midpoint on the rough sample
of [the preceding calculation](ROUGH_INVERSE.md).
Our $2B(m)$ is exactly $(\log m)H(m)$ there, with
$H$ as in the earlier comparison.

The additional result here concerns the mixed terms
**before** summing over divisors. Even if $D=X^{1/2+o(1)}$
approaches the square root from above, we get an
asymptotic on rough $D<d\le2D$ with absolute values
around the individual errors. See
[Section 3.4](#34-individual-rough-divisors-in-a-dyadic-interval).
The estimate allows arbitrary signs on the rows indexed
by $d$. It does not impose any sign on the other
factor $(p+h)/d$.

All analytic arguments below are for review, outside
Lean. The inputs beyond ordinary progression counts
are [Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf),
[Maynard's fixed residue theorem, Theorem 1.1](https://arxiv.org/pdf/2006.06572#page=3)
and the [inverse-sum argument](ROUGH_INVERSE.md#5-counting-with-an-extra-residue-class).
The November 2026 preprints are unnecessary here.

## 1. Exact identity and the remaining estimate

Keep $L=\log X$, $Y=\exp(\sqrt L)$. Use
$$
      [F,G]=\sum_{X<n\le2X}^{*} F(n)G(n+2)
$$
where the star requires $n(n+2)$ squarefree and free
of primes through $Y$. Write $P_*(m)=\mathbf1_{m\ {\rm prime}}\log m$
and $\mathfrak S=\mathfrak S(\{0,2\})$. Define
$$
     B(m)=\sum_{\substack{d\mid m\\d<\sqrt m}}
                        \mu(d)\log\frac{\sqrt m}{d}.
$$
For squarefree $m>1$,
$$
                  P_*(m)=(1-\mu(m)) B(m).                         \tag{1}
$$
Indeed subtract $\tfrac12\log m\sum_{d\mid m}\mu(d)=0$
from the usual divisor formula for the von Mangoldt
function. Pairing $d$ with $m/d$ negates the centered
log and multiplies the sign by $\mu(m)$. This proves
(1), formalized as [`half_prime`](BitstringSieve/RoughInverse.lean).
In particular $B$ vanishes on odd-parity composites.

The three evaluations proved below are
$$
  [B,B]=\mathfrak S X+O_A(X/L^A),\qquad
  [P_*,B]=\mathfrak S X+o(X),\qquad [B,P_*]=\mathfrak S X+o(X).
                                                                    \tag{2}
$$
Here $A$ can be any fixed positive number. It follows
that $[\mu B,B]=[B,\mu B]+o(X)=o(X)$, and
$$
 \boxed{[P_*,P_*]=\mathfrak S X+[\mu B,\mu B]+o(X)} .              \tag{3}
$$
Products inside one argument are pointwise.
Thus $[\mu B,\mu B]=o(X)$ is equivalent to the
conjecture for this gap. It is still open.

There is also a version with **only composites**.
Define $E(m)=2\mathbf1_{\mu(m)=1}B(m)$ for $m>1$.
On the sample, $E=2B-P_*$. Hence
$$
                        [E,E]=[P_*,P_*]+o(X).                      \tag{4}
$$
This has no free choice of a second cutoff, and no
additional unknown mixed term. Both entries must
have an even number of distinct prime factors. For
$m=pq$ with $p<q$ prime, $E(m)=2\log p$. For four
distinct primes with logarithms all close to one
quarter of $\log m$, $E(m)$ is negative, as the
four single-prime subtractions outweigh the initial
term and the two-prime corrections tend to zero
relative to $\log m$. So (4) is a signed sum.

## 2. The ordinary divisor term

The model calculation of
[Sections 2 and 5–7](ROUGH_INVERSE.md) applies with
both divisors up to $\sqrt{3X}$. In detail, use the
short small-prime expansion there and apply the counting
estimate with, for example, $\sigma=0.51$, treating
blocks with a divisor below $X^{0.43}$ by ordinary
progression counts. The moving cutoffs can be frozen
as in [Section 7](ROUGH_INVERSE.md#7-two-separate-sign-cancellations-on-the-large-cofactors)
with both divisor lengths of order at most $\sqrt X$.
The change from freezing only those cutoffs is
negligible to any prescribed log power. At each
$t\in[X,2X+2]$ the signed harmonic sum is
$$
       \sum_{d\le Z}\frac{M(d)}d \log(\sqrt t/d)
                    =V^{-1}+O_A(L^{-A})
$$
uniformly for $Z\asymp\sqrt X$, by (6) of that note,
subtracting half the log times the first sum there.
Here $M(d)=\mu(d)\mathbf1_{P^-(d)>Y}$ and
$V=\prod_{p\le Y}(1-1/p)$. The small-prime density
is $\mathfrak S V^2(1+O(1/Y))$. This proves the
first assertion of (2).

## 3. A mixed estimate uniform in the divisor coefficient

Let $p$ run over primes in $(X,2X]$ and let $h=2$ or
$-2$. Write $R(m)=\mathbf1_{P^-(m)>Y}$ with $R(1)=1$.
Set
$$
     w_d(t)=\max\{0,\log(\sqrt{t+h}/d)\},\qquad
     W=\prod_{2<\ell\le Y,\ \ell\ {\rm prime}}
                           (1-1/(\ell-1)).
$$
The following holds for **all** $|\lambda_d|\le1$ supported
on rough $d$. It suffices to take $d\le\sqrt{3X}$.
$$
\begin{aligned}
 &\sum_p (\log p) R(p+h)\sum_{d\mid p+h}\lambda_d w_d(p)\\
 &\hspace{12mm}= W\sum_p(\log p)\sum_d
                    \frac{\lambda_d}{\varphi(d)}w_d(p)+o(X).
\end{aligned}                                                     \tag{5}
$$
In particular the sum over $d$ of the absolute discrepancies
at each $d$ is $o(X)$. The log in $w_d$ vanishes precisely
where the available level for sieving $p+h$ runs out.

Taking $\lambda_d=M(d)$ proves the mixed assertions
of (2). Indeed, in the model $1/\varphi(d)$ may be
replaced by $1/d$ with negligible error, by roughness.
The harmonic computation in Section 2 then applies
and $W=\mathfrak S V(1+O(1/Y))$. Use the prime number
theorem for $\sum_p\log p$. On the arithmetic side
one can impose squarefreeness by
[the square-divisor estimate](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
and translating either endpoint by two costs $X^{o(1)}$.
There are no shared prime divisors at this shift on odd starts.

### 3.1. The cost of the sieve at a prescribed depth

Write $s=\sqrt L$, so $Y=X^{1/s}$. Use the
[block weights](CENTRAL_DIVISORS.md#3-sieve-weights-that-preserve-the-separation)
with odd primes only and a parameter $b$ large enough.
Take block orders $2\lfloor b/8\rfloor+2i$ on the primes
in $(Y^{2^{-i-1}},Y^{2^{-i}}]$. Each upper product and
each product with one error factor expands into a sum
over $z\mid p+h$, with coefficients bounded by one and
$$
                   z\le Y^b ,
$$
since $4\lfloor b/8\rfloor+6\le b$. There are $O(\log L)$
products. In the model the hit probability is $1/(\ell-1)$
independently for odd primes $\ell\le Y$, since the prime
position is a unit. The expected upper product differs
from $W$ by at most the expected sum of the error products,
which is
$$
                  \ll W\exp(-c b\log b).                          \tag{6}
$$
The constants are absolute. Indeed the block means are
bounded and the pass probabilities in each block are
bounded below. The error ratios are therefore bounded by
a constant times $K_0^{j+1}/(j+1)!$ at order $j$ for an
absolute $K_0$. Multiplying the upper bounds and summing
these errors gives (6) also when $b$ varies with $X$.

For a set $\mathcal D$ of rough divisors suppose the
progression errors on $q=dz$, for all the markers just
described, have sum of absolute values $O_A(X/L^A)$
for every $A$ at each endpoint $t\in[X,2X]$, uniformly
in $t$. Here use residue $-h$ and subtract
$\pi(t)/\varphi(q)$ from $\pi(t;q,-h)$. Each modulus
specifies $d,z$ uniquely. For each of the products we
can insert $\lambda_d w_d(t)\log t$ by partial summation:
its absolute value is $O(L^2)$ and its derivative is
$O(L/X)$ almost everywhere, with no jump at the cutoff.
Thus the same distribution estimate applies to the
weighted sums. One needs only the bound at each $t$
summed over the moduli before integrating in $t$.

Apply this to the upper product and to the one-factor
errors with absolute coefficients $|\lambda_d|$. Their
model factors separate as $1/\varphi(d)$ times the
block expectation, since $(d,z)=1$. By (6), the error
in (5) on $\mathcal D$ is at most
$$
 \ll_A X W \exp(-c b\log b)
       \sum_{d\in\mathcal D}
            \frac{\sup_t w_d(t)}{\varphi(d)} + O_A(X/L^A).         \tag{7}
$$
Constants in the last term can depend on fixed margins
in the distribution estimates. The constant on the
first term is absolute.

### 3.2. Bands below the square root

We will use
$$
       \sum_{H<d\le HY,\ R(d)=1}1/d\ll 1                         \tag{8}
$$
uniformly for $H>0$. For $H\le Y^{C_0}$ this follows
from the Euler product over $Y<\ell\le Y^{C_0+1}$ for
fixed large $C_0$, allowing also the unit. Above that
threshold use the same upper block sieve with a fixed
large $b_0<C_0/2$, this time on ordinary integers with
hit probability $1/\ell$ including two. On an interval
$(T,2T]$ the count is $\ll T/\log Y+Y^{b_0}$ by
Mertens' product and rounding once per marker.
Summing the harmonic bounds on dyadic blocks gives (8).
For the rough $d$ here $\varphi(d)\gg d$ uniformly,
and $W\asymp 1/\log Y$.

Fix a large integer $K$. Write $D_0=\sqrt{3X}$ and
use bands
$$
             D_0 Y^{-j-1}<d\le D_0 Y^{-j},\qquad j\ge0.
$$
In band $j$ the weight is at most $(j+1)\log Y$.
For $j\ge K$ use $b=j/2$. Then $dz\le D_0Y^{-j/2}$,
well inside Bombieri–Vinogradov for every fixed
logarithmic saving. There are $O(\sqrt L)$ nonempty
bands, so the accumulated distribution errors remain
negligible. Equations (7) and (8) bound the error
divided by $X$ from all these bands by
$$
       \ll \sum_{j\ge K}(j+1)\exp(-c' j\log j)+o(1).              \tag{9}
$$
This tail tends to zero with $K$. A single sieve depth
on all bands would lose the summable bound.

### 3.3. The first K bands

Fix $0<\eta<1/100$ independently of $X$. Call a
divisor in these bands good if some factor $f\mid d$
satisfies
$$
                   X^\eta\le f\le X^{1/20}.
$$
For the good divisors take $b=\eta s/8$. The modulus
$q=dz$ then has $q\le X^{1/2+\eta/4}$ for large $X$.
Apply [Maynard, Theorem 1.1](https://arxiv.org/pdf/2006.06572#page=3)
with $q_1=f,q_2=q/f$. In exponents $a=\log f/L$,
$t_0=\log q/L$ the conditions are
$$
 \begin{aligned}
           a+2(t_0-a)&<1,\\
          12a+7(t_0-a)&<4,\\
          20a+19(t_0-a)&<10 .
 \end{aligned}
$$
All have fixed positive margins by
$\eta\le a\le 1/20$ and $t_0\le 1/2+\eta/4$
([`progression`](BitstringSieve/RoughInverse.lean)).
Choose the theorem's $\epsilon$ sufficiently small
in terms of $\eta$ and split the factor lengths into
dyadic blocks. These margins absorb endpoint rounding
and allow each prime-count endpoint in $[X,2X]$.
Choose one factorization for each modulus. The
absolute values in the theorem allow this restriction.
Thus (7) applies, giving $o_{K,\eta}(X)$ in the
first $K$ bands on good divisors.

Here are two bounds for the others. First their
harmonic mass satisfies
$$
            \sum_{\substack{D_0Y^{-K}<d\le D_0\\
                          R(d)=1,\ d\ {\rm not\ good}}}\frac1d
                        \ll K\eta .                               \tag{10}
$$
For sufficiently large $X$ depending on $K,\eta$,
write $d=u v$ with $u$ the product, with multiplicity,
of all prime factors below $X^\eta$. Then $u<X^\eta$:
otherwise the first crossing of that threshold
produces a divisor between $X^\eta$ and $X^{2\eta}$.
All primes of $v$ exceed $X^{1/20}$ and $v>1$.
The sum of $1/u$ allowing all primes between $Y$
and $X^\eta$ is $\ll\eta L/\log Y$. For each $u$
write $v=\ell v'$ taking one of its primes. The total
harmonic mass of possible $v'$ is bounded by an absolute
constant by the Euler product over $(X^{1/20},3X]$.
For fixed $u,v'$ the prime $\ell>X^{1/20}$ is confined
to an interval of multiplicative ratio at most $Y^K$.
Its harmonic mass is $\ll K\log Y/L$ by summing the
elementary prime upper bound on dyadic blocks.
This proves (10) with an absolute constant.

Second, for each such $d$,
$$
  \#\{X<p\le2X:\ p\ {\rm prime},\ d\mid p+h,\ R(p+h)=1\}
                         \ll \frac{X}{d L\log Y}.                 \tag{11}
$$
To verify this without a distribution result at modulus
$d$, sieve the free integer $c=(p+h)/d$ in its interval
of length $X/d$. Sieve $dc-h$ through $X^\nu$ for a
sufficiently small fixed $\nu>0$, and $c$ through $Y$.
For odd $\ell\le Y$ there are two forbidden residues
because $(d,2)=1$, $R(d)=1$ and $|h|=2$. At two there
is just one. For $Y<\ell\le X^\nu$ there is one unless
$\ell\mid d$, when there is none. Their pass product
is $\ll1/(L\log Y)$ by Mertens and $d/\varphi(d)\ll1$.
Use the block upper sieve with endpoint $X^\nu$ and
fixed large depth $b_0$, recording a hit in the union
of the forbidden residues. Means are still bounded
and block pass probabilities bounded below. For each
marker $z$ the number of roots is at most $2^{\omega(z)}$,
so the rounding cost is at most $X^{\nu b_0+o(1)}$.
Choose $\nu b_0<1/4$. This proves (11).

Now (10) and (11), with $w_d\le K\log Y$, bound the
arithmetic contribution of the bad divisors by
$O(K^2\eta X)$. The model costs the same by (10).
Combining with (9) gives
$$
 \limsup_{X\to\infty}\frac{|\text{error in (5)}|}{X}
     \ll \sum_{j\ge K}(j+1)e^{-c'j\log j}+K^2\eta .
$$
First let $\eta$ decrease to zero with $K$ fixed,
then let $K$ grow. This proves (5) for both shifts
and completes (2). The bound is uniform in the
divisor coefficients, with no claimed rate of decay.

### 3.4. Individual rough divisors in a dyadic interval

In fact one can localize much more sharply than (5).
Let $D=X^{1/2+o(1)}$ on either side of the square
root, independently of $Y$. Put
$$
     N_d=\sum_{\substack{X<p\le2X,\ p\ {\rm prime}\\
                          d\mid p+h,\ R(p+h)=1}}\log p .
$$
Then the **sum of absolute discrepancies** satisfies
$$
 \boxed{\sum_{D<d\le2D,\ R(d)=1}
             \left|N_d-\frac{XW}{\varphi(d)}\right|
                                          =o(X/L).}               \tag{12}
$$
This has a nonzero main scale. Indeed
$$
           \sum_{D<d\le2D,\ R(d)=1}N_d
                       \sim\mathfrak S V^2 X\log 2\asymp X/L .
$$
Here $W$ and $V$ are as above. The same results hold
if $p+h$ must be squarefree, by the square-divisor bound
and divisor moments. Consequently, except for $o(DV)$
of the rough divisors in this interval, the relative
error is less than any prescribed fixed positive
tolerance for large $X$.

To prove (12), split into the same good and bad divisors
at fixed $\eta$. Eventually $2D\le X^{1/2+\eta/8}$,
so the good ones still admit $b=\eta s/8$. Use the
proof of (7) with $w_d(t)=1$ on this interval, and
choose the signs of the discrepancies as $\lambda_d$.
By Section 2.1 of [the preceding note](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
applied to one member at scale $D$, the count of
rough integers through any $T\in[D,2D]$ is
$VT+O_A(D/L^A)$. Indeed the same markers have size
$X^{o(1)}$ and the exceptional-set estimate holds
with $T$ in the leading term. Thus
$\sum_{d\sim D}R(d)/d=V\log2+O_A(L^{-A})$.
Use the prime number theorem with arbitrary log saving
to replace $\sum_p\log p$ by $X$. This gives the main
scale and makes the good-divisor error $o_\eta(X/L)$.

For bad $d$, the prime $\ell$ in the proof of (10)
is now in an interval of multiplicative ratio at
most two. Its harmonic mass is $O(1/L)$. The bad
harmonic mass is therefore $O(\eta/\log Y)$ with
an absolute constant. Equation (11) applies since
$X/d=X^{1/2+o(1)}$. Both the arithmetic sum and the
model over these $d$ cost $O(\eta X/(\log Y)^2)
=O(\eta X/L)$. Let $\eta$ decrease to zero after
the large-$X$ limit. This proves (12).

For example, (12) proves the cancellation
$$
          \sum_{D<d\le2D} M(d) N_d=o(X/L).                         \tag{13}
$$
The model cancels by [the harmonic estimate](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation).
One may even take an arbitrary interval within
$(D,2D]$ in (13). This evaluates the mixed contribution
of **one** such dyadic interval even with a further
factor $\log((p+h)/d)$ at the target scale $o(X)$:
replace this factor by $\log(X/D)$ at total cost
$O(X/L)$ using the unsigned estimate. There is no
rate in (12) that allows summing this last conclusion
over all $\asymp\sqrt L$ dyadic intervals in the
first band. This is why the centered weight still
matters in (5).

## 4. What still requires arithmetic input

Equation (2) fixes three linear combinations of
the four sign classes under the weight $B(n)B(n+2)$.
The identity (1) makes the negative-negative class
exactly one quarter of the log-weighted prime count.
Equation (4) makes the positive-positive class equally
large up to $o(X)$. Neither assertion determines their
common leading term. In particular no independence of
the two signs follows from their separate cancellations.
