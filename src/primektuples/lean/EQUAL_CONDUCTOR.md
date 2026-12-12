# Equal conductors and the actual gap

In the [endpoint character expansion](ACCUMULATION.md#6-which-character-pairs-can-carry-an-endpoint-discrepancy)
the least favorable case for the norm bound is $d=e$. There is an
explicit way to sum those terms. The answer explains why bounding
them as an error is difficult.

* On a genuine shifted match of units, the part with $d=e$ has
  an exact positive weight. Its limiting value is
  $\prod_{p>2}(1-2/(p-1)^2)\simeq 0.385282$.
* For the full sample, going **one prime beyond** the first
  primorial $W_*\ge X$ makes the total contribution of unmatched
  pairs $o(Z)$. This also works at $W_*$ itself outside a set of
  prime endpoints of logarithmic density zero in the sense of
  Section 4. At some finite endpoints the distinction is large.
* A finer calculation keeps one triple of conductors,
  $d=e=W/2$ and $t=W/6$, where $t$ is the conductor of the
  product character. The gap-two question is equivalent to
  cancellation in this single block at a specified scale. This
  calculation either uses shorter intervals at $W_*$ or a larger
  primorial of size $X^{1+o(1)}$ for the whole sample.

The reduction does **not** give cancellation at gap two. It shows
that the equal-conductor part can carry a fixed fraction of any
discrepancy there. The asymptotic arguments in this note are on
paper. Section 7 lists the finite statements checked in Lean.

## 1. Counts, characters and scale

Use [the accumulation notation](ACCUMULATION.md#1-chain-and-exact-endpoints).
Let $P=p_N$, $X=P^2$, $L=\log X$, $L^{-A}\le 1-\alpha\le1/10$
for fixed $A>0$, and $\lambda=\log((2-\alpha)/\alpha)$.
For $3\le n<N$ take $p_n^2\le a+2<p_{n+1}^2$. The composite
member $c$ is $a$ for CP and $a+2$ for PC, with respective signs
$\eta=1,-1$. Write $f(c)$ for the trial indicator, requiring
$c$ composite with least prime factor exceeding $p_n^\alpha$.
Extend $f$ by zero. Write $G$ for one of three tests on odd partners
$b>1$, zero elsewhere.

| Test | Value on its support | Predicted coefficient $\gamma$ |
| --- | --- | ---: |
| $M$ | 1 for prime $b$ | 1 |
| $D$ | $2\log r/\log b$ for $b=rs$ with primes $r<s$ | $2\log 2$ |
| $E$ | the same weight for coprime whole prime powers $r<s$ | $2\log 2$ |

Use **signed** $h=2\eta$ or $2\eta\ell$ for primes
$X^{1/3}<\ell\le2X^{1/3}$. Put
$$
 C_h=\sum_{0\le c<X} f(c)G(c+h),\qquad
 Z=\mathfrak S\sum_{f(c)=1}\frac1{\log(c+2\eta)}
    \sim\mathfrak S\lambda X/L^2,\quad
 \mathfrak S=2\prod_{p>2}(1-(p-1)^{-2}).
$$
For any function of $h$ use the linear difference
$$
 \mathcal L U=U(2\eta)-\mathbb E_\ell U(2\eta\ell).
$$
The [short-shift result](SHORT_SHIFTS.md#1-count-hits-at-a-fixed-partner)
gives $\mathbb E_\ell C_{2\eta\ell}/Z\to\gamma$. Thus the target is
$\mathcal L C=o(Z)$. The local kernel and the estimates for
unmatched pairs below are independent of that result.

Let $W$ be an even primorial with $\log W\sim L$. Its largest prime
is asymptotic to $L$, so $(h,W)=2$ for large $X$. Work with
$0\le c,b<X$ and $(c,W)=1$. For $g=(b,W)$ let $q=W/g$.
Use characters $\chi\bmod W$, $\psi\bmod q$ extended by zero on
nonunits. Their respective conductors are $d,e$. Write
$t=\operatorname{cond}(\chi\psi^\uparrow)$, lifting $\psi$ to
the units modulo $W$.

For a set $\mathcal B$ of triples $(d,e,t)$, define its contribution
in **count units** by pairing $f(c)G(b)$ with the kernel
$$
 \mathcal K_{\mathcal B}(c,b;h)=
 \frac1{\varphi(W)\varphi(q)}
 \sum_{\substack{\chi,\psi\\(d,e,t)\in\mathcal B}}
 \overline{\chi(c)\psi(b/g)}
 \sum_{\substack{v\bmod W\\ g\mid v+h}}
             \chi(v)\psi((v+h)/g).                         \tag{1}
$$
The outer sum runs over all character pairs having the specified
conductors. This is [the earlier expansion](ACCUMULATION.md#4-a-character-expansion-for-the-shifted-residue-counts)
after multiplying by $X^2/W$ and expanding both coefficients.
Summing all blocks gives the indicator of $b\equiv c+h\bmod W$.
Let $J_{=}(h)$ be the sum for $d=e$ over the whole sample. Write
$J_{\rm both}$ for $d=e=W/2$ without a condition on $t$ and
$J_{\rm top}$ for $(d,e,t)=(W/2,W/2,W/6)$.

## 2. Inverting the equal-conductor projection

At an odd $p\mid W$ put $n=p-1$, $x=c\bmod p$, $y=b\bmod p$,
and first take $x,y\ne0$. All additions in a local test are modulo
$p$. On the two unit groups consider the matrix
$$
 A(x,y)=\mathbf1_{x+h=y},\quad
 R_x=\frac{\mathbf1_{x+h\ne0}}n,\quad
 S_y=\frac{\mathbf1_{y\ne h}}n,\quad B=\frac{n-1}{n^2}.
$$
These are the entry, row mean, column mean and overall mean.
When $p\nmid g$, replacing $y$ and $v+h$ by their quotients by $g$
in (1) does not change the local kernel, since the two character
factors from $g$ cancel.

For squarefree moduli the prime $p$ divides a character's conductor
exactly when its local component is nonprincipal. By orthogonality,
the principal projection in each coordinate is averaging in that
coordinate. The four choices of local conductors therefore give

| $p\mid d$ | $p\mid e$ | kernel | value at $y=x+h$ |
| --- | --- | --- | ---: |
| no | no | $B$ | $(p-2)/n^2$ |
| yes | no | $R_x-B$ | $1/n^2$ |
| no | yes | $S_y-B$ | $1/n^2$ |
| yes | yes | $A-R_x-S_y+B$ | $1-p/n^2$ |

The sum of the first and last rows is the local equal-conductor
kernel
$$
 \boxed{E_p(x,y)=A(x,y)-\frac2{n^2}
       +\frac{\mathbf1_{x=-h}+\mathbf1_{y=h}}n.}             \tag{2}
$$
In particular most nonmatching unit entries have size $2/n^2$.
The two exceptional lines must be kept in the calculation.

If $y=0$, the character on the partner side has trivial local
component. In (1) the residue $v=-h$ is forced. The two possible
kernels, for $p\nmid d$ and $p\mid d$, are respectively
$1/n$ and $\mathbf1_{x=-h}-1/n$. Thus $E_p(x,0)=1/n$.
At 2 the local group is trivial and the kernel is 1.

The Chinese remainder theorem now gives the exact product
$\mathcal K_{d=e}=\prod_{2<p\mid W}E_p$. In particular the part
coming from genuine matches $b=c+h$ is
$$
 \sum_{\substack{0\le c,c+h<X\\(c,W)=1}}
 f(c)G(c+h)
 \prod_{\substack{2<p\mid W\\p\nmid c+h}}
       \left(1-\frac2{(p-1)^2}\right)
 \prod_{\substack{2<p\mid W\\p\mid c+h}}\frac1{p-1}.        \tag{3}
$$
Nothing has been estimated yet.

### 2.1 Separating the inverse characters

Averaging $A(ux,uy)$ over $u\ne0$ projects onto pairs with
principal product. Indeed a character pair receives the phase
$(\chi\psi)(u)$, and $u(y-x)=h$ has exactly one solution if
$x\ne y$, none otherwise. Remove the principal pair to get
the kernel of nonprincipal inverse pairs,
$$
 I_p(x,y)=\frac{\mathbf1_{x\ne y}}n-B
       =\frac{1-n\mathbf1_{x=y}}{n^2}.                      \tag{4}
$$
On a genuine unit match this is $1/n^2$. The remaining part of
the last row of the table has weight $1-(p+1)/n^2$ there.
At $p=3$ this is zero because the only nonprincipal character
is its own inverse. Consequently the largest possible product
conductor when $d=e=W/2$ is $W/6$.

Write $w_{=},w_{\rm both},w_{\rm top}$ for the three weights on
a genuine unit match. They are
$$
 \begin{aligned}
 w_{=}(W)&=\prod_{2<p\mid W}\left(1-\frac2{(p-1)^2}\right),\\
 w_{\rm both}(W)&=\prod_{2<p\mid W}\left(1-\frac{p}{(p-1)^2}\right),\\
 w_{\rm top}(W)&=\frac14\prod_{3<p\mid W}
                  \left(1-\frac{p+1}{(p-1)^2}\right).
 \end{aligned}                                              \tag{5}
$$
The last two kernels vanish if $(b,W)>1$. The five local weights
after splitting the last row sum to one and are nonnegative on a
genuine unit match. Away from the match they can have either sign.

The first product tends to $\kappa\simeq0.385282$. By
[Mertens' product theorem](https://math.colgate.edu/~integers/graham17/graham17.pdf#page=1),
$w_{\rm both}\sim c_{\rm both}/\log L$ and
$w_{\rm top}\sim c_{\rm top}/\log L$ with constants approximately
$0.316393$ and $0.267465$. In either case divide each odd local
factor by $1-1/p$ and multiply the resulting convergent product by
$2e^{-\gamma_{\rm Euler}}$. The decimal values use primes through
five million. The scale is $1/\log\log X$.

## 3. Controlling failures of the match

We prove a uniform estimate for $W\ge X$, $\log W\sim L$. In
this section the symbol $O$ in an exponent of $\log L$ denotes
an absolute constant. Uniformly for the shifts of Section 1,
$$
 \boxed{J_{=}(h)=w_{=}(W)C_h+
 O_A\left(Z\frac{\log L}{L}
       +Z\frac XW(\log L)^{O(1)}+X^{1-\nu}\right)}           \tag{6}
$$
for some absolute $\nu>0$. The middle error bounds the sum of
**absolute** contributions from pairs $b\ne c+h$ in the equal
kernel, after grouping the characters at each prime.

### 3.1 Where a pair misses

Write $k=b-c-h\ne0$ and let $R$ be the product of the odd primes
of $W$ not dividing $k$. The letter $R$ here denotes this divisor
only. Since $k$ is even, $W/R\mid k$. For fixed $R$ the number
of nonzero $k$ with $|k|\le 2X$ is at most $4XR/W$, even when
this is less than one. At primes outside $R$ the local contribution
has modulus at most one. For $p\mid R$, (2) and the $y=0$ rule give
$$
 |E_p|\le\frac{2}{(p-1)^2}
  +\frac{\mathbf1_{c=-h}+\mathbf1_{c=-k}+\mathbf1_{c=-h-k}}{p-1}.
                                                               \tag{7}
$$
The three equalities in indicators are modulo $p$. This captures
the saving of a second power of $p$ on ordinary residues.

First consider $R>X^{1/20}$. Expand the product of (7). For each
$m\mid R$ choose an exceptional line at each prime of $m$ and
take the constant term elsewhere. This imposes one residue class
on $c\bmod m$, with at most $X/m+1$ choices. Allowing all line
choices, the total per $k$ is
$$
 \ll C_0^{\omega(R)}(X/R^2+1/R).
$$
Here and below $C_i$ are absolute constants. Summing over the
allowed $k$ and $R$ costs $O(X^{19/20+o(1)})$ since
$\sum_{R\mid W}C_0^{\omega(R)}=X^{o(1)}$.
This part uses only the unit bounds on the tests.

### 3.2 A uniform sieve bound for the smaller divisors

For $R\le X^{1/20}$ put $H=h+k$. Then $H\ne0$ since
$|k|\ge W/R$ and $|h|\le4X^{1/3}$. Its odd prime divisors through
the last prime of $W$ all divide $R$, as $(h,W)=2$. For any
$m\mid R$ and any one residue class $a\bmod m$, we claim
$$
 \sum_{\substack{0\le c,c+H<X\\ c\equiv a\bmod m}}
      f(c)G(c+H)
 \ll_A \frac Zm C_1^{\omega(R)}+X^{1-\nu_0}                 \tag{8}
$$
with fixed $\nu_0>0$. The proof works also for $H=h$, $R=m=1$.

Discard $c$ or $b=c+H$ below $X^{9/10}$ at power cost. In $D,E$
discard higher powers as the larger block, at cost
$O(X^{3/4}L^{O(1)})$ by counting powers above each smaller block.
A higher power as smaller block $r\ge X^{1/20}$ costs
$O(X^{1-1/40}L^{O(1)})$ by summing $X/r$ over those powers.
The remaining possibilities are as follows.

* For a prime partner or a product of two primes both at least
  $X^{1/20}$, sieve $b$ through $z=X^{1/100}$ and bound $G$ by one.
  Use $r=1$ in the progression below.
* Otherwise fix the small prime-power block $r<X^{1/20}$, impose
  $r\mid b$, and sieve $b/r$ through $z$. Its score is
  $O(\log r/L)$.

Put $\delta=1-\alpha$. Split $c$ into intervals $[T,(1+\delta)T)$.
Each trial is $c=uv$ with primes $u\le v$, since its least factor
exceeds $X^{0.40}$ on the retained range. The prime number theorem
with arbitrary log saving gives $p_n=\sqrt c(1+O_A(\delta))$
uniformly here, by bounding consecutive prime ratios, including
the shift of two. Consequently
$$
 T^{\alpha/2}(1-O_A(\delta))\le u\le\sqrt{(1+\delta)T},
 \qquad \sum_{\text{possible }u}1/u\ll_A\delta .
$$
For the lower bound one may use $T^{\alpha/2}\exp(-O_A(\delta))$.
The sum follows by partial summation over primes, as the logarithms
of the endpoints differ by $O_A(\delta L)$ and are comparable
to $L$. This use of intervals of relative length $\delta$ allows
$\delta$ to be smaller than $1/L$.

For each $u$ the two congruences give at most one class for $v$
modulo $D=[m,r]$ since $(u,mr)=1$. Before sieving, the progression
has length parameter $N=\delta T/(uD)\ge X^{0.33}$ for large $X$.
We need $v$ and $(uv+H)/r$ to have no prime divisors up to $z$.
Use just the odd primes $l\le z$ not dividing $DH$. They each
forbid two distinct classes of the progression parameter, since
$u>z$ and the forms have distinct roots. Ignoring the other
primes is valid for an upper bound.

Here are details of the elementary upper sieve used in this step.
For squarefree $j$ made of the allowed primes set
$g(j)=2^{\omega(j)}/j$ and $u_0(j)=\prod_{l\mid j}2/(l-2)$.
The count meeting the forbidden conditions at every prime of $j$
is $Ng(j)+O(2^{\omega(j)})$ by the Chinese remainder theorem.
Write $J=\sum_{j\le z}u_0(j)$ over these squarefree integers.
Choose real weights supported there by
$$
 \sum_{\substack{d\le z\\j\mid d}}g(d)\lambda_d
        =\mu(j)u_0(j)/J .
$$
Möbius inversion gives $\lambda_1=1$ and
$|\lambda_d|\le1/g(d)\le z$. Majorize the sifted indicator by
the square of the sum of $\lambda_d$ over satisfied forbidden
conditions, including $d=1$. The main quadratic form is $1/J$,
using
$$
 g([d,e])=g(d)g(e)\sum_{j\mid(d,e)}1/u_0(j)
$$
and the defining equations. The error is $O(z^6)$ by the weight
bound and $2^{\omega([d,e])}\le z^2$.

For the denominator, the product of $1+2/(l-2)$ over allowed
$l\le z^{1/10}$ has at least half its weight on $j\le z$.
Indeed its normalized mean of $\log j$ is at most
$\sum_{l\le z^{1/10}}2\log l/l=\tfrac15\log z+O(1)$.
Before the exclusions this product is $\asymp L^2$ by the prime
harmonic sum. Primes of $m$ and the small prime divisors of $H$
cost at most $3^{\omega(R)}$, and $r$ costs at most one extra
factor 3. Prime divisors of $H$ beyond the last prime of $W$ cost
$O(1)$ in the product since they exceed a constant times $L$
and $|H|\le 3X$. Therefore the upper bound is
$\ll C_1^{\omega(R)}N/L^2$, absorbing $z^6$.

Sum over $u$, then use $\sum_T\delta T\ll X$. The result for each
$r$ before its score is $\ll_A C_1^{\omega(R)} Z/[m,r]$.
For the small blocks use
$$
 \sum_{r=p^j<X^{1/20}}\frac{\log r}{L}\frac{(r,m)}r
       \ll 1+\frac{\log m}{L}\ll1 .
$$
The terms with $p\nmid m$ use the prime harmonic sum with log
weight. For $p\mid m$ use squarefreeness of $m$ and
$\sum_{j\ge1}j/p^{j-1}=O(1)$. This proves (8).

For $H=h$ the proof gives $C_h\ll_A Z$ and the sharper bound
$O_A(Z\log L/L+X^{1-\nu_0})$ for the part with $(b,W)>1$.
Indeed for the small blocks retain only $p\mid W$ in the last
display with $m=1$. The retained larger prime cannot divide $W$.
This also bounds the cost of dropping nonunit partners in (3).
All nonunit $c$ occur in the discarded initial range. Restricting
$b$ to the sample costs $O(|h|)$.

### 3.3 Summing the missed primes

Apply (8) to the same expansion of (7) for $R\le X^{1/20}$.
At each exceptional prime the imposed class supplies the extra
factor $1/p$ in the main bound. Including all choices, the total
per $k$ is at most
$$
 C_2^{\omega(R)}\left(Z/R^2+X^{1-\nu_0}/R\right).
$$
Multiply by $4XR/W$ and sum over $R\mid W$. The second term costs
$X^{1-\nu_0+o(1)}$. The first costs at most
$$
 \frac{4ZX}{W}\prod_{p\mid W}(1+C_2/p)
       \ll \frac{ZX}{W}(\log L)^{O(1)} .
$$
Combining with the large divisors and the matched sum (3) proves
(6), with a possibly smaller $\nu$.

## 4. Which endpoint is needed?

Let $W_*$ be the first primorial at least $X$ and $W_+$ the next.
By the prime number theorem $W_+/X\gg L$. From (6),
$$
 J_{=}(h)=\kappa C_h+o(Z)\quad (W=W_+),
 \qquad
 \boxed{\mathcal L J_{=}=\kappa\,\mathcal L C+o(Z)}.         \tag{9}
$$
The replacement of the finite product by its limit uses $C_h\ll Z$.
Thus estimating the equal-conductor **difference** to $o(Z)$ is
equivalent to the fixed-gap limit. The remaining unequal-conductor
terms carry $(1-\kappa)\mathcal L C+o(Z)$ in this expansion, since
the complete kernel counts the actual match up to endpoint errors.

At $W_*$ itself the same result holds if $W_*/X$ exceeds
$\exp(\sqrt{\log L})$, for example. The other prime endpoints $P$
have zero logarithmic density with weights $\log P/P$. Indeed
for $P\le Y$ each primorial contributes a possible exceptional
interval for $\log P$ of length $O(\sqrt{\log\log Y})$ directly
below half its logarithm. Only $O(\log Y/\log\log Y)$ primorials
can occur by the prime number theorem. The sum of $\log P/P$
over primes in an interval of log length $v$ is $O(1+v)$.
The exceptional weight is therefore $o(\log Y)$ versus total
weight $\sim\log Y$. This is a weighted density statement.
It gives no uniform small error at the first endpoint.

The proof of (9) does not follow by formally substituting $W_+$
for $W_*$ in an unevaluated character sum. The two projections are
different. Formula (6) bounds the effect of pairs that agree at
some primes but miss at others in the chosen expansion.

## 5. One block with three specified conductors

There is a useful stronger calculation if we may choose the
resolution of the expansion. Write
$$
 D_X=\exp(10L/\log L).
$$
Use either of these conventions, with the same choice at all shifts.

1. For the **whole sample**, take the first primorial $W\ge XD_X$.
   This has $\log W\sim L$ and adds $o(L/\log L)$ primes after $W_*$.
2. With **the original $W_*$**, partition $[0,X)$ into consecutive
   intervals of length $\lfloor X/D_X\rfloor$ with a possible short
   last piece. In (1) sum pairs only inside the same interval and
   add the resulting sums. This uses a separate character expansion
   in each interval. It changes the block sums. A genuine match
   crosses one of the boundaries for at most $O(D_X|h|)$ integers,
   negligible here.

Let $J_{d,e,t}$ denote the count contribution for a single triple,
using the chosen convention. For each odd prime create a probability
distribution on its membership in $(d,e,t)$, in that order,

| membership | meaning | mass |
| --- | --- | ---: |
| 000 | both principal | $(p-2)/(p-1)^2$ |
| 101 | only the first nonprincipal | $1/(p-1)^2$ |
| 011 | only the second nonprincipal | $1/(p-1)^2$ |
| 110 | nonprincipal inverses | $1/(p-1)^2$ |
| 111 | both and their product nonprincipal | $1-(p+1)/(p-1)^2$ |

Let $\pi_W(d,e,t)$ be the product of these weights over the odd
primes of $W$. No conductor includes 2. This is a distribution of
**weights on a genuine unit match**, derived in Section 2. The
character sums themselves can be signed.

**Joint estimate.** Uniformly for the shifts of Section 1,
$$
 \sum_{d,e,t}\big|J_{d,e,t}(h)-\pi_W(d,e,t)C_h\big|
           \ll_A Z\frac{\log L}{L}.                         \tag{10}
$$
In particular this controls the error for any selection of triples,
even one chosen after seeing all contributions.

To prove (10), take the sum of absolute values over the five
possibilities at one odd prime. On a local match of units it is 1.
For $y=0$ the two possibilities have entries $1/n$ and
$A-1/n$, so this is also 1 on a local match. On a local miss it
is at most $40/p$ in all cases. Indeed each of the row mean,
column mean, grand mean and inverse kernel has modulus at most
$1/n$, and the entry $A$ itself is zero. It follows by multiplying
the local estimates that the absolute sum over all triples for a
pair missing at the primes of $R$ is at most $40^{\omega(R)}/R$.
Each triple specifies its local choices uniquely, including at the
primes dividing $g$.

Let $H_0$ be $X$ in convention 1 and $\lfloor X/D_X\rfloor$ in
convention 2. For each nonzero displacement $k=b-c-h$, we have
$|k|\le2H_0$ for large $X$, and at most $X$ pairs for a given $k$,
also across all intervals in convention 2. Counting multiples of
$W/R$ gives the bound
$$
 \sum_{\text{unmatched pairs}}\sum_{d,e,t}
       |\mathcal K_{d,e,t}|
    \le \frac{4XH_0}{W}\,41^{\omega(W)}
    \le X\exp\left(-(10-\log 41+o(1))L/\log L\right).
$$
This saves every fixed power of $L$, since
$\omega(W)\sim L/\log L$. No cancellation over characters of
different triples is used in this bound. The genuine unit matches
give exactly the product distribution. By Section 3.2 the excluded
initial trials, partners outside the domain and matches with nonunit
partners have total weight $O_A(Z\log L/L)$. The last of these has
total local absolute mass one, so replacing its distribution by
$\pi_W$ costs at most twice its weight. Include also the interval
boundary cost if needed. This proves (10).

### 5.1 Consequences for the original discrepancy

Subtract the prime-shift average in (10). The triangle inequality
preserves the error bound. In particular,
$$
 \mathcal L J_{\rm top}
     = w_{\rm top}(W)\mathcal L C + O_A(Z\log L/L).
$$
Since $w_{\rm top}\sim c_{\rm top}/\log L$ with $c_{\rm top}>0$,
$$
 \boxed{\quad
   \frac{C_{2\eta}}Z\to\gamma
   \quad\Longleftrightarrow\quad
   \mathcal L J_{W/2,W/2,W/6}=o(Z/\log L).
       \quad}                                               \tag{11}
$$
The identical conclusion holds with $J_{\rm both}$ in place of
$J_{\rm top}$. This is a single **conductor triple**, still a
sum over many primitive character pairs. In convention 2 it is
summed over the intervals as well. Equation (11) makes no assertion
about that single triple on the unsplit sample at $W_*$.

The distribution gives more detail about the size of the remaining
conductors. The chance a given odd prime is absent from any one
specified conductor is $1/(p-1)$. For example,
$$
 \mathbb E_{\pi_W}\log((W/2)/d)
      =\sum_{2<p\mid W}\frac{\log p}{p-1}=\log L+O(1).
$$
The same holds for $e,t$. By Markov's inequality, for any
$K=K(X)\to\infty$ the triples with one of $d,e,t$ below
$W/(2L^K)$ contribute $o(Z)$ in total absolute block mass, by
(10) and $C_h\ll Z$. Also the chance of any disagreement between
$d$ and $e$ at a prime above $u$ is at most
$\sum_{p>u}2/(p-1)^2$. Thus the differences that persist in this
expansion come predominantly from the small primes.

### 5.2 The obstruction inside one local matrix

It is helpful to see why a better operator norm on the entire
doubly centered part cannot supply the needed saving. The unit
matching matrix $A$ is a partial permutation with $p-2$ ones.
Let $P$ denote the orthogonal projection onto mean-zero functions
on the $p-1$ units. The last row of the first table is $PAP$.
For any mean-zero vector vanishing at the missing column $y=h$,
$A$ simply permutes its other coordinates and inserts one zero.
The result is still mean-zero and has unchanged norm. This is
a subspace of dimension $p-3$. Hence $PAP$ has norm exactly one
for $p\ge5$. Its remaining singular value on the mean-zero space
is $1/(p-1)$, as one sees by applying it to the centered indicator
of the missing column. The same last value applies at $p=3$.

This calculation concerns the local matching operator in unit
coordinates. A saving must use information about the vectors
being paired or the difference of shifts. For (11) every product
character is primitive at each prime $p\ge5$ of $W$ and the
shift average inserts
$1-\mathbb E_\ell(\chi\psi^\uparrow)(\ell)$ as in
[the endpoint difference](ACCUMULATION.md#6-which-character-pairs-can-carry-an-endpoint-discrepancy).
The remaining problem is to exploit the signed interaction of
those phases with the prime-product coefficients.

The [Jacobi phase study](JACOBI_PHASES.md) keeps those coefficients
fixed. At the resolutions used here, reversing the phase on any
group of primes of product at least $X^\epsilon$ gives a negligible
sum for each fixed $\epsilon>0$. With shorter intervals or a larger
primorial it also separates the original phase from every other
fixed integer power.

## 6. Direct numerical checks

[The data](checks/equal_conductor.csv) use $P=173,179,709,719$,
$\alpha=0.99$, both signs, all three tests, and $|h|=2,62$.
The prime 31 for the second magnitude exceeds all primes used in
the moduli. It is a check of the change of shift, not an estimate
of the prime-shift average. Each run uses the whole sample at
$W_*$ and at the next two primorials. None of these small examples
is meant to realize the sufficient size in Section 5.

Here is $D$ at $P=709$, $X=502681$, $|h|=2$. Values are **raw
weighted counts**. The matched part is the sum with $b=c+h$,
including the exact rule for nonunits in (3). The unmatched
part retains signs. The absolute column sums absolute values
after the local projection, before summing pairs.

| side | $W/X$ | equal matched | equal unmatched | equal absolute unmatched | top matched | top unmatched |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CP | 1.016 | 35.55746 | 94.69091 | 504.18921 | 5.96588 | −4.01475 |
| CP | 19.296 | 34.47323 | 0.96644 | 22.57196 | 5.40170 | 2.86754 |
| CP | 443.806 | 32.72319 | −0.00726 | 0.55721 | 4.81833 | 0.01686 |
| PC | 1.016 | 46.01160 | 82.47026 | 495.07427 | 8.76203 | −7.38028 |
| PC | 19.296 | 43.77104 | 0.44667 | 21.52316 | 7.77790 | 2.33080 |
| PC | 443.806 | 41.43249 | 0.00242 | 0.53630 | 6.93549 | 0.02356 |

Here $W_*=510510$. At the first endpoint the unmatched contribution
is larger than the genuine matches in the equal-conductor sum.
The complete character expansion still gives the actual count.
Large terms in different conductor classes can compensate for one
another. With one more prime the equal-conductor error is smaller
while the single-triple error is still conspicuous. This is why
(9) and (11) use different sufficient conditions.

## 7. Reproduction and verification

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/equal_conductor.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/equal_conductor.py) prints the data to standard
output. It evaluates real local entries for every contributing pair.
`direct` keeps $(c,W)=1$ and both integers in the sample.
`unit` also requires $(b,W)=1$. These restrictions can change the
finite count when $W$ changes. `equal`, `both` and `top` give the
three projected sums. Their suffixes `_weight`, `_diag`, `_off`
and `_abs_off` refer to (5), the matched sum, the signed unmatched
sum and its absolute majorant.

[The independent tests](checks/test_equal_conductor.py) construct
the complex characters modulo 30 and 210. They classify conductors
by restrictions to individual prime components and invert the
corresponding blocks of (1). They check all unit $c$, all odd $b$
including every gcd class, both signs and two shift magnitudes.
They also verify the singular values of the centered matrices and
independently enumerate the matched parts of all saved rows.

[MixedEqualConductor.lean](BitstringSieve/MixedEqualConductor.lean)
proves the local row, column, total and dilation identities,
the real formulas for the equal and inverse parts, the weights
on a match and their normalization, the product of equal weights,
a finite absolute error inequality, and the conditional equivalence
of normalized limits. The character interpretation, analytic bounds
and resulting asymptotics are outside Lean.
