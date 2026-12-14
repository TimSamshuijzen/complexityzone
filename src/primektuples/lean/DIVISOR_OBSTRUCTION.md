# A limitation of divisor tests using actual integers

The [grouped correction](GROUPED_FACTORS.md) leaves a pair of
balanced triples with weight four. Is that a defect of the
choice of coefficients? Here is an obstruction for an entire
class of divisor tests. It uses actual primes, products and
residue classes.

For example, there are signed weights $f$ of modulus at most
one on short intervals at $X$ such that
$$
      \sum_{d\mid v} f(v)=0 \quad (d\le X^{5/8}),\qquad
      \sum_{v\ {\rm prime}} f(v)\sim
         0.07118136648\ldots\ \#\{v\ {\rm prime}\}.              \tag{1}
$$
In the first sum $d$ is fixed and **$v$ varies** on the
sample. The sample can be restricted to a unit residue class
modulo a growing primorial. Only primes, certain semiprimes
and the balanced triples are used. A version with a positive
constant works for **every fixed exponent less than one**.

This gives two nonnegative models for any fixed admissible
pattern of $k\ge2$ offsets. They have the same proper marginals
and identical totals in all the tests of Section 1. Their
prime-tuple leading constants differ. At $5/8$ the two constants
relative to the Hardy–Littlewood prediction are
$1\pm(0.07118136648\ldots)^k$.

**These models allow the gaps to vary.** They impose the
pattern modulo the primorial and put the translated starts
in the same short interval. They do not impose equality of
the starts. In particular this is neither a counterexample to
Hardy–Littlewood nor a limitation on arguments that exploit
the exact difference equation. It is an obstruction to
determining the prime count from the indicated observations
alone, even with exact data in a localized model.

The [fixed-shift argument](SHIFTED_OBSTRUCTION.md)
keeps the original differences exactly and treats a more
restricted class of tests on the other positions.

## 1. The observations and the two models

Fix distinct nonnegative offsets $h_1,\ldots,h_k$ with
admissible set $\mathcal H$, and $0\le\theta<1$.
Write $L=\log X$ and let $M$ be the product of primes
through $\log\log X$. Thus $M\le L^2$ for large $X$.
Partition $(X,2X]$ into $\lfloor X^\sigma\rfloor$ equal
intervals $I$ of length $H$, for a fixed $\sigma>0$
specified below. Within each interval split the integers
again by their class $b\bmod M$. Write
$$
        C=\{s\in I:s\equiv b\bmod M\},\qquad N=|C|.
$$
Use tuples $(v_1,\ldots,v_k)$ with $v_i-h_i\in C$ for
every $i$. Thus for all $i,j$,
$$
  v_i-v_j\equiv h_i-h_j\pmod M,\qquad
  |v_i-v_j-(h_i-h_j)|<H .
$$
Each model has total mass $N$ in this cell, and each
individual translated coordinate has weight exactly one
at each $s\in C$.

For each cell separately the models give the same total
as the reference weight $N^{1-k}$ on $C^k$ for every
linear combination of the following tests:
$$
        \mathbf1_{d\mid v_i}\ G((v_j)_{j\ne i}),
                    \qquad 1\le d\le X^\theta .                 \tag{2}
$$
Here $G$ is completely arbitrary and can depend on the
cell, $i$ and $d$. This includes every proper marginal
by taking $d=1$, and simultaneous divisibility tests
at one position when their least common multiple is
within the cutoff. The coefficients can be selected
separately for every test. In particular the statement
includes exact values of all the *other* integers.

Nevertheless, for a constant $\alpha>0$ the two
prime-tuple masses summed over the cells are
$$
 \boxed{\quad
       (1\pm\alpha^k+o(1))\,\mathfrak S(\mathcal H)
                             \frac{X}{L^k}.\quad}               \tag{3}
$$
We can take $\sigma=1/8$ and $\alpha$ given by (8)
when $\theta=5/8$. The construction for an arbitrary
fixed $\theta$ is in Section 4.

### 1.1. From one coordinate to the full pattern

Suppose that, for each unit class $b+h_i\bmod M$, on the
integers $v\in C+h_i$ we have a function $|f_i|\le1$ with
$$
 \begin{aligned}
   \sum_{\substack{v\in C+h_i\\d\mid v}}f_i(v)&=0
                                     &&(d\le X^\theta),\\
   \sum_{v\in C+h_i}P(v)f_i(v)&=(\alpha+o(1))
                  \sum_{v\in C+h_i}P(v),                        \tag{4}
 \end{aligned}
$$
uniformly in the cells, where $P$ is the prime indicator.
On nonunit classes take $f_i=0$. Define the two weights
$$
          N^{1-k}\left(1\pm\prod_i f_i(v_i)\right).             \tag{5}
$$
Both are nonnegative. Their difference from the reference
weight gives zero on (2) by summing first over $v_i$.
The change on the all-prime test is the product of the
second sums in (4), times $\pm N^{1-k}$. In a nonunit cell
the all-prime test is identically zero for large $X$.

On unit classes there are $(1+o(1))H/(\varphi(M)L)$ primes
by Section 2. Also $N=H/M+O(1)$. The number of classes $b$
giving all unit coordinates is
$M\prod_{p\mid M}(1-\nu_{\mathcal H}(p)/p)$, where $\nu$
counts distinct residues of the offsets. Summing the
reference count gives
$$
 (1+o(1))\frac X{L^k}
       \prod_{p\mid M}\frac{1-\nu_{\mathcal H}(p)/p}{(1-1/p)^k}
                \sim \mathfrak S(\mathcal H) X/L^k.
$$
This proves (3). The prime-count asymptotic just used is
one-dimensional. No prime-tuple asymptotic is assumed.

### 1.2. An absolute approximation bound

Let $G_0$ be **any** linear combination of (2) with the
choices above. Under the reference weights,
$$
  \sum_C N^{1-k}\sum_{v_i-h_i\in C}
     \left|\prod_i P(v_i)-G_0(v_1,\ldots,v_k)\right|
    \ \ge\ (\alpha^k-o(1))\,\mathfrak S(\mathcal H)\frac X{L^k}.
                                                                    \tag{6}
$$
Multiply the difference inside the absolute value by the
bounded product $\prod f_i$ before summing. The term $G_0$
drops out and (4) gives the bound. There is also the
one-variable consequence on every unit cell. For every choice
of coefficients $\lambda_d$,
$$
  \sum_{v\in C+h_i}\left|P(v)-
           \sum_{d\mid v,\ d\le X^\theta}\lambda_d\right|
          \ge(\alpha-o(1))\sum_{v\in C+h_i}P(v).
$$
These are lower bounds for approximation on the stated
samples. A signed estimate for the actual fixed-gap sum
can succeed without giving such an absolute approximation.

## 2. Prime input

We use [Timofeev's short-interval estimate as stated by
Koukoulopoulos, (1.1)](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=1).
For $t$ between fixed positive powers of $X$, $t^{7/12+\epsilon}
\le h'\le t$, and $M\le L^2$, it gives uniformly in unit classes
$$
   \#\{t<p\le t+h':p\equiv b'\pmod M\}
           =(1+o(1))\frac{h'}{\varphi(M)\log t}.                \tag{7}
$$
Indeed $M$ is within the allowed mean over moduli by a
power margin, so one can bound its individual discrepancy
by that sum with arbitrary log saving. Divide the prime log
weights by $\log t+O(1)$. We use (7) only with a fixed
positive margin above $7/12$.

## 3. The balanced triples at level five eighths

Here $H\sim X^{7/8}$. Fix one translated unit cell, an
interval $(t,t+H]$ in one reduced class modulo $M$, with
$X\le t\le 3X$. Write $A$ for the number of primes in it.
Call a prime small in this section when
$X^{1/4}<p\le X^{3/8}$.

* Let $T$ count squarefree triples of small primes in the
  cell, and $T_p$ those containing $p$.
* Let $S_p$ count the semiprimes $pq$ in the cell with
  the specified small prime $p$. Necessarily $q>X^{5/8}$.
  In particular the sets for different $p$ are disjoint.

Give weight $+1$ to the triples, $-T_p/S_p$ to each of
the semiprimes for $p$, and $2T/A$ to every prime.
Give weight zero elsewhere. We show below that the denominators
are positive and the weights have modulus at most one for
all sufficiently large $X$.

The divisor identities (4) are exact. A nontrivial divisor
through $X^{5/8}$ on this support can only be one small prime.
Indeed any two factors of a triple have product greater than
$X^{5/8}$ since the remaining factor is at most $X^{3/8}$.
The signed total for $p$ is $T_p-T_p=0$. The total for the
unit is $T-3T+2T=0$. This is the five-term identity
$$
          2c-(c+x)-(c+y)-(c+z)+(c+x+y+z)=0
$$
with the three middle terms allocated among actual semiprimes.

For $x=\lambda(p)=\log p/L$, (7) gives
$S_p\sim H/(p\varphi(M)(1-x)L)$ uniformly by counting the
large prime in the progression after division by $p$.
For $T_p$ write the remaining primes as $q<r$, and sum
over $q$. The limiting exponent range $y=\lambda(q)$ is
$$
                    5/8-x\le y\le(1-x)/2 .
$$
For each $q$ in the interior count $r$ in the appropriate
unit class by (7), with leading term
$H/(pq\varphi(M)(1-x-y)L)$. This is uniform even up to
the slightly enlarged range allowed by the actual endpoints.
Indeed $1-x-y\ge5/16-o(1)$ and the short length at
$t/(pq)$ has relative size $H/t\asymp X^{-1/8}$. Its
relative exponent measured at that scale is at worst
$-(1/8)/(5/16)+o(1)$, giving length exponent at least
$3/5-o(1)>7/12$.

For precision one may omit fixed thin neighborhoods of the
two limits, using the same full-interval upper bound there.
Reciprocal prime sums converge to $dy/y$ uniformly on
subintervals of this compact positive range, by the prime
number theorem. The omitted mass tends to zero with the
width, uniformly also when the interval shrinks to zero.
Excluding $q=p$ loses one reciprocal prime term. Excluding
$r=p$ or $r=q$ costs at most two per $q$, negligible since
there are at most $X^{3/8}$ choices and
$H/p\gg X^{1/2}$. Consequently
$$
   \frac{T_p}{S_p}
      =(1-x)\int_{5/8-x}^{(1-x)/2}
                    \frac{dy}{y(1-x-y)}+o(1)
      =\log\frac{3/8}{5/8-x}+o(1)
      \le \log(3/2)+o(1).
$$
Now $3T=\sum_p T_p$ and $A\sim H/(\varphi(M)L)$ give
$$
    \boxed{\quad
      \frac{2T}{A}\longrightarrow
      \alpha=\frac23\int_{1/4}^{3/8}
           \log\frac{3/8}{5/8-x}\frac{dx}{x(1-x)}
      \approx0.07118136648 .\quad}                               \tag{8}
$$
The integral is positive and less than one, for example
by the preceding log bound. This proves (4) and the unit
bounds. At $k=2$ the shifts from the reference leading
coefficient are approximately $\pm0.00506679$ in relative
units.

On this support the [integer comparison](THREE_PRIME_REGION.md#1-the-region-and-the-new-weight)
has $J=2$ on the triples and zero on the other two types
for $\delta=0.099$. Thus $\sum fJ=2T=\sum fP$ exactly.
The earlier weight transfer preserves the part detected
by this signed observation. On a pair of these triples
the new grouped correction cannot merge anything either.

## 4. Every fixed level below one

Choose $r\ge3$ with $1/r<1-\theta$, and set
$\sigma=1/(3r)$. The following gives (4) with some
$\alpha=\alpha(\theta,r)>0$. The construction uses the
sign of a permutation of $r$ labels. A cycle groups several
of the original primes into a block. That block will be
represented by a new **actual prime** in a short progression.

### 4.1. The source tuples

Choose positive numbers $x_i^*$ summing to one, each in
$(0.9/r,1-\theta)$, with distinct sums over distinct subsets.
This is possible since the equal vector is interior to the
relative size region and the forbidden equalities lie in a
finite union of proper hyperplanes or are impossible.
Take fixed small positive-length intervals $I_i$ around the
first $r-1$ exponents. For $x_i\in I_i$ set
$x_r=1-\sum_{i<r}x_i$. Take the intervals so small that
all size conditions persist with fixed margins, including
the separation of the possible subset sums in disjoint
intervals. Allow $O(1/L)$ changes of the last exponent.
These choices are independent of $X$.

On the translated unit cell $(t,t+H]$ in class $b'$ modulo
$M$, use as sources all tuples of primes $(p_1,\ldots,p_r)$
with $\lambda(p_i)\in I_i$ for $i<r$ and product in
$(t,t+H/2]$ in the given class. These primes are distinct
and their labels are recoverable from their sizes. The number
of sources is
$$
     (c+o(1))\frac{H}{\varphi(M)L},\qquad
     c=\frac12\int_{\prod_{i<r} I_i}\frac1{x_r}
                                   \prod_{i<r}\frac{dx_i}{x_i}>0.
$$
Count $p_r$ by (7), then use reciprocal prime sums.
In this argument and below, a relative length comparable
to $X^{-1/(3r)}$ at any prime scale at least $X^{0.9/r}$
has length exponent at least $1-1/2.7>7/12$.

### 4.2. Realizing every grouping in the same cell

For each source and each nonempty subset $B$ of the labels,
write $m_B=\prod_{i\in B}p_i$. Set $q_{\{i\}}=p_i$.
For larger blocks independently choose a prime
$$
        m_B<q_B\le(1+\rho)m_B,\qquad
        q_B\equiv m_B\bmod M,\qquad \rho=H/(100rX),
$$
uniformly among the possibilities. By (7) there are
$\asymp\rho m_B/(\varphi(M)L)$ choices. The possible primes
for distinct subsets lie in disjoint exponent ranges. For
each permutation $\pi$ of the labels form the integer
$$
            v_\pi=\prod_{B\ {\rm cycle\ of}\ \pi}q_B .
$$
It is squarefree and in the original class. It remains in
the original interval, since the total upward multiplier
is at most $(1+\rho)^r$ and $t\le3X$.

Form the signed weight on the cell
$$
        f_*(v)=\sum_{\rm sources}\mathbb E
           \sum_{\pi} (-1)^{r-1}\operatorname{sgn}(\pi)
                                      \mathbf1_{v=v_\pi}.       \tag{9}
$$
This is a finite rational average. All permutations for
one source use the same table of primes $q_B$ inside
the expectation.

Fix $d\le X^\theta$. For a fixed table, either no $v_\pi$
is divisible by $d$, or $d$ prescribes a family of disjoint
cycles as **sets** of labels. Indeed the table primes are
distinct and all $v_\pi$ are squarefree. There must be at
least two labels outside these prescribed blocks. If at most
one were outside, the product of the original primes covered
would be at least $X/\max p_i>X^\theta$, and the replacement
primes only increase that product. Right composition by a
transposition on two outside labels preserves the prescribed
cycles and reverses the sign. This works also for $d=1$.
Thus every divisor total in (4) vanishes exactly.

Only the $(r-1)!$ single-cycle permutations per source give
a prime, and their signs in (9) are all positive. This proves
the required prime response before normalization.

### 4.3. Uniform pointwise bound

For a fixed output $v$ and a fixed permutation the prime for
each block is prescribed by its exponent range and the
factorization of $v$. An impossible assignment contributes
zero. A singleton fixes its source prime. For a larger block
with output prime $q$ we need
$$
       q/(1+\rho)\le m_B<q,\qquad m_B\equiv q\bmod M .
$$
The number of possible labeled source tuples inside this
block is $O(\rho q/(\varphi(M)L))$. Indeed fix all but one
of its primes and count the last with (7). It is enough
to consider products of the fixed primes for which that
last interval meets the allowed size range. Its scale is
then at least $X^{0.9/r}$ up to a bounded factor. Summing
the reciprocals of the fixed primes costs $O_r(1)$ over
their fixed positive exponent ranges. For an upper bound
discard the joint source-product restriction after retaining
these individual size restrictions.

For each choice the probability of the indicated output
prime is $O(\varphi(M)L/(\rho q))$, cancelling the counting
bound. Multiply over the disjoint blocks and sum over the
fixed finite set of permutations. This gives
$|f_*(v)|\le C$ uniformly in all the cells for a fixed
$C$ depending on the parameters. Taking a sufficiently
large fixed integer $C$ and $f=f_*/C$ proves (4) with
$\alpha=(r-1)!c/C>0$. No passage from formal prime
labels to integers remains in this construction.

## 5. What this does and does not obstruct

The [finite checks](checks/test_divisor_obstruction.py)
test the permutation sum for three through six labels.
For an actual integer example take $X=10^6$, the start
interval $(X,X+100000]$ and starts $5\bmod 6$, with
offsets $0,2$. The [calculator](checks/divisor_obstruction.py)
uses the cell construction of Section 3, discarding triples
without available semiprimes and rescaling if needed for
finite inputs. It gives the following exact totals.

| Offset | Triples used | Signed prime total | Nonzero divisor totals for $d\le5623$ |
| ---: | ---: | ---: | ---: |
| 0 | 87 | 174 | 0 |
| 2 | 85 | 170 | 0 |

Neither cell needs rescaling. With $16667$ starts in the
cell, the two weights (5) change the reference prime-pair
mass by exactly $\pm29580/16667$.
[Lean](BitstringSieve/DivisorObstruction.lean) checks the
transposition cancellation, the five-term identity, the
exposure inequality and the tensor and positivity algebra.
The prime estimates, the pointwise bound for (9), and the
application to the cells are mathematical arguments outside Lean.

There is an important distinction between matching the
**reference data** in (2) and matching data on the **actual
diagonal** $v_1-h_1=\cdots=v_k-h_k$. For example, on that
diagonal, after fixing $v_2$ there is exactly one possible
$v_1$. Testing a divisor of $v_1$ against an arbitrary
function of $v_2$ can use this fact. The two models here
do not reproduce those data. In particular (6) does not
give an absolute lower bound on errors restricted to the
diagonal. What survives every divisor cutoff below one in
the localized models is a concrete interaction involving
all $k$ members. Estimating such interactions on the
arithmetic diagonal requires additional information.
