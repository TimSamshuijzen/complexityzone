# Two composite Möbius arguments at a fixed gap

The [one-sided replacement](DOMINANT_DIVISOR.md)
removes a prime as the larger argument throughout
the determinant sum. Here is a **simultaneous**
replacement at gap two. It works even where the
smaller divisor is close to the square root and
the larger one is close to the full member.

The [three-prime region](THREE_PRIME_REGION.md)
further changes the integer weight in Section 8 to
exclude selected triples on either side. A
[separate count](FIVE_PRIMES.md) specifies five
prime factors of the two members at a fixed gap.

Fix any $0<\delta<1/10$, for example $0.099$.
Only the following terms are needed with the
new weights.

* Both Möbius arguments $d,e$ are composite.
  Removing the largest prime from either leaves
  a factor **greater than $X^\delta$**.
* Every prime factor of **either whole member**
  is at most $X^{1/2+o(1)}$.
* Each member has at least three prime factors.
  A semiprime Möbius argument has coefficient
  exactly $2$ if both primes are in the allowed
  range, and zero otherwise.

There is **no additional main term** for this
change. A [further transfer](#7-removing-the-two-largest-primes-from-each-member)
requires the product remaining after the largest
**two** primes are removed from each **whole member**
to exceed $X^\delta$. In that version the product
of the two subtractions supplies the full main term.
The [integer version](#8-an-integer-weight-without-logarithms)
has no log weights and gives $2$ on every surviving
three-prime member. It applies at [every fixed even gap](#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).
The [next comparison](INTEGER_MARKS.md) records
the exact small prime factors on each side.
The transformed sums still need signed estimates,
even for this one gap. The analytic
arguments here are outside Lean. The main external
input for the smaller divisor is
[Bombieri–Friedlander–Iwaniec, as stated in Fiorilli, Theorem 1.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6F019883E34D9946AFD27A30A4061440/S0008414X00009342a.pdf/on-a-theorem-of-bombieri-friedlander-and-iwaniec.pdf#page=2).
In that theorem the absolute value is **outside**
the sum over the free factor of the modulus.

## 1. The resulting sum

Retain $X<n\le2X$ for which $n(n+2)$ is squarefree
and has no prime factor through $Y$. Use
$$
 \begin{gathered}
 L=\log X,\quad Y=\exp(\sqrt L),\quad
 J=\lfloor L^{1/4}\rfloor,\quad Z=Y^J,\quad Q=Z^2,\\
 W=Q\sqrt X,\quad D=3X/W,\quad T=X^\delta,\quad U=TW .
 \end{gathered}
$$
In this note $W$ is fixed independently of the two
divisors. Put $M(b)=\mu(b)R(b)$ with $R$ the indicator
of integers free of primes through $Y$, and use
Dirichlet convolution $M_2=M*M$. Write $P_*(m)$ for
the prime indicator times $\log m$ and $\mathfrak S$
for the singular series for $\{0,2\}$. Brackets denote
the sum $[F,G]=\sum_n^* F(n)G(n+2)$ on the retained starts.
Write $\simeq$ for equality up to $O_{\delta,A}(X/L^A)$
for every fixed $A>0$.

For rough $d>D$ define
$$
 \begin{aligned}
   K(d)&=\mu(d)+\sum_{\substack{bc=d\\ b\le T\ \mathrm{or}\ c>W}} M_2(b),\\
   H(m)&=\sum_{\substack{d\mid m\\d>D}} K(d)\log(m/d).
 \end{aligned}                                                    \tag{1}
$$
Then
$$
       \boxed{\ [P_*,P_*]\simeq\mathfrak S X + [H,H]\ }.           \tag{2}
$$
All prime pairs on the scale survive the restrictions.
Thus $[H,H]=o(X)$ is equivalent to the gap-two instance
of [HardyLittlewood](BitstringSieve/Main.lean), by
removing the logs and dyadic summation as in
[the original comparison](ROUGH_INVERSE.md#1-what-is-left-at-gap-two).
There are no rectangle deletions to apply before (1).

For sufficiently large $X$, $T^2<D$ and $W^2>3X$.
So every selected $b$ satisfies $b<c$. This identifies
$K$ with [corrected](BitstringSieve/DominantDivisor.lean)
with the two thresholds rounded down. If $d=p s$
with $p>s$ prime, then $p>W$ or $s\le T$ forces
$K(d)=0$. Indeed the selected list consists of
all $b\mid s$ and their $M_2$ sum is $\mu(s)$.
In particular primes disappear. If $p=P^+(d)\le\sqrt d$
then $p<W$ and $d/p>T$ already. Also $m/d<W$ and
the term with $m/d=1$ has zero log. This proves the
support assertions. On squarefree $d$ the weight
$M_2(b)=(-2)^{\omega(b)}$ makes $K(d)$ even. For a
semiprime with both primes in $(T,W]$ only $b=1$
is selected and $K(d)=2$.

## 2. Why both changes can be made

Split the correction **according to $d$**, with no
overlap. If $d\le U$, $c>W$ implies $b<T$. If
$d>U$, $b\le T$ implies $c>W$. Consequently with
$m=abc$ we have
$$
 \begin{aligned}
   A(m)&=\sum_{\substack{d\mid m\\d\le D}} M(d)\log(m/d),\\
   B(m)&=\sum_{\substack{abc=m\\b\le T,\ D<bc\le U}} M_2(b)\log a,\\
   G(m)&=\sum_{\substack{ab\mid m\\a<m/U,\ ab<m/W}} M_2(b)\log a,\\
   H(m)&=P_*(m)-A(m)+B(m)+G(m).
 \end{aligned}                                                    \tag{3}
$$
The last equality uses squarefreeness and ordinary
Möbius inversion. The two long factors in $B$ are
unweighted except for the log and roughness. In $G$
the modulus $ab$ is short. This is the reason for
placing the transition exactly at $U=TW$.

We prove the following table, valid in both orientations.
Entries are bracket values up to $\simeq$.
$$
\begin{array}{c|cccc}
 & P_* & A & B & G\\ \hline
 P_* & \text{unknown} & \mathfrak S X &0&0\\
 A   & \mathfrak S X & \mathfrak S X &0&0\\
 B   & 0&0&0&0\\
 G   & 0&0&0&0
\end{array}                                                       \tag{4}
$$
Expansion of (3) then gives
$[H,H]\simeq[P_*,P_*]-\mathfrak S X$. In particular
the lower right block has to be proved too. Knowing
only the two separate linear changes would leave an
unknown product of corrections.

## 3. The harmonic sums

Put $V=\prod_{p\le Y}(1-1/p)$. All the following
model estimates are uniform for $X\le x\le 3X$.
The three sums associated to the divisor expressions
in (3) are
$$
\begin{aligned}
 A_0(x)&=\sum_{d\le D}\frac{M(d)}d\log(x/d),\\
 B_0(x)&=\sum_{b\le T}\frac{M_2(b)}b
        \sum_{D/b<c\le U/b}\frac{R(c)}c\log(x/(bc)),\\
 G_0(x)&=\sum_{a<x/U}\frac{R(a)\log a}{a}
         \sum_{b<x/(aW)}\frac{M_2(b)}b.
\end{aligned}
$$
For each fixed $N>0$,
$$
        A_0=V^{-1}+O_N(L^{-N}),\qquad
        B_0,G_0=O_{\delta,N}(L^{-N}).                             \tag{5}
$$
The first follows from
[the signed harmonic calculation](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation).
For the other two use, uniformly for $X^\delta\le t\le3X$,
$$
              \sum_{b\le t}M_2(b)/b\ll_{\delta,N} L^{-N}
$$
also with a strict cutoff. Open $b=b_1 b_2$. The full
box through $3X$ is negligible. On the excluded product
range at least one factor is at least $X^{\delta/2}$.
Choose the first such factor and apply the signed
harmonic bound on its interval with the other one
fixed. This proves the estimate. In $G_0$, the inner
cutoff is greater than $U/W=T$ even at the last
allowed $a$. The extra harmonic log costs $O(L^2)$.

In $B_0$ the lower limit $D/b$ exceeds $X^{0.39}$
for large $X$ since $\delta<0.1$. The sum on $c$
equals
$$
               V\int_D^U \log(x/t)\,\frac{dt}t+O_N(L^{-N}),
$$
independently of $b$ up to the error. Indeed expand
$R(c)$ with the short small-prime sum from
[the one-scale comparison](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
For each marker through $Z$ sum its multiples by an
integral with error $O(Lb/D)$. The exceptional harmonic
mass is at most $O(L)(\sum_{p\le Y}1/p)^J/J!$ before
log weights. The corresponding model truncation saves
every log power as well. This gives (5) after summing
over $b$. The arithmetic coefficient $M_2$ on the
short factor is essential here. Replacing it by a
single unit term would give a large model.

## 4. Counting the ordinary pairs

For $F,F'$ drawn from $A,B,G$ we claim
$$
        [F,F']\simeq\mathfrak S V^2
               \int_X^{2X} F_0(x)F'_0(x+2)\,dx .                  \tag{6}
$$
As in [the sieve estimates](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
drop squarefreeness at negligible cost, keep every
selected divisor rough, and expand the rough-start
test through markers $z\le Z$. In $G$ keep $a,b$
rough explicitly. In $B$ keep $b,c$ rough. All
coefficients including representation counts are
bounded by fixed divisor powers times log powers.

With no $B$, the two moduli are at most $D$, since
$ab<m/W\le D$ in $G$. Ordinary progression counting
suffices, with total rounding cost
$O(D^2 Z L^{O(1)})$ and $D^2 Z=9X/Z^3$.
For given $a,b$ the conditions in $G$ are just
lower bounds on the member, allowed in the count.

With at least one $B$, orient it first and fix the
other modulus $e\le U$, with its factorization and
its interval restrictions. Apply the
[inverse rectangle estimate](DOMINANT_DIVISOR.md#31-a-rectangle-estimate)
to $m=abc$, with $b\le T$ fixed, $D/b<c\le U/b$.
The modulus for the inverse sum is $ez$ and the
class is a unit modulo $e$. Keep $(bc,ez)=1$,
expand the roughness of $c$ by a second short
marker, then restore it in the model as in
[the application of that estimate](DOMINANT_DIVISOR.md#32-applying-the-estimate).
The error per $e,b$ and marker choice is bounded
up to divisor and log powers by
$$
                   \sqrt e\,\big(Z+U/(be)\big).
$$
The varying endpoints for $G$ on the other side
cause no additional rounding loss. They only cut
the interval of starts. One may first freeze those
endpoints by cutting the **start** interval into
$O(L^j)$ pieces as detailed below.

Summing over the other factorizations, both sets
of markers and all interval subdivisions gives
$$
      X^{o(1)}\left(T U^{3/2}+U^{3/2}\right)=o(X/L^N)
                                                                   \tag{7}
$$
for every fixed $N$, since
$\delta+3(1/2+\delta)/2<1$. The second term uses
$\sum_{b\le T}\tau(b)^{O(1)}/b\ll L^{O(1)}$.
Thus the same strict restriction $\delta<1/10$
also occurs without a prime position.

Here are details about the endpoints in $G$ for
the inverse count. On each start interval of length
at most $X/L^j$, freeze $m/U,m/W$ at the left endpoint.
A change requires a divisor of $m$ in a boundary
interval of length $O(X/(P L^j))$ at size $\asymp X/P$
for $P=U$ or $W$. Counting its multiples there and
summing over the pieces costs
$$
         \ll X/L^j + X/P + P + L^j
$$
starts per test. Cauchy with divisor moments suffices
on taking $j$ large. In the model the same error
is negligible by harmonic divisor moments and
Cauchy on the boundary intervals, since their
unweighted harmonic masses are $O(L^{-j}+P/X)$.
For the inverse rectangles inside these pieces take
a still finer relative mesh $L^{-j'}$ in $c$.
The omitted strips at the endpoints of the start
pieces have total length $O(XL^{j-j'}+L^j)$.
This leaves the saving in (7) unchanged.

In both counts the main term has the product of
the two reciprocal divisor densities. Remove any
shared-prime restriction between the two rough
positions at cost $O(X L^{O(1)}\sum_{p>Y}p^{-2})$.
The marker density is $\mathfrak S V^2(1+O(1/Y))$
up to errors saving every log power. This proves
(6) and all nine ordinary entries of (4).

## 5. Counting the mixed pairs

For $F=A,B,G$ and $h=\pm2$, take the prime at
$m+h$, the other member at $m$. Let $I$ be the
corresponding interval of length $X$ for $m$.
We need
$$
     \sum_{m\in I}^{*} F(m)P_*(m+h)
          \simeq \mathfrak S V\int_I F_0(x)\,dx .                \tag{8}
$$
This handles both orientations and finishes (4).

### 5.1. The short moduli

For $A,G$ use [Bombieri–Vinogradov with endpoints](https://kskedlaya.org/18.785/bombieri.pdf)
as in [the one-scale comparison](ROUGH_INVERSE.md#23-the-known-part-of-the-partition).
Only odd primes are needed to sift $m$, since $m+h$
is an odd prime. Keep the selected factors rough.
The modulus is at most $DZ=3\sqrt X/Z$. For fixed
$a,b$ the extra tests in $G$ are interval tests on
$m$. Multiplicities are divisor bounded and the
weights cost log powers. The prime class is $h$
and is a unit. The density of the odd markers is
$$
      \prod_{2<p\le Y}(1-1/(p-1))
           =\mathfrak S V(1+O(1/Y)).
$$
The rough divisor contributes $1/\varphi(d)$
with $d$ the selected divisor in $A$ or $ab$ in
$G$. Replace this by $1/d$ with negligible error
since $d/\varphi(d)=1+O(L/Y)$ for rough $d\le3X$.
This gives (8) for these two entries.

### 5.2. The free factor of the longer modulus

For $B$ we use the following form of
[Bombieri–Friedlander–Iwaniec](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6F019883E34D9946AFD27A30A4061440/S0008414X00009342a.pdf/on-a-theorem-of-bombieri-friedlander-and-iwaniec.pdf#page=2).
For fixed $h=\pm2$, $t\asymp X$, $\lambda<1/10$,
$S<t^\lambda$ and $N>0$,
$$
 \sum_{\substack{s\le S\\s\ {\rm odd}}}
 \left|\sum_{\substack{q\le H'\\q\ {\rm odd}}}
    \left(\psi(t;sq,h)-\Lambda(h)-\frac{t}{\varphi(sq)}\right)
 \right| \ll_{\lambda,N} X/L^N                                  \tag{9}
$$
provided $S H'<t/(\log t)^{C(N)}$. Use zero for
$\Lambda(h)$ at a negative argument. The constant
term drops out on subtracting two endpoints.
Here $\psi$ counts with von Mangoldt weights.

We must arrange the sieve so that the $q$-sum
has no arithmetic weights at all. Drop squarefreeness
as before. Keep $b$ rough. Since $m$ is odd, expand
the roughness of $c$ and $a$ separately by odd markers
$u\mid c$, $v\mid a$ through $Z$, with coefficients
$\mu(u),\mu(v)$ and at most $J$ primes each. This
uses the same exceptional set of starts as before.
Put
$$
       s=buv,\qquad c=u q,\qquad
       \frac D{bu}<q\le\frac U{bu},\qquad q\ {\rm odd}.
$$
The exact condition on $m+h$ is the class $h\bmod sq$,
even when $u,v$ share a prime or $q$ shares a prime
with $s$. Indeed $sq=b c v$, and for each multiple
$m$ the remaining factor is $a=m/(bc)$. The log is
$\log(m/(buq))$. Thus before log weights the inner
sum is a difference of two prefixes as in (9).

We spell out the uniformity needed here. Choose
$\delta<\lambda<1/10$ and take $S=TZ^2$. All prefixes
have length at most $2U$ and $2SU=X^{1/2+2\delta+o(1)}$.
Both size conditions hold with fixed power margins.
The two prefix limits depend on $bu$. Replace them
by grid points of relative spacing $L^{-j}$ with
$j$ sufficiently large. There are $O(L^{j+1})$ such
points. Either changed interval at scale $H_0$ contains
$O(1+H_0 L^{-j})$ integers and $H_0\ge D/(TZ)>X^{0.38}$.
For fixed $s,q$ the absolute count and main term on
our prime interval are bounded by $XL^{O(1)}/(sq)$,
since $sq<X^{0.8}$ here. Summing the changed intervals
over all $b,u,v$ with their coefficients costs
$O(X L^{O(1)}(L^{-j}+X^{-0.38}))$ by harmonic sums.
The exponent in this log power is independent of $j$.

For a fixed grid choice the multiplicity at $s$,
including $|M_2(b)|$, is $\ll\tau(s)^{O(1)}$.
Cauchy inserts this weight in (9) by using the
trivial bound $XL^{O(1)}/s$ for the inner discrepancy
on a prefix, and then choosing the saving in (9)
sufficiently large. The factor
$\log(m/(buq))=\log m-\log(bu)-\log q$ is allowed
by partial summation in the common prime endpoint
and the free prefix length. At each integration point
apply (9) before integrating. The $O(L^{j+1})$ grid
choices and all log costs are absorbed. Prime powers
of exponent at least two contribute only $X^{1/2+o(1)}$
in the original sum, since each $m$ has at most a
fixed divisor power of representations. These arguments
justify (9) for the actual mixed sum, without moving
an absolute value inside its free sum.

### 5.3. Restoring the model in the right order

In the resulting integral the density for fixed
$b,c,v$ is $1/\varphi(bcv)$, independent of which
marker $u\mid c$ was used. Sum the $u$-markers
**first** to recover $R(c)$ for odd $c$. The
exceptional harmonic mass saves all log powers as
in Section 3, since $bcv/\varphi(bcv)\ll L^{O(1)}$.
Now $(bc,v)=1$ and the $v$-sum gives
$\mathfrak S V$ up to negligible error, by the
odd-prime product in Section 5.1. The remaining
$1/\varphi(bc)$ can be replaced by $1/(bc)$ by
roughness. This proves (8) for $B$. Trying to
separate $v$ before restoring $c$ would ignore
common primes. Equations (5)–(8) prove (4) and (2).

## 6. An expansion with only short Möbius arguments

One can also avoid evaluating $\mu$ on any long
product, including the values used to define $K$.
For the following calculation work in Dirichlet
convolution truncated through $3X$. Write $1$ for
the convolution unit and juxtaposition for convolution.
Set
$$
     r=R_{\le W},\quad l=R_{>W},\quad u=M_{\le T},\quad
     b=(M_2)_{\le T},\quad v=u r-1 .
$$
Subscripts restrict the integer argument. Since
$W^2>3X$ we have $l^2=0$. Since $M(r+l)=1$, the
inverse of $r$ in this ring is
$$
                  g=M+M^2 l.
$$
Thus the coefficient in (1) is exactly $g+b r$ on
the target range. The last term uses only $r$ since
the pairs with the free factor above $W$ have already
been included in $M^2 l$. In particular the overlap
of the two tests has not been added twice.

Let $j_0=\lfloor1/\delta\rfloor$. We have
$v(n)=0$ for $n\le T$ and $n>TW$, so
$v^{j_0+1}=0$ for sufficiently large $X$.
Expanding $g=u(1+v)^{-1}$ and grouping the
constant and linear terms gives
$$
        g+b r=2u-(u^2-b)r+
                    u\sum_{j=2}^{j_0}(-1)^j v^j .              \tag{10}
$$
This is also the identity checked in
[short_expansion](BitstringSieve/DominantDivisor.lean)
with $n=j_0-1$. The checks there are identities in
an arbitrary commutative ring under the given
relations. The interpretation of the quotient and
the support restrictions are mathematical arguments
here.

On $d>D$ the term $2u$ vanishes. The other terms
have a useful explicit form on retained starts.

* In the subtraction take $d=i_1 i_2 c$ with
  $i_1,i_2\le T$, $i_1 i_2>T$ and $c\le W$.
  The weight is $-\mu(i_1)\mu(i_2)$. In particular
  $c>D/T^2>T$. The condition on $i_1i_2$ follows
  from $b=(u^2)_{\le T}$.
* For $j=2,\ldots,j_0$, take ordered products
  $d=i_0\prod_{\nu=1}^j(i_\nu c_\nu)$ with
  $i_0,\ldots,i_j\le T$, $c_\nu\le W$ and
  $i_\nu c_\nu>T$. The weight is
  $(-1)^j\prod_{\nu=0}^j\mu(i_\nu)$.

All $c$ variables carry coefficient one. Roughness
is automatic since these are factors of retained
members. In each term there are at least two
disjoint groups of factors with product above $T$
on **each** side. For $\delta=0.099$, $j_0=10$.
The subtraction must be kept, including when a
short factor occurs as part of a longer group.
The [direct check](checks/test_dominant_divisor.py)
compares the expansion with (1) on an integer range
including nonsquarefree inputs, using $R$ identically
one for that check.

## 7. Removing the two largest primes from each member

There is a further transfer in which each **whole
member** $m$ must satisfy
$$
      P_1(m)\le W,\qquad
      \frac{m}{P_1(m)P_2(m)}>T,                                  \tag{11}
$$
where $P_1,P_2$ are the largest and second largest
primes, using $1$ for an absent prime. Thus for
three prime factors each must be greater than $T$.
The new target includes the main term. Put
$$
 \begin{aligned}
    f(s)&=-\tfrac12 M_2(s)\log s,\\
    F(m)&=\sum_{\substack{sxy=m,\ s\le T\\x,y\le W}} f(s),\\
    C(m)&=H(m)-F(m).
 \end{aligned}
$$
The pair $(x,y)$ is ordered. Then $C$ vanishes
outside (11) on the sample and
$$
                 \boxed{\ [C,C]\simeq[P_*,P_*]\ }.              \tag{12}
$$
This gives a second choice of problem, the asymptotic
$[C,C]\sim\mathfrak S X$. Unlike (2), its right hand
side has no separate singular-series term.

### 7.1. Exact support

In (10) with the outer factor $a=m/d$, take the
$j=2$ term and retain just
$s=a i_0 i_1 i_2\le T$. For given $s,c_1,c_2$ we
automatically have $c_1,c_2\ge X/(TW)>T$ and
$d\ge X/T>D$. The coefficient is
$$
     \sum_{a i_0 i_1 i_2=s}\log a\ \mu(i_0)\mu(i_1)\mu(i_2)
                   =-\tfrac12 M_2(s)\log s .
$$
For squarefree rough $s$ this follows by assigning
each prime contributing its log to $a$. Each other
prime gives $1-1-1-1=-2$. The unit gives zero.
Thus this part of the expansion is precisely $F$.

If a prime exceeds $W$ then both $H$ and $F$ are
zero. Otherwise suppose $m=p q s_0$ with $p,q$
the two largest primes and $s_0\le T$. A prime
member is already excluded by $P_1\le W$. Now
$p,q\ge X/(WT)>T$. Every divisor of $m$ exceeding
$T$ contains $p$ or $q$. The subtraction in (10)
is impossible since $i_1i_2\mid s_0$. Each group
$i_\nu c_\nu>T$ needs one of $p,q$, leaving only
$j=2$. In that case $p,q$ are in the two different
$c_\nu$ and $a i_0 i_1 i_2\mid s_0$. Hence $H=F$
pointwise on this entire set, proving (11).
This is a cancellation after combining terms.
It would not justify dropping the corresponding
starts from $[H,H]$ without changing the others.

### 7.2. The model of the removed term

The free factors in $F$ give the harmonic model
$$
     F_0(z)=\sum_{s\le T}\frac{f(s)}s
               \sum_{z/(sW)\le x\le W}\frac{R(x)}x
             =-V^{-1}+O_{\delta,N}(L^{-N})                       \tag{13}
$$
for $X\le z\le3X$ and any $N$. To check the sign,
the inner sum is $V\log(W^2 s/z)$ with errors
saving every log power, by the argument for $B_0$
in Section 3. Its lower limit is at least $X/(TW)$.
For $j=1,2$ we need
$$
 \sum_{s\le T}\frac{M_2(s)}s(\log s)^j
      =\begin{cases}0&j=1,\\2V^{-2}&j=2\end{cases}
                       \quad+O_{\delta,N}(L^{-N}).
$$
Open the two factors and extend to a box as in
Section 3. Partial summation permits any fixed log
power on a large interval in the discarded range.
In the full box every monomial with a zero exponent
on one variable gives negligible total by the first
signed harmonic estimate. Only $2\log s_1\log s_2$
survives. Each single log sum is $-V^{-1}$ up to
negligible error by the second estimate. This proves
(13), including the factor $-1/2$.

### 7.3. All the products required for the transfer

Equations (6) and (8) extend to $F$ in either
position. Here are the details of the extra cutoff.
Use $s$ in place of $b$, $x$ in place of $c$ and
$y$ in place of $a$ in the proofs for $B$. The
selected divisor now satisfies
$$
                        m/W\le sx\le sW\le U .
$$
Freeze the lower bound in pieces of the start
interval as in Section 4 with $P=W$. The same
divisor count and harmonic bounds apply, since a
changing divisor is $sx\asymp X/W$ and its
multiplicity is divisor bounded. For the mixed
estimate the prime weight costs at most an extra
log. The grid for (9) now has lower endpoint
$m_{\rm frozen}/(sWu)$ and upper endpoint $W/u$
after inserting marker $u\mid x$. Both are above
$X^{0.38}$ for large $X$, and the length and modulus
bounds are unchanged. Apply (9) on the frozen
intervals. There are only log powers of endpoints.
In the ordinary estimates all free-factor tops
are bounded by $U/s$, and all the opposite moduli
by $U$. Thus (7) covers the pairs involving both
$B$ and $F$ and the pair $F,F$ as well. This
justifies the two model formulas without any
distribution estimate for a product of two primes.

By (5), (6), (8) and (13), in either orientation,
$$
     [F,P_*]\simeq[F,A]\simeq-\mathfrak S X,\quad
     [F,B]\simeq[F,G]\simeq0,\quad [F,F]\simeq\mathfrak S X .
$$
Consequently $[F,H]\simeq[H,F]\simeq0$ by (3),
so $[C,C]\simeq[H,H]+\mathfrak S X$. This proves
(12). The main term comes from the **product** of
the two subtractions. Discarding that product would
give the wrong target.

## 8. An integer weight without logarithms

One can obtain (11) and the transfer with an even
simpler count, using an exact complementary cutoff.
On the retained sample define
$$
 \begin{aligned}
    D_0(m)&=\sum_{\substack{a\mid m\\a<m/W}}\mu(a),\\
    E_0(m)&=\frac12\sum_{\substack{sxy=m,\ s\le T\\x,y\le W}} M_2(s),\\
    I(m)&=P(m)-D_0(m)+E_0(m),
 \end{aligned}                                                    \tag{14}
$$
where $P$ is the **unweighted** prime indicator.
Again the two free variables are ordered. Then
$$
                 \boxed{\ [I,I]\simeq [P,P]\ }.                    \tag{15}
$$
In particular the whole remaining estimate is
$$
                    [I,I]\sim \mathfrak S X/L^2 .
$$
No prime indicator is needed to evaluate $I$.
Set it to zero outside (11), and use $E_0-D_0$
inside (11). The signs can be substantial even on
products of a bounded number of primes.

### 8.1. Proof of the transfer

Apply (6) and (8) to the expressions in (14) with
both logs omitted. For $D_0$ the divisor is below
$m/W\le D$. This moving endpoint is allowed by
the short-modulus arguments and by Section 4 with
$P=W$ there. For $E_0$ use Section 7.3 with
$f(s)=M_2(s)/2$. The divisor bounds are unchanged.
All mixed estimates hold with an arbitrary endpoint
of the start interval as shown in Sections 4–5.
Thus the prime weight can also be removed by partial
summation with $1/\log(m+h)$.

The harmonic model of $D_0$ is negligible by the
first signed harmonic estimate. That of $E_0$ is
$$
        \frac V2\sum_{s\le T}\frac{M_2(s)}s\log(W^2 s/m)
                    +O_{\delta,N}(L^{-N}) .
$$
Both the constant and first log moment of $M_2$
are negligible by Sections 3 and 7.2. The second
moment no longer occurs. Therefore every product
in the expansion of $[I,I]$ except $[P,P]$ is
negligible, proving (15) directly. This reasoning
does not discard a varying log factor inside a
signed asymptotic.

### 8.2. Direct proof of support

If $p=P_1(m)>W$, then $p>m/W$, all divisors of
$m/p$ are below $m/W$ and no divisor containing
$p$ is. Thus $D_0(m)=P(m)$ and $E_0(m)=0$.
Otherwise suppose $m=p q t$ with $p,q$ the largest
primes and $t\le T$. We have $p,q\ge X/(WT)>T$,
$t<m/W$ and $pq>W$. In $D_0$ the divisors of $t$
give $\mathbf1_{t=1}$ and the terms using both
large primes are absent. The other terms give
$$
  D_0(m)=\mathbf1_{t=1}-
        \sum_{u\mid t}\mu(t/u)
           \big(\mathbf1_{pu>W}+\mathbf1_{qu>W}\big).
$$
For example $q(t/u)<m/W$ exactly when $pu>W$.
In $E_0$ there is exactly one large prime per free
factor. The two orientations remove the half, so
$$
  E_0(m)=\sum_{suv=t} M_2(s)
                   \mathbf1_{pu\le W}\mathbf1_{qv\le W}.
$$
Expand the two tests. The unrestricted term gives
$\mathbf1_{t=1}$ by convolution. Each failure gives
the corresponding subtraction in $D_0$ since
$\sum_{s\mid k}M_2(s)=\mu(k)$ for rough $k$.
The two tests cannot both fail since $pquv\le m<W^2$.
Hence $I=0$ outside (11).

### 8.3. Weights on products of a few primes

For a squarefree composite with $k$ primes let
$N_+(m)$ count the divisors $a<m/W$ with $\mu(a)=1$.
The unit term $s=1$ of $E_0$ counts half of the
divisors in $[m/W,W]$. Complementation pairs the
two tails, so this half equals $2^{k-1}$ minus
the total number of divisors below $m/W$. Therefore
$$
 I(m)=2^{k-1}-2N_+(m)+
    \frac12\sum_{\substack{1<s\le T,\ sxy=m\\x,y\le W}}M_2(s).
                                                                    \tag{16}
$$
Every term after grouping by $s>1$ is even since
$M_2(s)$ is even and $x=y$ is impossible on this
sample. In particular $I$ is always an even integer.
When all prime factors exceed $T$, the last sum
is empty.

* For any three primes satisfying (11), only the
  unit is counted by $N_+$, because the complementary
  single prime is at most $W$. Thus $I=2$.
* For four primes above $T$, all at most $W$,
  $I$ is twice the number of unordered complementary
  pairs of two-prime divisors both in $[m/W,W]$.
  Indeed each of the other pairs supplies exactly
  one small even divisor besides the unit.
* For five primes with exponents in $(0.19,0.21)$
  the ten two-prime divisors and the unit are all
  the small even divisors. Thus $I=16-22=-6$.

The [tests](checks/test_dominant_divisor.py) check
the integer formula and also compare the coefficients
of each prime log with $H-F$ when $d>D$ is changed
to $d\ge m/W$ in (1). Formula (15) only needs the
direct proof above.

### 8.4. Fixed even gaps and an absolute estimate across the short factors

The proof of (15) works for every fixed positive
even gap $h$. Write $[\, ,\,]_h$ for brackets with
the members $n,n+h$ and use the squarefree rough
condition on their product. In fact one can
independently choose $\delta_1,\delta_2$ in
$(0,1/10)$ on the two sides. With $W$ as above,
$$
            [I_{\delta_1},I_{\delta_2}]_h\simeq[P,P]_h .          \tag{17}
$$
The implied constant can depend on the gap and
the two exponents. Here is why the changes in the
progression argument are harmless.

* For ordinary pairs the class at the opposite
  rough modulus is a unit since $Y>h$ eventually.
  At the marker the class can be arbitrary. The
  rectangle argument was given for exactly this
  situation. Use $\max(\delta_1,\delta_2)$ for (7).
  The marker density is now $\mathfrak S_h V^2$
  up to negligible error, where $\mathfrak S_h$
  denotes the singular series for $\{0,h\}$.
* When one position is prime, the other member
  is automatically coprime to $h$ for large $X$.
  Restrict the free factor $q$ of (9) by $(q,h)=1$
  and use markers supported on primes not dividing
  $h$. Then $(s,h)=1$ in (9) as well. These are
  exactly the restrictions in the cited theorem
  for the two fixed residues $\pm h$. When restoring
  the model, $c=u q$ is coprime to $h$ already.
  The extra primes to exclude from $c$ are handled
  by the $u$-markers. After this restoration the
  remaining marker density is
  $$
           \prod_{\substack{p\le Y\\p\nmid h}}(1-1/(p-1))
                 =\mathfrak S_h V(1+O_h(1/Y)).
  $$
  This follows by comparing each Euler factor,
  including the primes dividing $h$. The factors
  for primes above $Y$ differ from one by $O(p^{-2})$.

There is also a result before summing the short
factor in (14). Fix $\eta,\delta<1/10$, both positive,
and for each rough $s\le X^\eta$ put
$$
          U_s(m)=\#\{(x,y):sxy=m,\ x,y\le W\}.
$$
For any $N>0$,
$$
 \sum_{\substack{s\le X^\eta\\R(s)=1}}
 \left|[U_s,I_\delta]_h-
  \frac{\mathfrak S_h V^2}{s}\int_X^{2X}
          \frac{\log(W^2s/z)}{\log(z+h)}\,dz\right|
       \ll_{h,\delta,\eta,N} X/L^N .                              \tag{18}
$$
Indeed give each $s$ an arbitrary coefficient of
modulus at most one. For the resulting sum of
$U_s$ the ordinary models against $D_0,E_0$ vanish
to the required precision by Section 8.1. The
mixed model against $P$ has the displayed density
by Sections 5 and 7.3, using the rough harmonic
sum on $x$ and partial summation to remove the
prime log. All bounds are uniform in the chosen
coefficients. Choose their signs to give (18).
One can interchange the two members by changing
the interval and the sign of the shift.

In particular (18) evaluates a family of sums
of the signed composite weight on the **actual**
arithmetic sample. It cannot be applied with an
arbitrary sign on each individual $x$ or $y$.
The free prefix in (9) would then be lost.

## 9. What remains

In (2) the support conditions apply to **each member of
the same start**. In the notation $ad=m$, $ye=m+2$,
one now seeks cancellation of
$$
      \sum_{\substack{X<ad\le2X,\ ye-ad=2\\d,e>D}}^*
                    K(d)K(e)\log a\log y=o(X).
$$
A term with just two prime factors in each of $d,e$
has positive coefficient $4$ if it survives. Higher
factor counts can contribute either sign. For example
with three primes all above $T$ and product at most
$U$, the correction is $1$ and $K=0$. With exactly
one prime at most $T$ and two above it in the same
product range, the correction is $1-2$ and $K=-2$.
There is no estimate here for the net balance.
The choice of $\delta$ is fixed independently of
$X$, and the endpoint $1/10$ is excluded.

The [Lean checks](BitstringSieve/DominantDivisor.lean)
include the prime cancellation, the transition,
the error exponents, the series identity and the
two-position expansions. For the integer version
they check the double-failure exclusion and the
counting algebra. The [finite tests](checks/test_dominant_divisor.py)
compare the selected divisors on the two sides of
$TW$, the coefficients of each cofactor log, the
semiprime rule and the progression with both markers.
They also compare the coefficients of individual
prime logs in Section 7.1 on squarefree inputs.
They do not verify the analytic estimates.
