# Same-parity factorizations at distance two

The unconditional lower bound $\liminf(C_{22}+C_{33})>0$ remains
open. The estimates here keep the **actual shift two** and both
cutoffs in [the previous criterion](OVERLAPPING_PRODUCTS.md#7-a-test-on-two-short-factorizations-with-unit-weights).

* The unconditional lower bound for all four counts together
  increases from $4.0065$ to **$4.1375$**. The mixed upper bound
  decreases from $5.69$ to **$5.6512$**.
* [A restricted count](#2-one-prime-on-the-left-and-three-on-the-right)
  exceeds **$0.0548$**. On this set the right integer has three
  prime factors. The left integer has two, three or four, with
  one uniquely specified prime. Its odd part counts only $C_{33}$.
  A uniform gap from complete even parity on this set would suffice.
* [Quadratic characters](#3-a-shifted-character-estimate) give
  separate inequalities for $C_{33}$ and $C_{22}$. A sufficient
  condition for $C_{33}>0.0085$ in the limit is stated only
  in terms of **individual primes**, in a band bounded away from
  both endpoints. No zero hypothesis is needed to derive the
  inequalities.
* [Under a sequence of exceptional real zeros](#6-what-exceptional-zeros-would-give)
  of unbounded quality, on associated scales we obtain
  $C_{22}>2.2417$ and $C_{33}>0.02185$ with strict limiting margins.
  This hypothesis is unproved and conflicts with Dirichlet GRH.
  The conclusion under that hypothesis is along those scales.
  It does not assert a global positive liminf.

## 1. Stronger unconditional bounds in both directions

Use $L=\log X$, $S=2C_2$, $\mathcal N=SX/L^2$, $n=m-2$,
$\sqrt X\le m\le X$. Divide every pair count by $\mathcal N$.
Write $C_{ij}$ for the count where $n$ has exactly $i$ primes
above $X^{3/20}$ and $m$ exactly $j$ primes above $X^{1/6}$.
There are no other factors, and both numbers are squarefree.
Let $C_*=\sum_{i,j=2,3}C_{ij}$, and write $h_k(s)$ for the
[ordered product mass](ROUGH_CHANGES.md#3-which-products-must-be-subtracted)
at threshold $X^{1/s}$. We can omit $m<X/L^{20}$ and repeated
prime factors of the rough numbers throughout at cost $o(1)$.
A fixed power of the logarithm in a weight is harmless for these
two omissions.

We obtain the simultaneous inequalities
$$
 \begin{aligned}
 \liminf C_* &>4.1375, &
 \limsup(C_{23}+C_{32}) &<5.6512,\\
 \liminf(C_{22}+C_{32}) &>1.7200, &
 \liminf(C_{22}+C_{23}) &>1.1970 .
 \end{aligned}                                                    \tag{1}
$$
In particular, if $C_{22}+C_{33}$ vanishes on a subsequence,
both orientations of the mixed products must occur with
positive lower bounds there. Reaching the sufficient threshold
$5.9252$ by this method requires $\liminf(C_{22}+C_{33})>0.274$.
Merely proving positivity would be a first step.

### Retain the level of each balanced semiprime

Fix the full factorization on one side, with smallest exponent
$u$. We sieve the other side through $X^y$ where $y=3/20$ or
$1/6$. The version with $y=1/6$ reverses the residue from $2$
to $-2$. We use the [two placements for a factored sequence](OVERLAPPING_PRODUCTS.md#sieve-the-other-way).
For $u\le1/3$ the first-prime subtraction from the eighth root
gives the lower constant
$$
 L_y=4\log\frac{3(1-y)}{7y}-\frac{256}{7\cdot16\cdot3\cdot56}.
$$
Indeed, the eighth-root starting constant is $4\log 3$ and
the main loss is $4\log(7y/(1-y))$. The extra integral on
$[1/8,1/7]$ is unchanged from the
[previous calculation](OVERLAPPING_PRODUCTS.md#unconditional-lower-count).
The first-prime level $(1+a)/2$ is available through $a=1/6$.

For $1/3<u\le1/2$ integrate the lower function with
$v=\min(3/5,1-u)$ instead of dropping directly to $1/2$ at
$u=2/5$. This is allowed by $v\le(2+3u)/5$ and $v+u\le1$.
In particular $2<v/y\le4$. Put
$$
 I_y=\int_{1/3}^{1/2}\frac{2\log(v/y-1)}{v}\frac{du}{u(1-u)} .
$$
For a family of fixed lists of mass $h$ including all semiprimes
on its side and possibly also triples, the total with rough
neighbor is at least $(h-\log 2)L_y+I_y-o(1)$. The values of
$I_y$ exceed $2.49448$ and $2.13814$, respectively. Take right
sums on a mesh of width $1/60000$, since both the reciprocal
density and the lower factor decrease with $u$.

### Subtract prime and long neighbors

For a fixed list of at least three primes there is always a
prime slot through $1/3$. Thus the upper constant for sifting
its neighbor can be taken to be
$$
 U_{3/20}=3.824102-0.00615-0.00551=3.812442,\qquad
 U_{1/6}=3.51162 .
$$
These are the [third subtraction and its restricted version](OVERLAPPING_PRODUCTS.md#6-a-third-buchstab-subtraction)
with the whole list on the factored side, using the smallest
prime as convolution variable. They apply also with a prime
on the fixed side by the prime decomposition in the original
argument. For tails we only need the simpler level $3/5$
without subtractions, giving $3.825$ and $3.546$ respectively.
In the direction where a prime slot can be below the sieve
cutoff, omitted principal terms with common prime factors cost
$o(1)$ by the [box argument](ACTIVE_PAIRS.md#distribution-on-the-marked-products).

In the original direction take $h=h_2(6)+h_3(6)>2.29311$
or $h=h_2(6)>1.6094$. For both choices subtract the whole
prime-start upper bound and the entire tail. This gives
$$
       (h-\log2)L_{3/20}+I_{3/20}-3.51162-3.546(0.14159)
$$
as lower bound in the limit. The two values exceed $4.13762$
and $1.72029$. For the reverse direction keep the semiprime
$n$ of mass $h_2(20/3)>1.73459$. The lower bound is
$$
 (1.73459-\log2)L_{1/6}+I_{1/6}-3.812442-3.825(0.07565)>1.19707.
$$
Here the tails are bounded by the sums of $h_k(s)$ for $k\ge4$
at $s=20/3$ and $s=6$. Finally fix just the three-prime member
in each orientation and drop the exact two-prime test at its
neighbor. The resulting upper bound is
$0.6838\,U_{3/20}+0.8669\,U_{1/6}<5.6512$. This proves (1).

## 2. One prime on the left and three on the right

Require $m$ to be an exact triple as before. Write $n=pR$,
where $p$ is prime,
$$
 a=\log p/L\in(3/20,1/5),\qquad
     P^-(R)> X^{b(a)},\qquad b(a)=\frac{1-a}{4}.
$$
Here $P^-$ denotes the least prime factor. Call the normalized
count $J_X$. Since $b(a)>1/5$, the prime $p$ is unique.
Four primes in $R$ would make $pR>X$ and $R=1$ is too small.
Thus $R$ has one, two or three primes. This cutoff removes
the entire five-factor error, with the original lower
restrictions on every prime still satisfied.

We have
$$
                        \liminf J_X>0.0548 .                    \tag{2}
$$
This takes some care because the cutoff on $R$ lies **above**
$p$. All exclusions apply to $R$ after removing $p$.

First sieve $R$ through $X^{1/5}$ with lower weights at
residual level $3/5-a$. Prefix the prescribed $p$ to the
decreasing lower Rosser list. Before reordering, the new list
satisfies the odd-index cubic tests, since $3a<3/5$ and the
other tested indices came from the even-index tests. The
cubic tests alone need not survive sorting. To use the
upper-support placement here, there is a further check.

If the top two residual exponents $c,d$ both exceeded $a$,
the lower test would give $a+c+3d\le3/5$, impossible since
$5a>3/4$. Thus at most one residual slot exceeds $a$.
It can only swap into first place, where $3c\le3/5$.
All the later cubic tests are unchanged. This verifies
the upper support needed for [Pascadi, Proposition 5.2](https://arxiv.org/pdf/2505.00653#page=24).
For strict margins first truncate $a$ below $1/5$ by a
fixed amount and start the residual sieve at $1/5-\delta$
with total level $3/5-2\delta$. One can shrink the placement
margin further within this gap. Then let $\delta$ decrease to
zero. In the small interval of losses just below $1/5$ the
next argument uses level $(1+c)/2$ on the same compact range
of $a$. Finally restore the omitted $a$ interval by positivity.

Subtract the losses at the least prime of $R$ with exponent
$c\in[1/5,b(a)]$. Now the two prescribed primes are in
decreasing order $c,a$ and subsequent sieve slots are through
$c$, possibly above $a$. At total level $v=(1+c)/2$ the
whole upper list satisfies the square tests before sorting
since $2c\le v,\ c+2a\le v$. Sorting preserves these tests
by $\max(2t,t+2s)\le s+2t$ for $s\le t$. Its largest exponent
is $c\le0.2125$, so the [well-factorable placement](https://arxiv.org/pdf/2505.00653#page=28)
applies. The residual parameter $(v-a-c)/c$ lies in $[1,3]$,
with room above one on the truncated range. Use the same
[separation into labelled prime intervals](JOINT_COUNTS.md#from-placement-to-a-signed-prime-estimate)
as before, using the least of the three primes of $m$ for
the convolution. In all applications the fixed primes
are omitted from the residual sieve or their repetitions
discarded at negligible cost.

For $c\ge1/5$ we have $v\ge3/5$, so it suffices to take
the loss integrand $2/(3/5-a-c)$ per $dc/c$. The starting
lower sieve has parameter $(3/5-a)/(1/5)\in[2,2.25]$.
Integrating the loss gives
$$
 \liminf J_X\ge h_3(6)\int_{3/20}^{1/5}
        \frac{2}{3/5-a}\log\left(\frac{3/5-a}{b(a)}-1\right)
                                                     \frac{da}{a}.
$$
The log argument decreases to one. The lower sum at
$1/120000$ with $h_3(6)>0.6836$ exceeds $0.0548074$.

Let $\lambda_{\rm L}(R)=(-1)^{\Omega(R)}$ and let $K_X$ be
the same count with each term weighted by $\lambda_{\rm L}(R)$.
Only a semiprime $R$ contributes $+1$. Consequently
$$
             2C_{33}\ \ge\ J_X+K_X .                           \tag{3}
$$
In particular $\liminf K_X\ge-0.0548$ suffices for positivity.
More generally **any** fixed gap from $K_X/J_X=-1$ suffices.
The sample has no prime starts and the only remaining even
cofactor length is two. The [comparison with opposite parities](OVERLAPPING_PRODUCTS.md#5-a-limitation-of-estimates-for-unions-of-marked-products)
would attain $K_X/J_X=-1$. Thus a positive lower bound for
$J_X$ alone leaves a genuine sign problem.

## 3. A shifted character estimate

Here we exploit the actual addition of two. Let $\chi$ be a
primitive quadratic character of conductor $q$ along any sequence
with
$$
                       q\to\infty,\qquad q=X^{o(1)} .
$$
We now use the original cutoff $X^{3/20}$ for every factor of
$n$, including those in the cofactor. This change allows the
square-root distribution estimate below. For either fixed
length $j=2,3$ of $m$, each of $\chi(n)=\pm1$ receives **half
the linear sieve lower bound**. This holds also when one prime
$p\mid n$ in the exponent band $(3/20,1/5]$ is prescribed and
summed. It is an estimate on each sign separately, with the
usual gap between the lower and upper sieve functions.

### Cancellation for the exact shift

Let $b_m$ denote the ordered $j$-prime weights on $m$ with the
factor $1/j!$ and the usual product range. Put $D=X^{1/2-\delta}$
for fixed $\delta>0$. For $q$ larger than a sufficiently high
power of $L$, given $A>0$, we have
$$
 \sum_{\substack{d\le D\\2\nmid d}}
   \left|\sum_{m\equiv2\bmod d} b_m\chi(m-2)\right|
                      \ll_{A,\delta} X L^{-A}.                 \tag{4}
$$
If $(d,q)>1$ the inner sum vanishes. All $m$ under consideration
are units modulo $q$. On the unit group expand
$\chi(x-2)=\sum_{\psi\bmod q} c_\psi\psi(x)$. Uniformly,
$$
                     |c_\psi|\le\sqrt{2q}/\varphi(q).           \tag{5}
$$
Indeed expand $\chi$ in additive characters using its primitive
Gauss sum of magnitude $\sqrt q$. Summing first over the unit
$x$ gives an ordinary Gauss sum for $\bar\psi$ at frequency one
and a unit phase depending multiplicatively on the additive
index. Summing that index gives a Gauss sum for a character
modulo $q$ at frequency $-2$. The first magnitude is at most
$\sqrt q$ and the second at most $\sqrt{2q}$. For either bound
apply Parseval, whose total energy is $q\varphi(q)$, on the orbit
under unit multiplication. Frequencies of gcd $g$ with $q$
have the same magnitude and number $\varphi(q/g)$, at least
$\varphi(q)/g$. Here $g$ equals one or is at most two,
respectively. This proof includes imprimitive $\psi$.

### Keeping the common modulus in the large sieve

For $R<r\le2R$, $(r,q)=1$, use all characters modulo $q$ and
primitive characters $\xi$ modulo $r$. For coefficients supported
on an interval of length $M\ge q$,
$$
 \sum_{r}\sum_{\xi\bmod r}^{*}\sum_{\psi\bmod q}
     \left|\sum_t a_t\xi(t)\psi(t)\right|^2
               \ll (M+qR^2)\sum_t|a_t|^2.                    \tag{6}
$$
The conductor one case is included in a separate first block.
Orthogonality in $\psi$ gives $\varphi(q)$ times the sum over
unit classes $t=t_0+qv$. For a fixed class, expand each primitive
$\xi$ by its Gauss sum and apply orthogonality over all
characters modulo $r$ as in the
[proof of Gallagher's inequality](https://pub.math.leidenuniv.nl/~evertsejh/Appendix.pdf#page=1).
The additive frequencies in $v$ are the reduced fractions
$qh/r$ modulo one with $(h,r)=1$. They have spacing at least
$1/(4R^2)$ even across different denominators. The additive
large sieve costs $O(M/q+1+R^2)$ for this class. Summing proves
(6). Treating $qr$ as unrestricted denominators would lose
the saving in the small-conductor ranges.

Expand the congruence in (4) by characters modulo $d=rk$,
where $r$ is their primitive conductor. Keep the condition
$(m,k)=1$ in the coefficients and use
$\varphi(rk)\ge\varphi(r)\varphi(k)$. Split $m$ into one
prime times the other slots, of dyadic lengths $M,N$ with
$MN\ll X$ and $\min(M,N)\gg X^{1/6}$. The
[dyadic and Perron separation](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
costs a fixed power of $L$ and the squared norms are
$O(M),O(N)$ uniformly at each height. Cauchy–Schwarz,
(5) and (6) give, up to logarithmic powers, the bound
$$
 \frac{\sqrt{MN(M+qR^2)(N+qR^2)}}{\sqrt q\,R\,\varphi(k)}
   \ll\frac{X/(\sqrt q\,R)+X^{1-1/12}+\sqrt{Xq}\,R}{\varphi(k)} .
$$
The principal conductor $r=1$ also saves $\sqrt q$ in the
first term. Sum over $R\le D$ and use
$\sum_{k\le D}1/\varphi(k)\ll L$. Since $q=X^{o(1)}$,
the last term saves a fixed power. Taking $q>L^{B(A)}$
for a sufficiently large $B(A)$ proves (4).

For these large $q$ use the nonnegative weights
$(1\pm\chi(n))/2$ in the linear sieve. On the final sifted
set they are indicators, since all primes of $q$ are below
the cutoff. The ordinary product progression estimate supplies
the untwisted main term. The errors in (4) work also for the
marked sieve since each modulus has boundedly many choices
of a prescribed prime above $X^{3/20}$.

### Smaller conductors

For $q\le L^{B(A)}$ first restrict to $(n,q)=1$ exactly,
omitting primes of $q$ from the remaining sieve. For $(d,q)=1$
use the ordinary product progression estimate at $dq$, summing
over at most $q$ residue classes with an increased logarithmic
saving. The fraction for each sign, relative to the unit classes
of $m$ modulo $q$, is
$$
 \tfrac12\left(\prod_{\substack{p\mid q\\p>2}}
                 \left(1-\frac1{p-1}\right)
       \ \pm\ \frac{1}{\varphi(q)}\sum_{x\in(\mathbb Z/q)^\times}
                                          \chi(x-2)\right).
$$
The second term inside parentheses is $O(\sqrt q/\varphi(q))$
by (5), which is $o(1)$ relative to the first product by
Mertens' estimate. The product restores the omitted local
factors. For clarity, one can retain the original sieve
weights and set the progression counts to zero on every
$d$ sharing a prime with $q$. The upper linear main term
relative to the local product decreases on deleting primes
and the lower one increases by the
[first failed prefix argument](JOINT_COUNTS.md#small-primes-and-the-main-terms).
This proves the stated half bounds throughout the conductor
range. No asymptotic for primes in each class at a large
exceptional modulus has been used.

## 4. Paying for primes with the wrong sign

Call a prime in the following sum split, referring to the
value of the character. Set
$$
        D_\chi=\sum_{\substack{X^{3/20}<p\le X^{17/20}\\
                               \chi(p)=1}}\frac1p .
$$
Let $P_\chi$ be the normalized count of **prime** $n$ with
$\chi(n)=1$ and $m$ an eligible semiprime. For every family
of characters in Section 3 we get
$$
 \boxed{\begin{aligned}
 \liminf\left(2C_{33}+\frac{80}{3}D_\chi\right)&>0.0437,\\
 \liminf\left(C_{22}+22D_\chi+P_\chi\right)&>2.2417 .
 \end{aligned}}                                                 \tag{7}
$$
In particular $\limsup D_\chi\le0.001$ suffices for
$\liminf C_{33}>0.0085$. Conversely, if $C_{33}\to0$ along
a subsequence, every such family there has
$\liminf D_\chi>0.001638$. This is a one-prime necessary
condition for failure, with no count at a shifted argument
in $D_\chi$. No small upper bound for $D_\chi$ is known
here in the general case.

### A marked triple

Keep the exact three-prime $m$. Let $Y(n)$ count primes of
$n$ in $(X^{3/20},X^{1/5}]$. Sieve $n$ through $X^{3/20}$,
use the sign $\chi(n)=-1$ and count with weight $Y(n)$.
Call the result $M_-$. Section 3 and the lower linear sieve
at total level approaching $1/2$ give
$$
 \liminf M_-\ge h_3(6)\int_{3/20}^{1/5}
        \log\left(\frac{1/2-a}{3/20}-1\right)
                            \frac{da}{a(1/2-a)}>0.09296 .       \tag{8}
$$
The prescribed prime costs $a$ in level. The remaining
parameter lies between $2$ and $7/3$. One may omit an interval
near $1/5$ before sending the level up to $1/2$ and restoring
the interval. The factor two in the lower function is
cancelled by the sign restriction. The weight counts all
possible marked slots and rules out prime $n$.

In the absence of a split prime, $\chi(n)$ equals
$(-1)^{\Omega(n)}$. Every prime of a composite $n$ on this
sample is below $X^{17/20}$ by the size of its complementary
factor. Thus there are three possibilities for negative sign.

* Three primes contribute at most $2C_{33}$. Three marked
  primes would make a three-prime $n$ too small.
* Five primes cost at most
  $$
   3.546\int_{3/20}^{1/5} h_4\left(\frac{1-a}{3/20}\right)
                 \frac{da}{a(1-a)}+o(1)<3.546(0.01389)+o(1).
                                                                    \tag{9}
  $$
  Designate the marked prime and integrate the other four
  on the simplex of total exponent $1-a$. Use the reverse
  upper sieve at level $3/5$ on $m$, with an available
  convolution slot below $1/3$. The designated prime is
  counted with its multiplicity of choices, with no extra
  factor of five.
* With two, four or six factors at least one must be split.
  Their total cost is at most $(80/3)D_\chi+o(1)$ as proved
  below.

Subtracting (9) from (8) proves the first line of (7).

### A semiprime on the right

Now keep the exact two-prime $m$, use the positive sign, and
impose no mark on $n$. The same lower sieve gives
$$
       \liminf M_+\ge 2\log(7/3)\,h_2(6)>2.72728.               \tag{10}
$$
A prime on the left contributes to $P_\chi$. Two factors
give at most $C_{22}$. The four- and six-prime tails cost at
most $3.546(h_4(20/3)+h_6(20/3))+o(1)<3.546(0.13691)+o(1)$.
A triple or a five-prime product with positive sign must contain
a split prime. The bound $22D_\chi+o(1)$ below completes (7).

### Uniform cost of a split slot

Designate one split prime of exponent $a$. Each remaining list
of length $k-1$ contributes in the ordinary product measure
$$
           \frac{h_{k-1}(v/(3/20))}{v},\qquad v=1-a.             \tag{11}
$$
The measure in the split slot itself is the **actual**
reciprocal sum, with no distribution hypothesis for those
primes. Sieve $m$ through $X^{1/6}$ at level approaching
$1/2$, giving the upper multiplier four.

Two details justify this estimate with a changing character.
In the [product progression proof](ROUGH_CHANGES.md#upper-sieve-on-the-discarded-products)
put the split-prime restriction on its own slot. At small
conductors sum over an **unrestricted** prime slot, available
because $k\ge2$. The large-conductor argument only needs
bounded coefficients on the other group. For the principal
term, with $p$ fixed sum the other $k-1$ slots through $X/p$.
The prime number theorem and partial summation give the
simplex bound uniformly by covering $a$ by fixed small
intervals. Equivalently, on each such interval bound the
exponent threshold relative to $\log(X/p)$ at the less
restrictive endpoint, retaining the actual factor $X/p$.
For a one-prime remainder use $\pi(X/p)$ directly. The
density is continuous for longer lists and $v\ge3/20$.
One can sum the errors because $D_\chi$ is bounded by the
ordinary prime harmonic sum in the band. Repeated slots
cost $o(1)$ as in the original progression proof.

For (8) the multiplicity $Y$ is at most one on two factors
and at most $k$ otherwise. On the full interval
$3/20\le v\le17/20$ we have, with argument $v/(3/20)$,
$$
        \frac4v\big(1+4h_3+6h_5\big)\le\frac{80}{3}.           \tag{12}
$$
Through $v=0.45$ both higher terms vanish. Through $v=0.6$
use $h_3\le0.15$ and $h_5=0$. Above that point use $h_3<0.6$
and $h_5<0.001$. For (10) the remaining length is two or
four. We have $v>0.30$ and
$4(h_2+h_4)/v\le 4(1.541+0.05)/0.30<22$.
These estimates count a product containing several split
primes at least once, which is the required direction.

## 5. The prime endpoint

The split-prime band in (7) cannot charge a prime $n$ near
$X$. Here is an upper bound for that extra term in terms of
a single character. Write $A_\chi=1*\chi$, Dirichlet convolution,
and $w=X^{1/100}$. Then
$$
     P_\chi\ll
     \frac{L(1,\chi)\log X}
          {\displaystyle\sum_{b\le w} A_\chi(b)/b}+o(1) .      \tag{13}
$$
This bound is useful when the denominator is unusually large
relative to $L(1,\chi)\log X$. For the proof, $A_\chi$ is
nonnegative by its prime-power values and equals two on
the primes being counted. Upper-sieve this weight on all
$n\le X$ with both $n,n+2$ avoiding primes through $w$.
Ignore 2 and one prime divisor of $q$ so that no sieve modulus
is divisible by $q$. Omission of these primes changes the
product bound by at most an absolute factor.

For any unit class $c$ modulo $d$ with $q\nmid d$,
$$
 \sum_{\substack{n\le H\\ n\equiv c\bmod d}} A_\chi(n)
     =\frac{H}{d} L(1,\chi)\prod_{p\mid d}(1-\chi(p)/p)
               +O\big(q\tau(d)\sqrt H\big).
$$
Split $n=ab$ with the weight $\chi(b)$ at $b=\sqrt H$.
Below it count the allowed $a$ directly and complete
$\sum_{(b,d)=1}\chi(b)/b$ by partial summation and
inclusion-exclusion. Above it there are at most $\sqrt H$
choices for $a$, and each sum of $\chi(b)$ in the required
progression costs $O(q)$. The complete sum in that class
vanishes by primitivity, since $\gcd(d,q)<q$. Here $H$ is
the upper endpoint in this calculation.

For a squarefree $k$ coprime to $d$, also impose $k\mid n$.
The prime-power recurrence gives
$$
 A_\chi(km)=\sum_{b\mid(k,m)}\mu(b)\chi(b)
                         A_\chi(k/b)A_\chi(m/b).
$$
Apply the preceding formula to $n=kbj$ with $n\equiv-2\bmod d$.
The local factors of the main term relative to $X L(1,\chi)$
are $(1+\chi(p))/p-\chi(p)/p^2$ on $k$ and
$(1-\chi(p)/p)/p$ on $d$. Thus the local survival factor
at an included prime is
$$
                   (1-2/p)(1-\chi(p)/p).                       \tag{14}
$$

For detail on the truncation, take Selberg upper weights
supported through $X^{1/10}$. In the quadratic form each
modulus is at most $X^{1/5}$, so the total errors from the
progression estimate, allocation to $k,d$ and divisor-bounded
coefficients are $O(X^{7/10+o(1)})$ since $q=X^{o(1)}$.
In the denominator sum for the Selberg weights, before
truncation the normalized mass chooses each prime with
probability equal to one minus (14), at most $3/p$.
The expected log of the divisor is at most
$3\log w+O(1)$. Thus more than half of the mass is retained
by Markov's inequality. This gives an upper bound by an
absolute constant times the local product, as in the
[earlier Selberg calculation](ROUGH_CHANGES.md#a-fixed-positive-excess-by-averaging-the-marked-starts).

The product of $1-2/p$ is $O(1/\log^2 w)$ over the included
primes. Finally
$$
 \sum_{b\le w}\frac{A_\chi(b)}{b}
 \le\prod_{p\le w}(1-1/p)^{-1}(1-\chi(p)/p)^{-1}.
$$
Apply Mertens' estimate and restore the normalization to
obtain (13). This avoids converting a harmonic estimate for
split primes into a pointwise estimate at the top endpoint.

## 6. What exceptional zeros would give

This part is conditional. Suppose there are primitive quadratic
characters of conductors $q$ with real zeros
$\beta=1-1/(\eta\log q)$, where $\eta\to\infty$.
For any $X=q^B$ with $B\to\infty$ and $B/\eta\to0$, the
conditions of Section 3 hold. In particular one may take
$B=\sqrt\eta$.

There is already a conditional prime-pair theorem under this zero
hypothesis. [Heath-Brown, *Prime twins and Siegel zeros* (1983),
Theorem 1, as stated by Tao and Teräväinen in Theorem 1.5(i)](https://arxiv.org/pdf/2109.06291#page=3)
gives the mean of $\Lambda(n+h_1)\Lambda(n+h_2)$ through $x$ for
distinct fixed shifts, with main term the singular series and error
$O(1/\log\log\eta)$ uniformly on $q^{250}\le x\le q^{300}$.
Taking shifts 1 and 3 along zeros of unbounded quality gives infinitely
many twins. Proper prime powers cost $O(\sqrt x\log^3 x)$ before
division by $x$. This comparison does not extend that particular
range to $B\to\infty$ or count the two composite populations in (15).

Use [Tao and Teräväinen, Proposition 3.5, (3.22)](https://arxiv.org/pdf/2109.06291#page=17)
with its parameter $\varepsilon=1$. The band defining
$D_\chi$ lies above $q$, so $D_\chi\ll B/\eta=o(1)$.
Also $w\ge q$ eventually.
[Their estimate (3.25)](https://arxiv.org/pdf/2109.06291#page=18)
gives $\sum_{b\le q} A_\chi(b)/b\gg L(1,\chi)\eta\log q$.
It follows from (13) that $P_\chi=o(1)$. Thus on these scales
$$
 \boxed{\begin{aligned}
      \liminf C_{22} &>2.2417,\\
      \liminf C_{33} &>0.02185,\\
      \liminf(C_{22}+C_{33}) &>2.2635 .
 \end{aligned}}                                                 \tag{15}
$$
The two counts are simultaneous at difference two. These
conclusions come from the prime bias estimates and the
shifted character calculation here. The cited paper's
prime-pair theorem alone would not give these two exact
composite counts.

## 7. Remaining issue and checks

The comparison with completely opposite parities passes the
older exponent tests. The new lower bounds require more input
to rule it out unconditionally. The small split mass in (7)
is a strong bias assumption. In particular it would be
unjustified to use a real character as a proxy for factor
parity on typical scales without paying for the sign errors.

For a route independent of exceptional zeros, (2)–(3) give a
specific question. On the unique-mark sample $n=pR$,
$m=pR+2$ an exact triple, can one rule out
$K_X=-J_X+o(1)$ along any unbounded sequence? This is a
problem about a cofactor with at most three primes. The usual
cancellation of a Liouville sum on unrestricted integers
does not estimate the correlation on this sample.

The [odd-neighbor analysis](ODD_NEIGHBORS.md) evaluates a
positive part of the Fourier integral for this exact count
and proves a positive proportion theorem for many even gaps
on the logarithmic scale. At gap two it verifies all integer
cutoffs from 10,000 to one billion. The [signed remainder](ODD_NEIGHBORS.md#2-a-positive-main-term-and-a-signed-remainder-at-two)
for arbitrarily large cutoffs is still open.

[SameParity.lean](BitstringSieve/SameParity.lean) checks 29
finite statements, including factor sign cases, the
orthogonality calculation, estimates using Parseval, residual
budgets, local survival factors and threshold implications.
The [arithmetic checks](checks/test_same_parity.py) use
outward logarithms, the product recurrence on a mesh of width
$1/60000$, and finite sign and residue examples. The earlier
input bounds are checked in
[test_overlapping_products.py](checks/test_overlapping_products.py)
and its predecessors. The analytic estimates, limiting
arguments, numerical integrations and the application of
the exceptional-zero hypothesis are outside Lean.
