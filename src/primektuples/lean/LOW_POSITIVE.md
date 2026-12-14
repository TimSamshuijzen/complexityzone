# Negative terms must involve a growing number of prime factors

For every fixed positive even gap $h$ there is an integer weight
on the composite members with the following properties.

* Its pair sum agrees with the number of prime pairs up to an
  error $o(X/\log^2 X)$.
* The weight is nonnegative on **every** member with at most
  $\lfloor(\log\log X)/100\rfloor$ prime factors.
* Against a genuine balanced three-prime member at the actual
  gap, the other member gives both positive and negative mass
  $\gg_h X/(\log X)^{9/5}$. Both lower bounds still hold on
  requiring the other member to exceed that factor-count
  threshold. Thus the large negative terms cannot simply be
  discarded.
* When **both** members exceed the threshold, each sign
  contributes mass $\gg_h X/(\log X)^{8/5}$, while their
  difference is $O_h(X/(\log X)^{1.85})$.

The last two assertions concern **weighted mass**. This does not
count that many negative starts. The power $9/5$ is smaller
than two, so this part of the signed sum requires cancellation
even to obtain the correct order. The main term for the
prime pairs remains open.

## 1. The weight

As in the [two sign calculation](POSITIVE_PAIRS.md), take
$X<n\le2X$, $L=\log X$, $Y=\exp(\sqrt L)$, $W=X^{0.62}$
and let $v,w$ be $n,n+h$ in either order. The star restricts
their product to be squarefree and free of primes through $Y$.
Write $\lambda(m)=\log m/L$ and use the moving parameters
$$
 t=L^{-1/5},\quad \delta=L^{-2/5},\quad
 T=X^t,\quad B=X^{t-\delta},\qquad
 k=\lfloor(\log L)/100\rfloor .
$$
A member is low when $\omega(m)\le k$ and high otherwise.
Let $P$ denote the prime indicator. Recall
$$
 \begin{aligned}
 C(m)&=\tfrac12\#\{xy=m:\ x,y\le W\},\\
 D(m)&=\sum_{d\mid m,\ dW<m}\mu(d),\qquad
 S_Z(m)=\sum_{d\mid m,\ d\le Z}\mu(d),\\
 I(m)&=P(m)-D(m)+\sum_{d\mid m,\ d\le T}(\mu*\mu)(d)C(m/d),\\
 K(m)&=I(m) S_B(m).
 \end{aligned}
$$
Define the new weight
$$
   \boxed{\quad
   H(m)=
    \begin{cases}
       K(m)&m\text{ high},\\
       I(m)&m\text{ low with no prime through }T,\\
       C(m)S_T(m)^2&m\text{ low with a prime through }T .
    \end{cases}
   \quad}                                                        \tag{1}
$$
Then
$$
       \boxed{\quad\sum_* H(n)H(n+h)=\Pi_h(X)+o(X/L^2).\quad}     \tag{2}
$$
One may also replace $K$ by $H$ on just one member.

The [complement argument](POSITIVE_PAIRS.md#31-no-prime-through-t)
gives $H\ge0$ on every low member. On the starred sample
the ordered free factors in $C$ come in unequal pairs in
every application here, so all weights are integers.
Every contributing member still has all primes at most $W$
and remains above $T$ after removing its largest two primes.
For $I$ this is the [support calculation](TWO_COMPOSITE_DIVISORS.md#82-direct-proof-of-support).
In the new square term $C=0$ if a prime exceeds $W$.
When the two largest primes are at most $W$ and leave
a product at most $T$, each of those two primes exceeds
$T$ since $WT^2<X$. If any prime through $T$ occurs,
its entire part through $T$ is then a nonunit of size at
most $T$, so $S_T=0$. In particular the weight can be
evaluated without a prime test.

For $E=H-K$, the
[strip identity](POSITIVE_PAIRS.md#33-any-number-of-primes-through-t)
implies
$$
  E(m)\ne0\ \Longrightarrow\
    \omega(m)\le k,\qquad
       \exists d\mid m:\ d\in(B,T]\cup[m/(TW),m/W).              \tag{3}
$$
Indeed when there is a small prime and neither interval is
hit, $I=C S_T$ and $S_T=S_B$. On all low members
$|E|+|K|+|H|\ll8^k$ by counting assignments of each prime
to the two free variables or two Möbius arguments,
and to the extra divisor sums.

## 2. Uniformity for the moving sharp cutoffs

Use $\simeq$ for errors $O_A(X/L^A)$ at every fixed $A$.
The two inputs needed here are
$$
 \begin{aligned}
       \sum_* K(v)K(w)&\simeq \Pi_h(X),\\
       \sum_* G(v)(K(w)-P(w))&\simeq0,                           \tag{4}
 \end{aligned}
$$
where $G=E$, the low part of $H$, or the balanced triple
indicator in Section 4.
We verify the uniformity instead of substituting moving
parameters into an estimate stated only for fixed ones.

First use the counting proof of
[(4)–(5) of the profile calculation](PROFILE_BIAS.md#2-keeping-the-full-main-term-in-the-marked-count)
with the characteristic functions of $[0,t]$ and $[0,t-\delta]$
as the two profiles. The estimates through (5) there only
use the uniform bounds on the outer coefficients. In particular
the sharp conditions $s\le T,d\le B$ stay on the short argument
and the prescribed divisor, independently of the free sums.
Both parameters are below $X^{0.004}$ eventually. All size
conditions in [the wider comparison](POSITIVE_PAIRS.md#2-checking-the-wider-cutoff)
then hold with fixed power margins, except the lower bound
on the length in the signed harmonic sum. In the model
[(4) there](PROFILE_BIAS.md#2-keeping-the-full-main-term-in-the-marked-count)
the inner $M_2(j)$ sum has upper endpoint $T/u$ with $u\mid d$
and $d\le B$. Thus
$$
                      T/u\ge T/B=\exp(L^{3/5}).                  \tag{5}
$$
It is multiplied by an affine function of $\log j$.

Here is the required signed estimate. For $r$ the $Y$-rough
indicator and $M=\mu r$, the sums of $M(j)/j$ and
$M(j)\log j/j$ through any endpoint between
$\exp(L^{3/5}/2)$ and $3X$ are respectively $0$ and
$-1/V$ up to $O_A(L^{-A})$, where $V=\prod_{p\le Y}(1-1/p)$.
In [the harmonic proof](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
discard the smooth variable above $\exp(L^{3/5}/4)$.
Its reciprocal mass costs at most
$e^{-L^{1/10}/4} L^{O(1)}$ by the same Rankin bound,
also with a fixed log weight by halving the exponent in
the bound. The remaining Möbius sum has endpoint at least
$\exp(L^{3/5}/4)$, so the Mertens estimate saves arbitrary
powers of $L$. This proves both formulas.

Consequently $M_2=M*M$ has both sums zero to the required
precision through every endpoint $U$ in (5) with $U\le T$.
For detail, in $ij\le U$ at least one variable is at most
$\sqrt U$. Sum first over the other one, subtracting the
box $i,j\le\sqrt U$ counted twice. The sum without the log
is negligible. With the log, the term $-1/V$ always
multiplies a negligible zeroth moment of the outer variable.
All remaining absolute harmonic masses cost fixed log powers.
This eliminates the full density. The analogous $D$ term
retains a fixed power cutoff. Expanding $K=P+(K-P)$ proves
the first line of (4).

For the second line apply
[the transfer with an additional weight](TWO_LARGE_COUNTS.md#2-a-transfer-with-an-additional-weight)
with the same sharp profiles on $w$. The sum of the two short
exponents is eventually below $0.008<1/105$, so that proof
is unchanged. For $G=E$, use the
[finite assignment expansion](TWO_LARGE_COUNTS.md#3-incorporating-the-factor-count).
In $C S_T^2$ each prime has two choices for the free factor
and independently two choices for each divisor. The test
for a small prime uses the complement of the multiplicative
test that no prime through $T$ occurs. The low count is
read directly from the count coordinate. A sharp cutoff
at $T$ or $B$ can be treated like the one at $W$. With
log-exponent grid size $L^{-j}$ the possible change
requires a divisor in a relative strip of width $O(L^{2-j})$
around the cutoff $Z$. There are at most
$O(XL^{2-j}+X/Z)$ affected integers by counting multiples.
This is sufficient since $B,T$ exceed every log power.
It also covers testing a single prime against the cutoff.
Thus the approximations are valid with $j$ sufficiently
large for each desired accuracy. For the triple indicator
just record counts in its fixed prime intervals, or extract
the coefficient using interpolation as in
[the signed test against a free modulus](ROUGH_BLOCKS.md#41-a-free-sum-of-moduli).
This proves (4).

## 3. Absolute costs when the other member is prime or low

We show
$$
       \sum_* |E(v)|P(w)=o(X/L^2),\qquad
       \sum_* |E(v)E(w)|=o(X/L^2).                               \tag{6}
$$
We will not impose the strip condition on both members at
once. It suffices to have it on $v$, and to have $w$ low
(which includes prime $w$ for large $X$).

Call an integer eligible if it is squarefree, $Y$-rough
and has at most $k$ primes. A useful reciprocal bound for
such products up to $3X$ is
$$
      \sum_{d\ \mathrm{eligible}}\frac1d
         \le 50^k\prod_{Y<p\le3X}(1+1/(50p))
         \ll L^{0.05},                                           \tag{7}
$$
as $(\log 50)/100+1/100<0.05$. The sum is restricted
to $d\le3X$ here and below.

For a strip witness $d$ in (3) the corresponding harmonic
cost is smaller:
$$
       \sum_{d\ \mathrm{eligible\ in\ the\ strips}}\frac1d
                \ll k L^{0.05} L^{-1/5}.                         \tag{8}
$$
Enlarge the second strip to $[X^{0.38-t},3X^{0.38}]$.
For each strip write $a=t$ or $0.38$ for its upper
exponent, allowing the factor three, and $\Delta=\delta$
or $t$ for the width. Then $\Delta/a\ll L^{-1/5}$ in both
cases. On a dyadic block of scale $D_0$ in this range
collect the primes of $d$ through $X^{a/(1000k)}$ into
$d_0\le X^{a/1000}$. For fixed $d_0$, the number of
remaining rough cofactors is
$\ll (D_0/d_0)k/(a L)$ by the one-form upper sieve
through that same cutoff. For example take a Selberg
square with level $X^{a/20}$. Its mean log divisor is at
most $aL/(1000k)+O(1)$ and the rounding error
$X^{a/10+o(a)}$ is absorbed since $D_0\ge X^{a/2}$
eventually. Here $aL\ge L^{4/5}$ so all bounds apply
on that scale. Sum $1/d_0$ by (7), then use
$O(1+\Delta L)$ blocks. This proves (8).

For each such $d\mid v$ write $v=dm$. Collect all primes
through $X^{1/(1000k)}$ in $m,w$ into $d_1,d_2$ respectively.
These products are at most $X^{1/1000}$ and the three
divisors $d,d_1,d_2$ are pairwise coprime. For fixed
choices use the [two-form upper sieve](TWO_LARGE_COUNTS.md#4-bounding-the-slices)
on the remaining cofactors in their progression. It bounds
the number of starts by
$$
                     O_h\left(\frac{k^2 X}{d d_1 d_2 L^2}\right).
$$
The progression length is $\gg X^{0.618}$ up to a constant,
and the primes of the prescribed divisors exceed $Y$,
so there is room for the same square level and the local
loss is bounded. Sum the two new indices by (7) and the
strip index by (8). Including both absolute weights, the
cost divided by $X/L^2$ is at most
$$
               O_h(k^3 8^{2k} L^{0.15-1/5})=o(1),
$$
since $2(\log 8)/100<0.042$. This proves (6).

In the expansion of $H(v)H(w)$ use (4) for the original
product and each of the two one-sided changes. The latter
reduce to the first estimate in (6). The intersection uses
the second. This proves (2).

## 4. Both signs at high counts against a balanced triple

Let $\mathcal A(v)$ indicate $v=abc$ with primes satisfying
$$
      0.335<\lambda(a)\le0.336,\qquad
      0.331<\lambda(b)\le0.332 .
$$
Thus $0.332<\lambda(c)<0.335$ eventually, so $b<c<a$
and the representation is unique. We have $H(v)=2$ here.
In either orientation we claim
$$
 \boxed{\quad
   \sum_{\substack{*\\\omega(w)>k}}\mathcal A(v)
                    \max(\pm H(w),0)\gg_h \frac X{L^{9/5}}
                      \qquad\text{for each sign} .\quad}         \tag{9}
$$
In fact the two unrestricted signs have equal mass up to
$O_h(X/L^2)$. The restriction to high members in (9) is
important for the positive part. For the negative part it
is automatic.

### 4.1. A family with positive weight

On the other member require $w=p q r$ with $p,q$ prime,
$$
      0.390<\lambda(p)\le0.391,\qquad
      0.040<\lambda(q)\le0.041,\qquad P^-(r)>T .
$$
The following estimates count factorizations. Define
$$
 A_0=\int_{0.335}^{0.336}\int_{0.331}^{0.332}
                 \frac{dy\,dx}{xy(1-x-y)},\qquad
 H_0=\log(0.391/0.390)\log(0.041/0.040).
$$
Then the number on the starred sample with $\mathcal A(v)=1$
is
$$
              (e^{-\gamma}\mathfrak S_h A_0 H_0+o(1))
                                \frac X{L^{9/5}} .                \tag{10}
$$
To verify this count impose divisibility by $pq$ and exclude
all primes through $T$ on $w$. The latter test is the same
as the one on $r$ for large $X$. Since $v$ is coprime to
$h$, omit primes dividing $h$ in the markers. Expand the
test through products $z$ of at most
$J=\lfloor(\log L)^2\rfloor$ distinct primes. Each marker
is at most $T^J=X^{o(1)}$. If the number of hits exceeds
$J$, the count of such starts is bounded by
$$
        O\left(\frac X{J!}\left(\sum_{\ell\le T,\ \ell\ {\rm prime}}1/\ell
                          \right)^J+T^J\right),
$$
by counting multiples of products of $J$ primes. This is
negligible to any log precision, also with divisor powers
by Cauchy. Square factors with base above $Y$ may likewise
be dropped and restored.

Now the modulus $pqz$ is below $X^{0.44}$ eventually.
Apply [the short-modulus estimate](TWO_LARGE_COUNTS.md#21-the-short-modulus)
with the three-prime coefficient, which is a fixed
combination of multiplicative ones. For instance allow
only primes in the three disjoint intervals for $a,b,c$
and extract one occurrence in each by finite interpolation.
The proof of that estimate holds unchanged with $0.44$
in place of $0.40$, since the large-conductor term is
still bounded by $X^{-0.06}$ times log powers. Multiplicities
at a given modulus are bounded by divisor powers. The
model coprimality is automatic by the disjoint sizes.
The count of individual triples is $(A_0+o(1))X/L$ by
the prime number theorem and partial summation.
The reciprocal totient sum on $p,q$ tends to $H_0$.
Finally the marker factor is, up to arbitrary log accuracy,
$$
     \prod_{\ell\le T,\ \ell\nmid h}
                       (1-1/(\ell-1))
           \sim e^{-\gamma}\mathfrak S_h/\log T
           =e^{-\gamma}\mathfrak S_h/L^{4/5}
$$
with the product over primes. Use the same factorial
tail with $1/\varphi(\ell)$ in place of $1/\ell$.
This proves (10).

Here $p>w/W$ by itself and $pq<W$. Thus no small even
divisor can contain $p$, and the
[four-divisor argument](POSITIVE_PAIRS.md#31-no-prime-through-t)
gives $I(w)\ge2$ without needing $q$ to be smallest.
Since no prime of $w$ is through $T$, $H(w)=I(w)$ even on
high members. There are at most two choices of $p$ and
25 of $q$, so the number of distinct starts with positive
weight has the same order as (10).

### 4.2. The signed sum and the low members

From (4), (6) and the two-form upper sieve,
$$
        \sum_*\mathcal A(v) H(w)
            =\sum_*\mathcal A(v)P(w)+o(X/L^2)=O_h(X/L^2).         \tag{11}
$$
For the change $E(w)$ this uses the proof of (6) with $v$
a low member and the strip on $w$. For the last bound it
suffices to sieve both members through $X^{1/1000}$.
Equation (11) forces at least order $X/L^{9/5}$ in
negative mass by (10), all on high members meeting (3)
with $w$ in place of $m$ for the **strip condition**.
Indeed a high negative uses $K$, and the
[pointwise sign argument](POSITIVE_PAIRS.md#33-any-number-of-primes-through-t)
applies with the moving cutoffs.

The absolute contribution with $w$ low is itself
$o(X/L^{9/5})$. To see this repeat the last counting
argument of Section 3 with both members low, without
selecting any strip divisor. By (7) twice and the
two-form sieve this costs at most
$$
              O_h\left(k^2 8^k L^{0.10} X/L^2\right)
                    =o(X/L^{9/5}).
$$
This proves the positive lower bound in (9) as well.
In particular the high negative mass is forced even though
the first interval has relative log width
$\delta/t=L^{-1/5}$ and the second has log width $t=L^{-1/5}$
in units of $L$. This conclusion about the size of the
negative part uses actual starts and does not rely on a
model for large prime factors at a prescribed gap.

## 5. Both members high

There is a larger effect on the joint high-count sample.
Put $H_0^{\rm low}(m)=H(m)\mathbf1_{\omega(m)\le k}$.
For clarity write $[f,g]=\sum_* f(n)g(n+h)$. Then
$$
 \begin{split}
 \sum_{\substack{*\\ n,n+h\ \mathrm{high}}} H(n)H(n+h)
   ={}&\Pi_h(X)-[H_0^{\rm low},P]-[P,H_0^{\rm low}]\\
      &\quad+[H_0^{\rm low},H_0^{\rm low}]+o(X/L^2)
      = O_h(X/L^{1.85}).                                         \tag{12}
 \end{split}
$$
In contrast,
$$
  \boxed{\quad
     \sum_{\substack{*\\ n,n+h\ \mathrm{high}}}
           \max(\pm H(n)H(n+h),0)\gg_h X/L^{8/5}
                  \quad\text{for each sign}.\quad}               \tag{13}
$$

To prove (12), (4) also holds for $G=H_0^{\rm low}$ by
the identical assignment argument. On replacing the other
$K$ by $H$ the cost is $o(X/L^2)$ by the estimate with
one strip and two low members in Section 3. Thus
$[H_0^{\rm low},H]=[H_0^{\rm low},P]+o(X/L^2)$ and likewise
in reverse. Subtract the two low slices and restore their
intersection. The bound without any strip in Section 3 is
$O_h(k^2 8^{2k}L^{0.10}X/L^2)$ for two low weights. This
also bounds the terms involving one or two primes, and
$k^2 8^{2k}L^{0.10}\ll L^{0.15}$.

For (13) use the positive construction on **both** members.
Choose $p_i,q_i$ with the same cuts as the primes $p,q$ in
Section 4.1. Require $p_1 q_1\mid n$, $p_2 q_2\mid n+h$
and no prime through $T$ in either member. Keep squarefreeness.
The number of factorizations is
$$
         \left(e^{-2\gamma}\mathfrak S_h H_0^2+o(1)\right)
                                    \frac X{L^{8/5}},             \tag{14}
$$
where $H_0$ here is the **prime harmonic constant** in
Section 4.1. Indeed the four primes must be distinct and are
all above $T$. The joint prescribed modulus is at most
$X^{2(0.391+0.041)}=X^{0.864}$. For a squarefree marker $z$
through $T$, each prime $\ell\mid z$ gives
$\nu_h(\ell)=\#\{0,-h\}\bmod\ell$ distinct roots, meaning the
cardinality of the residue set. The Chinese remainder theorem
gives one class per root assignment and density
$$
      \frac1{p_1q_1p_2q_2}\prod_{\ell\mid z}\frac{\nu_h(\ell)}{\ell}.
$$
The marker expansion of Section 4.1 still works with a
factor two per selected prime in the tail bound. All rounding
errors together cost $O(X^{0.864+o(1)})$ since $T^J=X^{o(1)}$.
In the harmonic sums remove the distinctness restriction
at negligible cost by the prime square tail. The marker
product is asymptotic to
$\mathfrak S_h e^{-2\gamma}/(\log T)^2$, proving (14).

At most $50^2$ choices represent a single start. Requiring
both members high loses $o(X/L^{8/5})$ starts even with
these multiplicities. In fact to bound the number with
a low member alone extract its small product as in Section 3,
sieve the remaining cofactor through $X^{1/(1000k)}$ and
the other member through $T$. The same square estimate
and (7) give $O_h(k L^{0.05}X/(L\log T))=o(X/L^{8/5})$.
All the hypotheses needed here are necessary conditions
on the selected starts. There is no need to retain the
four specified divisors in this upper bound.

Both $H$ weights are at least two on the family in (14).
This proves the positive lower bound in (13). Equation (12)
forces the negative lower bound on the same high-count
sample, though on different starts. At least one of the
two members on every negative start has a divisor in one
of the strips of (3). Thus (12)–(13) locate a mandatory
cancellation where both factor counts tend to infinity.

## 6. The open estimate

Equation (2) reduces the pair case to showing
$\sum_* H(n)H(n+h)\sim\mathfrak S_h X/L^2$. Both signs
already have substantial contributions on the family in
Section 4. The estimate (11) controls their difference there
up to a still unknown count with one genuine prime. It does
not give a main term on that family or on the whole sample.

[Lean](BitstringSieve/LowPositive.lean) checks the finite
replacement, the sign logic, parameter inequalities and
the subtraction giving a forced negative mass. The
[tests](checks/test_low_positive.py) check support, changes
in both strips and the relaxed four-divisor criterion.
The analytic estimates are outside Lean.
