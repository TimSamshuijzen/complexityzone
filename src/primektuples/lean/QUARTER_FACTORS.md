# Three surviving prime configurations near the four-sevenths boundary

Consider the part of the [proper-divisor sum](ROUGH_INVERSE.md#1-what-is-left-at-gap-two)
where both Möbius arguments have exponents between
$0.571$ and $0.580$. The [preceding method](SPLIT_DIVISORS.md#4-the-resulting-discrepancy)
removes a discrepancy if one argument has an intermediate
divisor, with a little slack on the boundaries. Here
there is an **exact** interval test. A further cancellation
leaves just three prime configurations. In particular
**neither Möbius argument needs to be prime** in the
remaining sum. All the correlation involving a prime
argument is absorbed in the new weights.

The model term in this representation is nonzero.
For the gap two the result takes the form
$$
      S(M,M)=S(D,D)-\mathfrak S C^2 X+O(X/\sqrt{\log X}),
          \qquad C\approx 0.04086016014 .                        \tag{1}
$$
This is a cancellation question **within one square**.
It does not assert that the original sum on this
square must vanish separately for Hardy–Littlewood.

There are two other conclusions.

* [Section 5](#5-a-prime-forced-by-a-divisor) gives an
  asymptotic involving a genuine prime factor of size
  above $X^{0.410}$, with arbitrary bounded coefficients
  on a smaller factor and the opposite divisor.
* [A second representation](#6-six-terms-with-free-factors)
  on the same square has zero model at the target scale.
  All its long factors can be summed as ordinary integers
  on the retained starts. Each side has just one
  arithmetic coefficient on a variable at most $X^{0.161}$.

The [Lean file](BitstringSieve/QuarterFactors.lean) checks
the finite algebra of the second representation, several
support inequalities and the count and weight identities.
The analytic arguments are outside Lean. They use the
[Deshouillers–Iwaniec estimate as stated by Pratt and Robles](https://arxiv.org/pdf/1706.04593#page=5)
through [the inverse-sum calculation](ROUGH_INVERSE.md#5-counting-with-an-extra-residue-class).
No November 2026 preprint is used here.

## 1. Definitions and the three weights

Keep $L=\log X$, $Y=\exp(\sqrt L)$, $R(m)$ the
indicator of integers with no prime factor through $Y$,
$M(m)=\mu(m)R(m)$, and $V=\prod_{p\le Y}(1-1/p)$.
Write $\lambda(m)=\log m/L$ for the exponent of an
integer. The constants for this note are
$$
 \begin{array}{c|c|c|c|c|c|c}
 l&u&\alpha&\beta&t=\beta-\alpha&v=u-2\beta&w\\ \hline
 .571&.580&.161&.259&.098&.062&.129
 \end{array}
$$
Use $I=(X^l,X^u]$. All factor intervals in the text
are in exponents unless written as powers of $X$.
Convolution powers $M_j=M^{*j}$ are Dirichlet powers.
In particular $M_j(m)=(-j)^{\omega(m)}$ for squarefree
rough $m$.

As in [the previous calculation](SPLIT_DIVISORS.md#1-the-factor-window),
$$
\begin{aligned}
 S(F,G)&=\sum_{X<n\le2X}^{*}
  \sum_{\substack{d\mid n,\ e\mid n+2\\d,e\in I}}
       F(d)G(e)\log(n/d)\log((n+2)/e),\\
 H_F(z)&=\sum_{d\in I}\frac{F(d)}d \log(z/d),\\
 Q(F,G)&=\mathfrak S V^2\int_X^{2X} H_F(z)H_G(z+2)\,dz,\qquad
 \Delta=S-Q .
\end{aligned}
$$
The star means $n(n+2)$ is squarefree and rough.
Here $\mathfrak S$ is the singular series for $\{0,2\}$.
Write $\simeq$ for errors $O_A(X/L^A)$ for every
fixed $A>0$. We always use coefficients supported on
rough integers bounded by fixed powers of the divisor
function, allowing fixed log factors. They can be
specified just on squarefree rough inputs, since the
others make a negligible difference in the model by
[the square-factor bound](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve)
and Euler products.

Define $D$ on squarefree rough $d\in I$ by the following
disjoint cases. All displayed prime factors are actual
primes, and a product of distinct primes is counted
once regardless of order. Unlisted inputs have weight zero.

| Shape of $d$ | Conditions | $D(d)$ |
| --- | --- | ---: |
| $p r$ | $t<\lambda(r)\le\alpha$ | $-\displaystyle\sum_{b\mid r,\ \lambda(b)>t}M_2(b)$ |
| $p q s$ | $\lambda(p),\lambda(q)>\beta$, $\lambda(s)\le v$ | $2M(s)$ |
| $p_1p_2p_3p_4s$ | $p_1<\cdots<p_4$, all in $(t,\alpha]$, $\lambda(p_1p_2)>\beta$, $\lambda(p_4s)\le\alpha$, $\lambda(s)\le v$ | $2M(s)$ |

In the first case $\lambda(p)>l-\alpha=0.410$.
In the second, both prime exponents are at most
$u-\beta=0.321$. In the third, each prime exponent
exceeds $t$ and the remaining product is below
the lower end of that interval. Thus each eligible
factorization is unique. We prove the stronger relation
$$
                 S(M,M)\simeq\Delta(D,D).                         \tag{2}
$$
We will also obtain equality of **individual row
discrepancies in summed absolute value** in the sense
that $\Delta(M,G)\simeq\Delta(D,G)$ for arbitrary
allowed $G$, and likewise in the other orientation.

## 2. Two operations on coefficients

Call a divisor intermediate if its exponent lies in
$(\alpha,\beta]$. The following operations preserve
$\Delta$ to arbitrary log accuracy against any opposite
coefficient.

### 2.1. Intermediate factors

One may add a convolution $f*g$ in which $f$ is
supported on intermediate arguments. Indeed the
[Type II conditions](SPLIT_DIVISORS.md#1-the-factor-window)
are satisfied since
$$
     2u-1=0.160<\alpha,\qquad
     2(2u-1)+\beta=0.579<u,\qquad 2\beta<l .
$$
A fixed number of further convolutions may be absorbed
in $g$. Their bounds remain fixed divisor powers. We
can also impose a fixed number of comparisons between
prime factors of the two groups. Each comparison of
two integer-valued functions taking values up to $3X+1$
separates into additive characters of their difference
with total absolute coefficient mass $O(L)$. Use
a cyclic group longer than twice the range and the
geometric sum bound on the Fourier coefficients of
an interval. For each frequency the two sides separate.

### 2.2. A short factor and a free factor

One may also add $f*R$ with $f$ supported through
$X^w$. For the underlying free-variable estimate
[(11) of the inverse-sum argument](ROUGH_INVERSE.md#52-type-i)
the strict inequalities are
$$
                   w+3u/2=0.999<1,\qquad 3u/2<1.
$$
The roughness of the second variable requires a check.
Here it suffices to truncate its small-prime expansion
since we only seek logarithmic accuracy. In the proof
using the extra residue class, keep the conditions
$(d,ez)=1$ on the structured divisor as usual, with
$z$ the small-prime marker. Before estimating the
counting error replace $R(b)$ in $d=ab$ by
$$
       \sum_{\substack{h\mid b,\ P^+(h)\le Y\\
                          \omega(h)\le J}}\mu(h),
                 \qquad J=\lfloor L^{1/4}\rfloor .
$$
Use the unit in the sum. A changed term requires
at least $J$ distinct small primes on the same member
of the start. In the arithmetic sum the total cost,
even summing the other markers in absolute value, is
negligible by [the exceptional-set argument](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
For the model the exceptional harmonic mass through
$3X$ is at most
$$
           O(L)\frac{(\sum_{p\le Y}1/p)^J}{J!}
$$
before divisor powers. Apply Cauchy and the harmonic
divisor moments to include them. Thus the same
replacement can be made in the discrepancy.

Now group $ah$ as a single short factor of size
$\le X^{w+o(1)}$ with a divisor-bounded coefficient.
The variable $b/h$ is free apart from the same
coprimalities in the inverse sum. Apply the Type I
bound with its fixed margins and sum the marker errors
as before. This argument keeps coprimality with $z$
after the expansion, even on terms where roughness
has been relaxed.

## 3. Exact factor selection and cancellation

For a squarefree rough $d\in I$ let $s$ be the product
of its primes through $X^t$. Refer to these primes as
small in this section. Write $q_1<\cdots<q_j$ for its
primes in $(t,\alpha]$ and let $k$ count its primes
above $\beta$.

### 3.1. Exact selection

We can restrict $M$ or a coefficient
$\sum_{a\mid d,\ \lambda(a)\le t} f(a)$ with $f$
arbitrary and divisor bounded to $d$ with **no
intermediate divisor**, preserving the discrepancy
to arbitrary log accuracy. We may also multiply
either by a bounded function of the three counts
of primes in $(t,\alpha],(\alpha,\beta],(\beta,\infty)$.

Here is the disjoint selection, always taking the
first successful test.

1. If $\lambda(s)>\alpha$, for the $M$ coefficient
   take small primes in increasing order up to the
   first product above $X^\alpha$. For a term $f(a)$
   start with $a$ and take unused small primes in
   this order instead. The resulting factor $c$
   lies in $(\alpha,\alpha+t]=(\alpha,\beta]$.
   Within $c$ the test is that deleting the largest
   prime of $c/a$ brings the exponent back to at most
   $\alpha$. Here $a=1$ for the $M$ coefficient.
   Require that prime to be smaller than the smallest
   small prime of $d/c$ (use an upper sentinel if
   absent). This separates by Section 2.1, with the
   comparison phase absorbed before summing over
   the choices of $a\mid c$. In the $M$ case use
   $M(c)M(d/c)$. The condition $\lambda(s)>\alpha$
   is automatic on every selected term.
2. With $\lambda(s)\le\alpha$, if there is an
   intermediate prime, take the least such prime.
   The small product is wholly on the other side.
3. Otherwise if $j\ge2$ and $\lambda(q_1q_2)\le\beta$,
   take the first two primes of this list. The lower
   bound holds by $2t>\alpha$. Enforce the ordering
   with the remaining list by one comparison. Again
   $s$ is wholly on the other side.
4. Otherwise if $j\ge1$ and $\lambda(q_js)>\alpha$,
   start with $q_j a$ for each term $f(a)$, with
   $a=1$ in the $M$ case. Its exponent is at most
   $\alpha+t=\beta$. If it exceeds $\alpha$ this
   supplies the selected group. Otherwise add unused
   small primes in increasing order up to the first
   crossing. Thus $a$ is wholly on the selected side,
   even when $q_j s$ exceeds $X^\beta$. Enforce the
   ordering on the small primes as in test 1.

Require $q_j$ to be the largest of the list and impose
$\lambda(s)\le\alpha$ by comparison across the split.
Failure of test 3 is read off the other side if
$j\ge3$. When $j=2$ it is one further comparison
of $q_j$ with a bound depending on $q_1$.
Fixing the counts costs a bounded number of cases
since there are at most $u/t$ non-small primes.
Thus all four tests give intermediate convolutions
of Section 2.1. Possible repeated factors across
the split are harmless by the squarefree convention.

If all tests fail then no intermediate divisor exists.
A divisor using only small primes has exponent at
most $\alpha$, as does one using just one $q_i$
in addition. Two $q_i$ already exceed $\beta$ in
product, and a single prime above $\beta$ does also.
This proves the claim in the stated cases.

### 3.2. The remaining configurations

By Section 2.2 add the coefficient
$$
                  \sum_{a\mid d,\ \lambda(a)\le t} M_2(a)
$$
to $M(d)$. Apply Section 3.1 to both terms. The new
weight on the remaining inputs equals
$$
           (-1)^{j+k}M(s)+\sum_{a\mid s,\ \lambda(a)\le t} M_2(a).
                                                                    \tag{3}
$$
Now $j+2k\le4$. Indeed a pair of the $q_i$ is above
$\beta$. Five units, counting each $q_i$ for one
and each prime above $\beta$ for two, cost at least
$2\beta+t=0.616>u$. If $k=0$, at most three $q_i$
cannot suffice since the product of $s$ and any one
$q_i$ has exponent at most $\alpha$, and $3\alpha<l$.

* For $k=1$ and $j\le1$ write $d=p r$ with $p$ the
  prime above $\beta$. Then $\lambda(r)\le\alpha$
  and $M(d)=-M(r)$. Since $M_2*R=M$, (3) is
  $-\sum_{b\mid r,\ \lambda(b)>t}M_2(b)$, zero when
  $\lambda(r)\le t$.
* For $(j,k)=(0,2),(2,1),(4,0)$ there are two
  disjoint products above $\beta$, so $\lambda(s)\le v<t$.
  The sum in (3) now equals $M(s)$. The coefficient
  becomes $2M(s),0,2M(s)$ respectively. In particular
  the case of two quarter primes and one larger prime
  disappears.

Conversely every shape in the table has no intermediate
divisor, by the conditions there. This proves
$\Delta(M,G)\simeq\Delta(D,G)$ against arbitrary $G$.
Interchange the sides and use $Q(M,M)\simeq0$ from
[the signed harmonic calculation](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
to obtain (2). The alternative of treating every
surviving sign as independent would lose the second
term of (1).

## 4. Evaluating the subtraction

We need $V H_D(z)$ uniformly for $X\le z\le3X$.
In the first row of the table write $r=bc$ and
sum on $b$ with $p,c$ fixed. The $M_2(b)$ sum is
over an interval with lower endpoint at least $X^t$.
It has arbitrary log saving even with the log factor.
Indeed write $b=b_1 b_2$ with coefficients $M$,
take the first factor at least $X^{t/2}$ and use
[(6) of the inverse-sum argument](ROUGH_INVERSE.md#22-the-signed-harmonic-calculation)
with the other one fixed. Dropping repeated prime
restrictions costs negligible harmonic mass. Thus
this row contributes no main term.

Write $F_2(x)$ for the density of the sum of two
log exponents above $\beta$ with measure $dy/y$
in each coordinate, and $F_4(x,h)$ for the density
of the sum of four **ordered** prime exponents with
the same measure, counted in increasing order and
multiplied by two. Require the largest exponent to
be at most $h$ and the smallest two to add to more
than $\beta$. When $h\le\alpha$ this already forces
each exponent above $t$. Explicitly,
$$
\begin{aligned}
 F_2(x)&=\frac2x\log((x-\beta)/\beta) \quad (x>2\beta),\\
 F_4(x,h)&=2\int_{\max(\beta,x-2h)}^{x/2}
      \int_{(x-y)/2}^{\min(h,x-3y/2)}
      \frac{\log((x-y-d)/(2y+d-x))}{y d(x-y-d)}\,dd\,dy .
\end{aligned}                                                      \tag{4}
$$
Use zero for empty domains. For $F_2$ the factor two
in the arithmetic coefficient cancels the ordering
factor $1/2!$. For $F_4$ let $y$ be the sum of the
smallest two exponents and $d$ the largest. With the
second exponent running from $y/2$ to $x-y-d$,
integration gives the displayed log. The upper endpoint
is less than $y$ since $x<3\beta$. The formulas are
used only for $x\le u$, with $h$ near or below $\alpha$.

Set
$$
 \begin{aligned}
 C_2&=\int_l^u(1-x)F_2'(x)\,dx,\\
 C_4&=\int_l^u(1-x)(\partial_x+\partial_h)F_4(x,\alpha)\,dx,
                   \qquad C=C_2+C_4 .                            \tag{5}
 \end{aligned}
$$
The second derivative in the directional sum accounts
for the restriction on the product of the largest
quarter prime and $s$.

### 4.1. Why both derivatives appear

For $\theta=\log z/L$ and $0\le b\le v$ use
$$
   g_\theta(b)=\int_l^u(\theta-x)
       \big(F_2(x-b)+F_4(x-b,\alpha-b)\big)\,dx .
$$
Extend by zero for $b>v$. In both cases two disjoint
groups exceed $\beta$, so the support restriction
is automatic. Applying the prime number theorem one
prime at a time gives
$$
 V H_D(z)= L V\sum_s \frac{M(s)}s g_\theta(\lambda(s))
                        +O_A(L^{-A}).
$$
As in [the three-prime calculation](SPLIT_DIVISORS.md#61-the-endpoint-calculation)
each prime ranges over an interval with the other
variables fixed. All prime exponents being integrated
are bounded below by $t$, and intersections at equal
primes cost a power saving. The same calculation gives
$$
              V H_D(z)=-g_\theta'(0)+O(L^{-1/2})
                         = C+O(L^{-1/2}).                         \tag{6}
$$
For clarity, only smoothness near zero is needed.
The part with $b$ above any fixed positive threshold
has arbitrary log saving in the signed sum, by the
harmonic estimate and bounded variation. The function
has bounded variation by integrating first in prime
coordinates: the constraints on $b$ give an interval
and the log factor is affine. Near zero both densities
are smooth on the required range. For $F_4$ the lower
endpoint is $\beta$ and the inner upper endpoint
switches at $y=2(x-h)/3$ strictly between $\beta$
and $x/2$, with positive margins. One can thus multiply
by a smooth cutoff near zero before applying (13)
of that calculation. Equation (6) proves (1).

### 4.2. The sign and an independent computation

Both $C_2$ and $C_4$ are strictly positive. For $F_2$
this follows by differentiating (4) and using
$\log((x-\beta)/\beta)<1$ throughout $[l,u]$.
For the other density, introduce successive gaps
$i,j,k$ between the ordered exponents. The smallest
is $(x-3i-2j-k)/4$ and the others follow by adding
the gaps. With $r=x-2\beta$ and $s'=4h-x$, the gap
conditions are
$$
         i,j,k\ge0,\quad i+2j+k<r,\quad i+2j+3k\le s'.
$$
The density is the integral of $1/(2x_1x_2x_3x_4)$
over this domain, where $x_i$ are the four exponents.
The Jacobian for total and gaps supplies $1/4$.
Now increase both $x,h$ at speed one. Divide the
gaps by $r$. The rescaled region grows since
$(s'/r)'=(3r-s')/r^2>0$. The density has prefactor
$r^3/(2x^4)$, strictly increasing since $3x>4r$.
At fixed rescaled gaps the four $x_i/x$ have form
$1/4+(r/x)c_i$ with $\sum c_i=0$. The product
decreases weakly as $r/x$ increases, since its log
is concave with derivative zero at zero. Thus
$(\partial_x+\partial_h)F_4>0$ in (5).

The [quadrature](checks/quarter_factors.py) gives

| Term | Approximate value |
| --- | ---: |
| $C_2$ | $0.037335983505$ |
| Part of $C_4$ from varying $x$ only | $-0.000605006771$ |
| Part of $C_4$ from the moving cap $h$ | $0.004129183405$ |
| $C_4$ | $0.003524176635$ |
| $C^2$ | $0.001669552687$ |

The calculation uses integration by parts on the
$x$ derivative and the upper-limit term on the
$h$ derivative. An [independent check](checks/test_quarter_factors.py)
uses the three gaps and a centered finite difference
on the whole moving integral. The decimals are
numerical. The sign follows from the inequalities.

## 5. A prime forced by a divisor

There is a separate application of the exact selection.
Choose arbitrary divisor-bounded coefficients $f(a)$
supported on rough $X^v<a\le X^t$. On squarefree
rough $d\in I$ put
$$
 J_f(d)=\sum_{\substack{d=apr,\ p\ {\rm prime}\\
                                  ar\le X^\alpha}} f(a).
$$
Then for every allowed $G$,
$$
                S(J_f,G)\simeq Q(J_f,G),\qquad
                S(G,J_f)\simeq Q(G,J_f).                          \tag{7}
$$
Indeed start with $f*R$ in Section 2.2 and use Section
3.1 to remove the inputs having an intermediate divisor
from its discrepancy. Each $a$ divides the small product
$s$ and forces $\lambda(s)>v$. All three cases with
$j+2k=4$ are now impossible. Only the single prime
above $\beta$ with complementary product at most
$X^\alpha$ remains. Conversely every such factorization
has no intermediate divisor. This proves (7).
In particular with $f=M_2$ restricted to this interval
the signed sum itself saves arbitrary log powers, by
the same harmonic calculation as for the first row
of $D$.

The lower bound $a>X^v$ matters. At smaller $a$ the
two-prime and four-prime cases can both occur. Nor
does (7) allow inserting an arbitrary coefficient
on the prime or on $r$. This distinction is especially
relevant for the first row of $D$, which has the
opposite restriction $\lambda(b)>t$ on its signed
divisor.

### 5.1. Two specified prime factors on each side of the gap

Here is a concrete consequence of (7). Fix
$\xi=0.578,\ \eta=0.070$, and put $D_0=X^\xi$,
$A_0=X^\eta$. For a retained member $m$ count
factorizations
$$
          m=a p r c,\quad a,p\ \text{prime},\quad
          A_0<a\le 2A_0,\quad D_0<apr\le2D_0,\quad
          ar\le X^\alpha .
$$
Call the count $J(m)$. In particular $p>X^{0.417}$
and $c$ is of size $X^{0.422}$. Define
$$
         K=\frac{(\log 2)^2}{\eta}
                  \log\frac{\xi-\eta}{\xi-\alpha}>0 .
$$
Then the **number of ordered pairs of factorizations**
at the fixed shift satisfies
$$
        \sum_{X<n\le2X}^{*} J(n)J(n+2)
                   \sim \mathfrak S K^2\,\frac{V^4 X}{L^2}.       \tag{10}
$$
This has order $X/L^4$. It counts a start with its
multiplicity. Neither $r$ nor $c$ must be prime.

For the proof use $f$ the indicator of the prime
interval for $a$, supported within $(v,t]$ for large
$X$. The discrepancy argument is unchanged with
the two log weights omitted and both intervals
restricted to $(D_0,2D_0]$: the counting estimates
allow these intervals, and none of the selection
steps changes the total argument. Thus (7) gives the
product of the ordinary harmonic sums against the
factor $\mathfrak S V^2 X$ with negligible error.

For each fixed $a,r$ the prime $p$ runs through a
dyadic interval. Uniformly its reciprocal sum is
$$
       \frac{\log2}{L(\xi-\lambda(a)-\lambda(r))}
                              +O(1/L^2).
$$
For $a$ the reciprocal sum is $(\log2)/(\eta L)+O(1/L^2)$.
The rough $r$ sum in exponents has leading density
$VL\,db$ on $[0,\alpha-\eta]$. On intervals bounded
away from zero this follows by the same sieve and
multiple counts as in Section 6.2. The portion
$r\le X^\epsilon$ costs $O(\epsilon VL)$ in the
limit by the Euler product over $Y<p\le X^\epsilon$.
One can therefore integrate to zero by first taking
$X$ large then decreasing $\epsilon$. Repeated primes
in the harmonic model cost a negligible error.
The integral of $1/(\xi-\eta-b)$ is the log in $K$,
so the harmonic sum is asymptotic to $K V/L$.
This proves (10).

### 5.2. Several marked factors and the exponent ten seventeenths

The prime conclusion has a wider range than the
six-term expansion. Here change the upper exponent
to $U$ with
$$
      0.580\le U<10/17 .
$$
Choose constants $a_0,b_0,m$ satisfying
$$
\begin{gathered}
   2U-1<a_0<b_0<2-3U,\qquad 2b_0<l,\qquad T=b_0-a_0,\\
   \max(U-2b_0,\,a_0-T)<m<\min(1-3U/2,\,2T,\,a_0).
                                                                    \tag{12}
\end{gathered}
$$
This is possible by taking $a_0,b_0$ close to their
respective outer endpoints. In the limit the two lower
bounds for $m$ both become $7U-4$. The comparisons with
$1-3U/2$ and $2(3-5U)$ both reduce to $17U<10$.
For example one may take
$$
    (U,a_0,b_0,T,m)=(0.588,0.1761,0.2359,0.0598,0.117).
$$

Take a fixed list of positive exponents $\eta_i<T$ with
sum $m$, each carrying an independent divisor-bounded
weight $f_i$ on rough integers $X^{\eta_i}<a_i\le2X^{\eta_i}$.
Two equal exponents suffice. Set $a=\prod a_i$. Define
$$
         J_{\boldsymbol f}(d)=
       \sum_{\substack{d=a p r,\ p\ {\rm prime}\\
                                  ar\le X^{a_0}}}\prod_i f_i(a_i)
                                                                    \tag{13}
$$
on squarefree rough inputs in $(X^l,X^U]$, summing over
the ordered list of $a_i$. The two estimates of (7)
still hold on these new intervals with (13) in place
of $J_f$. In particular the opposite argument can
itself be restricted to primes above $X^l$.

Here is a direct proof. Start with the unrestricted
sum on $d=ab$ with the given weights on $a_i$ and
coefficient $R(b)$. The free factor estimate applies
since $\lambda(a)=m+O(1/L)<1-3U/2$ with room to spare.
Write $h=a_0-\lambda(a)$, so $0<h<T$, and note
$\lambda(b)<2b_0$. An intermediate factor now means
one in $(a_0,b_0]$.

* If the largest prime $q$ of $b$ through $X^{b_0}$
  has exponent greater than $h$, start with $q$ and
  attach the $a_i$ in their given order until first
  exceeding $a_0$, attaching none if $q$ already
  suffices. This must succeed since $\lambda(qa)>a_0$.
  Each step is at most $T$ so the factor is intermediate.
  The first crossing is checked on this group. Compare
  $q$ with the largest prime through $X^{b_0}$ of $b/q$
  on the other side. There is no separate joint test
  of $\lambda(q)>h$ since success implies it.
* Otherwise let $s$ be the product of primes of $b$
  through $X^{b_0}$. If $\lambda(s)>h$, start with
  all of $a$ and attach primes of $s$ in increasing
  order until first crossing $a_0$. Each step is at
  most $h<T$. Here all of $a$ is on the selected
  side, so the bound $X^h$ on the primes through
  $X^{b_0}$ is imposed internally and by comparison
  with the largest such prime on the other side.
  The ordering test is the same one as in Section 3.

Each bullet supplies a separated factor in the new
interval, so costs negligible discrepancy by Type II.
If neither applies, then $\lambda(s)\le h$. There
is at most one prime of $b$ above $X^{b_0}$ and
there must be one since $\lambda(d)>l>a_0$.
This is exactly (13). Conversely in (13) the prime
satisfies $\lambda(p)>l-a_0>b_0$ while $\lambda(r)\le h$,
so no chosen term has been lost.

For example take any $\xi\in(l,U)$, restrict
$X^\xi<d,e\le2X^\xi$, and choose every $f_i$ to
be the prime indicator in its interval. If there are
$j$ marked factors, the same count as in (10), now
for $j+1$ designated primes per member, is asymptotic to
$$
     \mathfrak S\,\frac{V^4 X}{L^{2j}}
     \left(\frac{(\log2)^{j+1}}{\prod_i\eta_i}
               \log\frac{\xi-m}{\xi-a_0}\right)^2 .              \tag{14}
$$
Indeed the $j$ independent prime harmonic sums replace
the one marked prime sum in that proof. Equal intervals
still use ordered choices and repeated primes cost a
negligible error. Alternatively take a prime indicator
on the entire opposite argument $e$ and retain (13)
only on the first side. Its unweighted count has main
term
$$
    \mathfrak S\,\frac{V^3 X}{L^{j+1}}\,
        \frac{\log2}{\xi}
         \frac{(\log2)^{j+1}}{\prod_i\eta_i}
                   \log\frac{\xi-m}{\xi-a_0} .
$$
Here the other prime is larger than the square root.
The factors outside the displayed divisors are still
rough integers, so these results do not give a pair
of primes at distance two.

## 6. Six terms with free factors

Here is a second way to attack exactly the same sum.
It avoids all explicit long prime variables. In this
section juxtaposition and powers on sequences mean
Dirichlet convolution, with unit $1$ at the integer one.
Write $[f]_{(a,b]}$ for restriction in exponent,
$[f]_{\le b}$ for the analogous initial segment, and set
$$
      P=[R]_{(t,\alpha]},\qquad B=[R]_{>\beta},\qquad
      Q_i=[M_i]_{(t,\alpha]},\qquad N_i=[M_i]_{\le v}.
$$
Here $P$ ranges over **all** rough integers of the
specified sizes. On retained starts every factor is
automatically rough. Define
$$
 \boxed{\begin{aligned}
 Z={}&-[M_2]_{(w,\alpha]} B+N_3 B^2+2Q_3 P B\\
     &+3N_4 P^2 B-Q_4 P^3-3N_5 P^4 .
 \end{aligned}}                                                   \tag{8}
$$
This is an ordered factorization formula. For example
$P^2 B$ counts both orders of the two $P$ factors.
Each term has one signed factor of exponent at most
$0.161$ or $0.062$. On squarefree inputs its arithmetic
coefficient is just $(-i)^{\omega(a)}$ for the
indicated index $i$. The main result here is
$$
                    S(M,M)\simeq S(Z,Z).                          \tag{9}
$$
In fact $S(M,G)\simeq S(Z,G)$ and likewise on the
other side for arbitrary allowed $G$. No evaluation
of the signed sum on the right of (9) is asserted.

### 6.1. Computing modulo intermediate factors

Work with rough sequences bounded by fixed powers of
$\tau$ and $L$ through $X^u$, truncating convolutions
above that length. This is a ring of families indexed
by $X$. Factor out the ideal of **fixed finite sums**
of convolutions having an intermediate factor as in
Section 2.1. All identities in this quotient preserve
the discrepancy on $I$ by that section. Pure support
below $I$ may be discarded only at the end, because
multiplying by another factor could move such a term
into $I$.

Let $E=[R]_{\le t}$, $F=P+B$, $S_i=[M_i]_{\le t}$.
In the quotient $M(E+F)=1$. Set
$$
         C_i=S_i+Q_i+i S_{i+1}P,\qquad 1\le i\le5.
$$
We claim $E C_1=1$ and $E C_i=C_{i-1}$ for
$2\le i\le5$. To see this we may **represent** $C_i$
by
$$
              [M_i+iM_{i+1}P]_{\le\alpha}.
$$
Indeed in the second summand an argument of $M_{i+1}$
above $t$ together with $P$ would exceed $\alpha$
since $2t>\alpha$. The part of $S_{i+1}P$ above
$\alpha$ has exponent at most $t+\alpha=\beta$
and so vanishes in the quotient. To check the claim
through $\alpha$, multiply the representative by $E$.
One can omit its truncation for that calculation,
and replace $E$ by $R-P$ through $\alpha$. The result
there is
$$
        M_{i-1}+(i-1)M_i P-iM_{i+1}P^2,
$$
with $M_0=1$. The last term has no support through
$\alpha$. Above $\alpha$ the product with the truncated
representative is supported at most through $\beta$,
as required.

For bookkeeping count a $P$ or $Q_i$ as one unit
and a $B$ as two. Any product of five or more
units is zero in the quotient. Pair two one-unit
factors: the product has exponent above $\alpha$,
so is congruent to its restriction above $\beta$.
Two such pairs or $B$ factors and one more unit
exceed $u$ since $2\beta+t>u$. In particular $F^5=0$.
Consequently
$$
              M=C_1-C_2F+C_3F^2-C_4F^3+C_5F^4 .
$$
Multiply by $E+F$ to check this telescoping identity.
[Lean](BitstringSieve/QuarterFactors.lean) checks
the inverse step and the expansion including all
the terms to be discarded.

Expanding and removing terms of five or more units
leaves
$$
  -(S_2+Q_2)B+S_3 B^2+2Q_3 P B+
      3S_4 P^2 B-Q_4 P^3-3S_5 P^4
$$
plus the terms
$$
             S_1+Q_1-Q_2 P+(Q_3-S_3)P^2+2S_4 P^3 .
$$
The second display is low on projection to $I$.
For its last term first shorten $S_4P$ to exponent
at most $\alpha$ as above. Then use $3\alpha<l$.
In the first display the factors $S_i$ in the terms
with four units may be shortened to $N_i$: two pairs
already exceed $2\beta$, leaving at most $v$.
The part $[M_2]_{\le w} B$ can be replaced on $I$
by $[M_2]_{\le w}R$ since $l-w>\beta$. It is a free
term of Section 2.2. This proves $\Delta(M,G)\simeq
\Delta(Z,G)$.

### 6.2. The six harmonic sums

Each of the six terms of (8) has harmonic sum
$O_A(L^{-A})$. For those with signed argument
bounded below by $X^w$ or $X^t$, fix the free
variables and use the argument of Section 4 with
$i$ Möbius variables in place of two.

For the other three terms let $a$ be the signed
argument, of exponent $b\le v$. Write $r$ for the
number of free factors. The signed coefficient is
$M_{r+1}(a)$. For $b$ above any fixed positive
threshold the previous argument still works. For
$0\le b\le b_0$ with $b_0$ sufficiently small,
replace each free harmonic sum by $VL\,dx$ in
log exponents. This is valid on every subinterval
above $t$ to arbitrary log accuracy by the elementary
sieve of [Section 2.1](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve),
ordinary multiple counts and partial summation.
Indeed each marker is $X^{o(1)}$, so even at the
lower endpoint $X^t$ the rounding costs save a
power in the harmonic sum. Replace the variables
one at a time with all others fixed.

For a total exponent $x\in(l,u]$, the density in
the remaining integral is the slice volume at
$x-b$ for $r$ variables, each in $(t,\alpha]$ or
$(\beta,\infty)$. Subtract the lower endpoints
and use inclusion-exclusion at the finite upper
ones. This gives a linear combination of
$(x-b-h)_+^{r-1}/(r-1)!$ with the following knots.

| Free factors | Possible $h$ |
| --- | --- |
| $B^2$ | $0.518$ |
| $P^2B$ | $0.455,0.518,0.581$ |
| $P^4$ | $0.392,0.455,0.518,0.581,0.644$ |

All knots avoid $[l,u]$. Thus for small $b_0$ the
integral, including the factor $\log z-Lx$, is a
polynomial in $b$ of degree at most $r-1$ with
coefficients of polynomial log size. Every such
moment of $M_{r+1}(a)/a$ through $X^{b_0}$ saves
arbitrary log powers. Expand the convolution and
extend the $r+1$ variables to the box where each
is at most $X^{b_0}$. In the excess region sum
first over a variable above $X^{b_0/(r+1)}$ on
its allowed interval, partitioning by the first
such variable. Use partial summation and the
signed harmonic estimate there. In the box expand
the polynomial. At least one variable has log
degree zero, giving the same saving. This proves
(9), including the assertion against arbitrary $G$.

### 6.3. Width of the remaining ranges

One can take $l=4/7$ and any $4/7<u<7/12$ instead,
choosing sufficiently small $\delta>0$ and
$$
   \alpha=2u-1+\delta,\quad \beta=2-3u-\delta,\quad
   t=\beta-\alpha,\quad v=u-2\beta,\quad w=1-3u/2-\delta .
$$
The conditions $5\delta<7-12u$ and $4\delta<7u-4$
suffice for the inequalities in
[`moving`](BitstringSieve/QuarterFactors.lean), and
one can shrink $\delta$ further to ensure $t<w<\alpha$.
The three knots adjacent to the interval are controlled
by $2\beta<l$ and $2\alpha+\beta>u$, as the table
shows by replacing the numbers with sums of endpoints.
This gives (8)–(9) throughout this range.

As $u$ decreases to $4/7$, the quarter range $(t,\alpha]$
shrinks to $1/7$, $v$ tends to zero and $\beta$ tends
to $2/7$. The first term has a remaining long factor
near $3/7$. In the other terms, pairs of one-unit
factors below or at $\beta$ are intermediate products
and can be removed from the discrepancy. This accounts
for the lengths near $1/7,2/7,3/7$ in the problem.
It gives no uniform rate as the strict margins vanish.

## 7. Extension to larger patterns and checks

In the [general signed remainder](ROUGH_INVERSE.md#2-a-comparison-on-one-scale-for-general-patterns)
for a fixed admissible pattern $H$ with $k\ge2$,
take the two largest divisors in $I$ and the product
of the other divisors at most $X^{0.0001}$.
Let $T_M,T_D,T_Z$ denote this part of the remainder
using the stated coefficients on the two largest
divisors and the original $M$ elsewhere. With the
numerical parameters of Section 1,
$$
 \begin{aligned}
           T_M&\simeq T_Z,\\
           T_M&=T_D-\binom{k}{2}\mathfrak S(H) C^2 X
                       +O_H(X/\sqrt L).                          \tag{11}
 \end{aligned}
$$
Indeed the pair of positions is unique, and the
conditions on the other divisors impose a single
extra congruence with exponent $g\le0.0001+o(1)$
after including the small-prime markers. For Type II
use $2u-1+4g<\alpha$ and $2(2u-1)+\beta+8g<u$.
For Type I use $w+2g+3u/2<1$ and $3u/2+g<1$.
These are the inequalities checked by `ranges` in Lean.
The power saving relative to $X$ divided by the
extra modulus sums as in
[the earlier extension](SPLIT_DIVISORS.md#7-a-main-term-inside-every-fixed-admissible-pattern).
The remaining signed harmonic factors contribute
$V^{-(k-2)}$ with arbitrary log accuracy by the same
argument there. Apply (6) or Section 6.2 to the
distinguished pair. Summing over the unordered
choices proves (11).

The [finite tests](checks/test_quarter_factors.py)
compare the six terms with actual integer convolution
on inputs without intermediate divisors, including
repeated prime factors. They check the three shapes
separately on squarefree inputs, the forced prime,
ties in the exponent tests and the numerical integral.
The finite tests do not establish the analytic bounds.

Equations (1) and (9) identify the same open contribution
in two forms. In particular we have yet to show that
the signed sum on the three shapes has exactly its
model value up to $o(X)$. Even that estimate would
only handle the indicated square of the general
remainder. The paper's [Section 9 hypothesis](../TheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.tex)
for the full count, with the specified Hardy–Littlewood
constant, remains open.
