# Cancellation between three and four prime factors

I do not have a proof of [equation (10)](BALANCED_TRANSFER.md#7-the-estimate-still-needed).
There are two new comparisons on the actual signed semiprime row.

* A linear prime weight separates the two signs sharply. The relevant
  slopes are $2/3$ and $3/4$. The gap between them gives an explicit
  gain whenever the positive row contains both types with comparable
  linear weights.
* A more precise calculation keeps the product of two nearby primes
  without requiring their separate logarithms in the weight. Its
  error in the original signed normalization is at most
  $0.003491+o(1)$ in the upper direction and $0.003463+o(1)$ in
  the lower direction. These bounds use upper sieves on the two
  signs separately **only for the error**.

Write $Z_{\ge5}$ for the terms of $Z_{\rm few}$ with at least five
prime factors, counted with multiplicity. For the grouped signed sum
$\mathcal C$ defined in Section 3, the result is
$$
 \boxed{-0.003463-o(1)\le Z_{\rm few}-Z_{\ge5}-\mathcal C
                        \le 0.003491+o(1).}                    \tag{1}
$$
In particular it would suffice to show, along an unbounded sequence,
$$
 J-2H_0-16K-S+16(Z_{\ge5}+\mathcal C)\le 1.305282+o(1).        \tag{2}
$$
This suffices for (10) directly. For the earlier
[large-divisor test (12)](LARGE_DIVISOR.md#6-the-signed-target-and-verification)
one must also keep $16\Pi_{\rm many}$ on the left unless using the
[proposed parameter change](BALANCED_TRANSFER.md#6-one-large-möbius-variable).
Neither (1) nor the linear comparison uses that change.
The cost $16(0.003491)=0.055856$ is smaller than the earlier
main term $8(0.295-1000/3501)>0.074938$.

In the original normalization this gives, without the parameter change,
$$
 D_0\ge 0.019082+16K+S+3H_0
         -16(Z_{\ge5}+\mathcal C+\Pi_{\rm many})-o(1).
$$
Indeed insert [the unconditional transfer (6)](BALANCED_TRANSFER.md#3-where-the-boundary-still-matters)
in [the earlier bound (1)](LARGE_DIVISOR.md), then use the upper
half of (1) here. The signed sum on the right can consume the whole
constant.

## 1. Which factors cancel

Use [the preceding conventions](BALANCED_TRANSFER.md#1-invert-on-the-cofactor).
In particular $L=\log X$, $T_X=2C_2 X/L^2$, and the brackets sum
both orientations $n=m\pm2$, divided by $2T_X$. Keep odd entries
$X/L^{20}<m,n\le X$ in the new sums. A semiprime $m=pq$, $p\le q$,
has weight $u_*=\log p\log q/L^2$ for
$X^{1000/3501}<p\le X^{0.495}$ and the **negative** of this weight
for $\exp(L^{0.3})<p\le X^{1/5}$. All other weights are zero.
For an integer $n$ in $Z_{\rm few}$, $P^+(n)\le\sqrt n$ and
fewer than $k$ of the specified small-prime intervals meet its
factor list. Take any fixed $k\ge3$. The short cutoff is
$D=\lfloor\sqrt X/L^B\rfloor$ with $B>12$ fixed as before.

We first compute on squarefree neighbors at the sharp cutoff
$\sqrt n$. Section 4 justifies this for lengths three and four.
Normalize the prime logs by **$\log n$** and set $v=\log n/L$,
so the coordinates add to one. Write $f(t)=t(1-t)$.
In $P_{\sqrt n}$ a short singleton contributes $v^2 f(t)$ and
a short pair contributes $-v^2(f(t)+f(s))$, by the
[convolution defining the projection](BALANCED_TRANSFER.md#1-invert-on-the-cofactor).
No product of three is short in these cases. Write $P$ for the
result after removing $v^2$, and $R$ for the same rule with $f(t)=t$
instead. This $R$ is a local linear weight.

For a triple $a\le b\le c$ every pair exceeds the square root.
For four factors $a\le b\le c\le d$ the two shortest pairs use
$a,b$ and $a,c$. The third short pair uses either $a,d$ or $b,c$,
whichever sum is smaller. Call the first shape a star and the second
a triangle, according to the graph of short pairs. The formulas are

| Type | $R$ | $P$ |
|---|---:|---:|
| Triple | $1$ | $2(ab+ac+bc)$ |
| Star, $a+d<b+c$ | $-2a$ | $-2a(1-a)$ |
| Triangle, $b+c<a+d$ | $2d-1$ | $-2(ab+ac+bc)$ |

For example in a triangle the singles and pairs leave
$f(d)-f(a)-f(b)-f(c)$. This is $-2(ab+ac+bc)$ since
$d=1-a-b-c$. Ties at the cut cannot occur for squarefree $n>1$.

There is a common divisor interpretation. For each of these $n$,
sum over its **three** semiprime divisors $h>\sqrt n$, putting
$r=n/h$. Write $w(j)=\log p\log q/L^2$ for $j=pq$ with prime factors and zero otherwise.
Then
$$
 v^2P=2\sum_{\substack{h\mid n,\ h>\sqrt n\\\Omega(h)=2}}
 \left(w(h)\mathbf1_{r\ {\rm prime}}-w(r)\mathbf1_{\Omega(r)=2}\right).
                                                               \tag{3}
$$
For triples the three long pairs give all three positive products.
For four factors their **complements** give the three negative products.
The signs reverse again when $u_*<0$. Merely matching the counts of
prime and semiprime complements would not match their weights.

## 2. A sharp separation by the linear weight

For every triple $P\le (2/3)R$. For every four-factor shape
$P\le (3/4)R$, where $R<0$. Indeed the triple deficit is
$\sum_{x=a,b,c}(x-1/3)^2$. In a star the ratio is $1-a\ge3/4$.
In a triangle put $t=1/2-d$. Then $a,b,c\ge t$ since $a+d>1/2$.
Expanding the three products of $a-t,b-t,c-t$ gives
$$
 ab+ac+bc\ \ge\ 2t(a+b+c)-3t^2=t(1-t).
$$
Here $0<t\le1/4$ and $R=-2t$, proving the claim.
The equal triple and the limit of stars approaching four equal
coordinates show that the full interval of slopes $\lambda$ valid
in $P\le\lambda R$ is exactly $[2/3,3/4]$.

Write $T_\pm$ for the sums of $|u_*|v^2$ on the two anchor signs
with triple neighbors, and $Q_\pm$ for those of $|u_*|v^2(-R)$
with four factors. Write $G_\pm$ for the corresponding sums of
$|u_*|v^2(\lambda R-P)$, taking $\lambda=2/3$ on triples and
$3/4$ on four factors. These are nonnegative. Then
$$
 Z_{\rm few}-Z_{\ge5}
 =\tfrac23(T_+-T_-)-\tfrac34(Q_+-Q_-)-G_++G_-+o(1).           \tag{4}
$$
In particular the two positive-anchor terms combine to
$17(T_+-Q_+)/24-(T_++Q_+)/24$. At exact linear balance there is
still a saving of $T_+/12$. The negative row can have the opposite
effect, so one may not throw away $G_-$. Sections 5–6 give
$G_-\le0.1536+o(1)$. The following formulation has a much smaller
absolute error.

## 3. Keep the product of the closest pair

For the three coordinates $a,b,c$ in a triple or triangle select
the pair with smaller log gap. Take $s=c$ if $b-a\le c-b$,
otherwise $s=a$. Let $r=a+b+c-s$ be the sum of the selected two
coordinates. Define
$$
 F(s,r)=2sr+r^2/2,\qquad
 e(a,b,c)=\tfrac12\min(b-a,c-b)^2 .
$$
The product of two numbers with sum $r$ and difference $g$ is
$(r^2-g^2)/4$. Thus $2(ab+ac+bc)=F(s,r)-e(a,b,c)$.
After selecting the pair, $F$ uses the logarithm of its product
and the isolated coordinate. Equivalently replace the two selected
prime factors by their geometric mean in the weight. No primality
assumption is made about that mean.

Define $\mathcal C$ by summing $u_*v^2$ times the following entry
on the same squarefree balanced neighbors of lengths three and four.

| Triple | Star | Triangle |
|---:|---:|---:|
| $F(s,r)$ | $-2a(1-a)$ | $-F(s,r)$ |

The same function $F$ now enters with both signs. The term $d$
in the triangle still affects $r=1-d-s$ and the cutoff. Writing $E_{3,\pm}$
and $E_{4,\pm}$ for the sums of $|u_*|v^2 e$ on triples and
triangles, respectively, gives
$$
 Z_{\rm few}-Z_{\ge5}-\mathcal C
        = E_{3,-}+E_{4,+}-E_{3,+}-E_{4,-}+o(1).               \tag{5}
$$
In particular the two adverse terms use **opposite** anchor signs.
This identity preserves the actual gap and every prime restriction.
It does not assert that equal weights occur with equal frequency.

## 4. The cutoff and small prime factors

Here are details justifying the reductions to the ordered simplices.
The only balanced two-factor numbers are prime squares, negligible
even with the divisor sum. Lengths at least five remain in
$Z_{\ge5}$ exactly as defined, with the original cutoff and marking.

For three or four factors fix all but the largest prime $q$, writing
$n=hq$. Then $h\le X^{3/4}$. Uniformly for these $h$ the sum of
$|u_*(hq\pm2)|$ over prime $q$ is
$$
                         \ll X/(hL^2).                        \tag{6}
$$
For positive anchors upper-sieve the forms $q,hq\pm2$ through
$X^{0.01}$. For negative anchors prescribe their smaller prime
$p\le X^{1/5}$, which must be coprime to $2h$. On the resulting
progression sieve $q,(hq\pm2)/p$ through the same limit. The length
parameter is at least $X^{1/20}$, and the two-dimensional upper
sieve costs $\ll X/(hpL^2)$. These applications only count the
range $n>X/L^{20}$, so the primes being sieved exceed the limit.
There are at most five exceptional primes dividing $2hp$. Their
local loss is bounded. Multiply by $\log p/L$ and use
$\sum_{p\le X^{1/5}}\log p/p\ll L$ to get (6).

* If a divisor lies within a fixed power of $L$ of $\sqrt X$
  multiplicatively, either it or its complement is a divisor of $h$
  in a similar interval, since $n>X/L^{20}$. One of its at most three
  prime slots has log exponent bounded away from zero. After fixing
  the others, the reciprocal sum in that slot is $O_B(\log L/L)$
  by partial summation, and each other slot costs $O(\log L)$.
  By (6) the normalized contribution is $o(1)$. This justifies
  replacing $D$ by $\sqrt n$ here. All weights at these lengths
  are bounded.
* A repeated prime $p>L^3$ costs $O(X/L^3)$ before normalization
  by counting multiples of $p^2$. For smaller repeated primes
  enlarge the preceding exceptional window by a factor $L^{12}$.
  Outside it, for each divisor $e$ of the part of $n$ prime to $p$,
  either all or none of $e,pe,\ldots,p^j e$ are short, with $p^j$
  the exact power dividing $n$. Summing $k_n$ on this list gives
  $\mu(e)b_n(p)$ by convolution. Thus the original projection costs
  $O(\log L/L)$ per such neighbor. The total is $o(1)$ by (6) and
  the three reciprocal sums. The squarefree formulas are used only
  after this step.
* For squarefree $n$ with $a\le\epsilon$ the total contributions of
  the displayed weights tend to zero uniformly as $\epsilon\downarrow0$
  after $X\to\infty$. To see this put $A=\log p_1/L$ for the least
  prime. In a balanced triple the middle coordinate lies between
  $1/2-a$ and $1/2$. In a triangle $1/2-a<b+c<1/2$, so $c$
  lies in an interval of width at most $a$ and stays bounded below
  for small $\epsilon$. In either case the resulting reciprocal
  sum for that slot is $O(A+\log L/L)$, allowing for the change
  between $\log n$ and $L$. In a star the weights themselves are
  $O(A)$. The other free slots have reciprocal sums
  $O(1+|\log A|)$ since their primes are at least $p_1$.
  By (6), partial summation gives an upper limit
  $O(\epsilon(1+|\log\epsilon|)^2)$. This also allows the removal
  of the marking restriction for these lengths, since every marked
  neighbor has a prime of exponent $o(1)$.

These arguments work for the larger intervals described at the end of
[the preceding Section 6](BALANCED_TRANSFER.md#a-larger-saving-in-the-boundary-estimate)
as well.

## 5. Bound a nonnegative error on each anchor sign

For either ordered simplex use the measure
$$
 d\nu_j=\frac{dx_1\cdots dx_{j-1}}{x_1\cdots x_j},\qquad
 x_j=1-\sum_{i<j}x_i .
$$
For a nonnegative bounded piecewise continuous error $g$ used above,
the two estimates needed are
$$
 \begin{aligned}
 \langle (u_*)_+\,v^2 g\rangle&\le (5/6)\int g\,d\nu_j+o(1),\\
 \langle (-u_*)_+\,v^2 g\rangle&\le (4/5)\int g\,d\nu_j+o(1).
 \end{aligned}                                                \tag{7}
$$
Here $g$ includes the relevant neighbor type. First restrict to
$x_1\ge\epsilon$ and work on fixed small boxes of the ordered
coordinates. By the prime number theorem the mass before the gap
test in units $X/L$ tends to $\int g\,d\nu_j$. Indeed, fixing
the first $j-1$ factors, the final prime count contributes the
reciprocal of their product and $1/x_j$. Summing their reciprocals
gives the other $dx_i/x_i$. Boxes meeting a boundary can be covered
by larger boxes then sent to zero in measure. Section 4 allows passage
to $\epsilon\downarrow0$.

**Sieve direction.** Use these three- or four-factor integers $n$ as
the distribution sequence, sieving $m=n\pm2$. The least prime of $n$
provides a Siegel–Walfisz slot of exponent between $\epsilon-o(1)$
and $1/3$. The coefficient of the complementary product specifies
its remaining ordered prime factors in their boxes. For the separation
of the ordering test and the modulus groups use the
[distribution argument](LARGEST_PRIME.md#proof-of-the-distribution-claim)
and [Pascadi, Propositions 4.4, 5.2 and 5.5](https://arxiv.org/pdf/2505.00653#page=20).
The argument uses fixed margins, sent to zero after $X\to\infty$.
On a fixed box, removing sieve primes dividing $n$ in a principal
weight changes the normalized estimates by $o(1)$. Indeed each
of these at most four primes is $\ge X^{\epsilon/2}$ and terms
containing one cost its reciprocal times at most fixed log powers.
The unit condition on a prescribed prime divisor of $m$ can likewise
be removed. The odd sieve product to $X^z$ is
$(1+o(1))2C_2 e^{-\gamma}/(zL)$.

On the positive row bound $u_*\le1/4$ and sieve $m$ through
$X^{1/5}$ at level tending to $X^{3/5}$ from below. The upper
Rosser support is the odd-position cube support of Proposition 5.2.
The linear sieve parameter tends to 3. Using
$e^{-\gamma}F_{\rm sieve}(s)=2/s$ for $1\le s\le3$ gives
$(1/4)(2/(3/5))=5/6$.

On the negative row prescribe $p\mid m$ with exponent
$w=\log p/L\in[\eta,1/5]$, first fixing $\eta>0$. Sieve the
cofactor, omitting $p$ from the sieve. Take total level approaching
$\theta=(1+w)/2$ on $p$ times the sieve modulus. Use residual
level approaching $\theta-w$ and sieve through its cube root.
For a box in $w$ use a common lower level with a fixed small loss,
then let the mesh and loss tend to zero.

Here the largest sieve prime may exceed $p$. To check the support
in [Proposition 5.5](https://arxiv.org/pdf/2505.00653#page=28),
first put $p$ at the front of the descending upper Rosser list.
Its square test holds since $2w<\theta$. Each remaining square
test follows from the residual cube tests. At even positions in
the residual list use the preceding odd-position test and descent.
Now sort $p$ into position. Exchanging adjacent exponents
$a<b$ decreases the maximum of the two relevant prefix tests
from $a+2b$ to $\max(2b,b+2a)$ after removing their common prefix.
Thus sorting preserves the required support. The largest exponent
$t$ is at least $w$ and at most $1/5$. Hence
$\min((1+t)/2,1-3t/2)\ge\theta$ as required.
Keep $p$ as a distinguished slot when grouping the modulus.
The [block separation](LARGEST_PRIME.md#keeping-an-unbounded-number-of-factors)
uses a small-slot threshold below $\eta$ and checks the residual
Rosser tests with this slot deleted. Its position has only boundedly
many possibilities for fixed $\eta$.

The sieve again has parameter 3. The factor $1/(p-1)$ in the
principal sum gives $dw/w$, and the weight is at most $w(1-w)$.
Consequently the upper constant is
$$
 \int_0^{1/5}\frac{2w(1-w)}{(1-w)/2}\,\frac{dw}{w}=\frac45.
$$
The initial $w<\eta$ costs $O(\eta)+o(1)$ on a fixed interior box
by the progression argument in (6). Take $\eta\downarrow0$ before
removing the cutoff on $x_1$.

As a check, using only ordinary bilinear distribution at level
approaching $1/2$ gives constants $1$ and
$\int_0^{1/5}2(1-w)/(1/2-w)\,dw=0.4+\log(5/3)<1$.
The same calculations below would give absolute error less than
$0.004257+o(1)$ in (1) with this weaker input.

## 6. Integral bounds and verification

[The bounds script](checks/short_pairs_bound.py) gives the following
outward upper bounds on the integrals in (7). No factor for unordered
permutations is needed.

| Error | Triple | Star | Triangle |
|---|---:|---:|---:|
| $\lambda R-P$ in (4) | 0.04833228 | 0.02549407 | 0.11815883 |
| $e$ in (5) | 0.00170989 | 0 | 0.00254655 |

Thus the cost in (4) is at most $0.8$ times the first row sum,
below $0.1536$. For (5) the upper cost is at most
$0.8(0.00170989)+(5/6)(0.00254655)<0.003491$ and the lower cost
interchanges the multipliers, giving less than $0.003463$.
This proves (1).

Here are the changes of variables for reproducing the constants.
All free parameters run over $[0,1]$. In each case put $a=xb$.

* On triples $b$ runs from $1/(2(1+x))$ to $1/(2+x)$.
  Write $H=2(1+x)(2+x)$, $b=(2+x+xz)/H$ and $c=1-a-b$.
  The density in $x,z$ is $1/(Hbc)$.
* In a star write $y=(1-x)v_0$, $q=3+x+y$, $b=z/q$,
  $d=(1-a-b+by)/2$, $c=1-a-b-d$. Indeed $y=(d-c)/b$
  runs up to $1-x$ by the star condition, and $c\ge b$ gives
  the bound on $b$. The density in $x,v_0,z$ is
  $(1-x)/(2qxcd)$. The deficit $2a(1/4-a)$ removes the apparent
  singularity.
* In a triangle write $y=(1/2-d)/a$, $q=2+x-xy$,
  $b=z/(2q)$, $d=1/2-ay$ and $c=1-a-b-d$. The triangular condition
  gives $y\le1$ and $c\ge b$ gives the bound on $b$.
  The density in $x,y,z$ is $1/(2qcd)$.

After these substitutions the functions are nonnegative rational
functions $P_0/Q_0$ or the minimum of two such functions with the
same denominator. The code factors $Q_0$ into positive functions
affine in each coordinate separately. Their extrema over a cell
occur at vertices. With $0<l\le Q_0\le h$ from these extrema,
integrate the pointwise upper bound
$$
      P_0/Q_0\le ((l+h)P_0-P_0Q_0)/(lh).
$$
For the minimum take the smaller **cell integral** of the two bounds.
The degrees of the polynomial numerators in each coordinate are at
most 9 for triples and 5 for four factors. Integrating a tensor
Lagrange basis gives the exact cell means using integer matrices
with a common denominator. Round up at scale $10^{12}$ in each
cell. Only the displayed decimals in the program use floating point.

### Finite checks

[ShortPairs.lean](BitstringSieve/ShortPairs.lean) checks the finite
log-coordinate algebra, the slope endpoints, the signed comparison,
the closest-pair replacement and the final implication with explicit
error hypotheses. The analytic sieve estimates, boundary argument
and integral certification are outside Lean.

[The direct check](checks/short_pairs.py) starts from the original
divisor convolution and independently checks (3), both slope bounds
and the signed regrouping (5). For comparability with the previous
experiment it uses the original semiprime weight $u$, the endpoint
$\max(\sqrt X,\lfloor X^{1000/3501}\rfloor^3)$, the sharp cut
$\sqrt n$ and the finite singular series. The table restricts to
squarefree balanced neighbors of length three or four, with no
marking cut. Up and down are the two nonnegative sides of the
error in (5). All entries include the sign of the anchor before
the error terms are separated.

| $X$ | Triple | Star | Triangle | $\mathcal C$ | Up | Down |
|---:|---:|---:|---:|---:|---:|---:|
| $10^5$ | 0.01648944 | −0.00248129 | −0.00512034 | 0.00892133 | 0.00016038 | 0.00019390 |
| $10^6$ | 0.01680990 | −0.00324231 | −0.00642531 | 0.00715767 | 0.00023060 | 0.00024599 |
| $10^7$ | 0.01641154 | −0.00355787 | −0.00641569 | 0.00643912 | 0.00029804 | 0.00029919 |
| $10^8$ | 0.01784775 | −0.00393313 | −0.00675582 | 0.00715778 | 0.00033616 | 0.00033513 |

At $10^8$ the four-factor terms offset about 60% of the triple
term. The near equality of the last two columns is much stronger
than the proved error bound. Neither observed cancellation is a
uniform frequency estimate.

~~~sh
python checks/short_pairs_bound.py
python checks/short_pairs.py 100000 1000000 10000000 100000000
~~~

## 7. A reference value for the cancellation

Equation (3) gives an exactly integrable comparison. Use the product
of the individual factor measures, as in the
[earlier comparison model](FIFTH_ROOT.md#a-model-and-a-change-of-pairing),
here allowing the full signed semiprime range. The anchor mass under
this measure is $M=0.295-1000/3501$. This calculation concerns the
product measure only.

Write $x,y$ for the log exponents of the two primes of $h$ in (3),
$z=1-x-y$ and
$$
     \mathcal D=\{0<x,y<1/2,\ x+y>1/2\}.
$$
For triples the remaining prime has exponent $z$. For four factors
the remaining pair has exponents $a,z-a$ with $0<a<z$.
All these primes satisfy the balanced condition automatically.
Using ordered slots and dividing by $2!$ for each unordered pair,
the unsigned masses of the two entries of (3) are
$$
 \begin{aligned}
 I_3&=\frac12\int_{\mathcal D}\frac{2xy}{xyz}\,dx\,dy=\frac12,\\
 I_4&=\frac14\int_{\mathcal D}\int_0^z
            \frac{2a(z-a)}{xy\,a(z-a)}\,da\,dx\,dy
     =\frac12\int_{\mathcal D}\frac{1-x-y}{xy}\,dx\,dy
     =\frac{\pi^2}{12}-\frac12 .
 \end{aligned}
$$
In the first integral the available interval in $x$ for given $z$
has length $z$. In the second, the integral of $1/(xy)$ is
$\int_0^1-\log(1-t)\,dt/t=\pi^2/6$ by the positive power series,
and each of $1/x,1/y$ integrates to $1/2$. This also verifies
integrability at the small-prime edges.

Thus the product model cancels a fraction $I_4/I_3=\pi^2/6-1$
of the triple weight. It predicts a **positive** signed sum
$M(1-\pi^2/12)=0.00166300875\ldots$ for these two lengths.
Complete cancellation would overshoot this benchmark.

To state the outstanding comparison without assuming the model,
let $D_3$ be the actual signed triple sum minus $M I_3$, and $D_4$
the actual signed sum of the **magnitude of the local four-factor
weight** minus $M I_4$. In both definitions retain the sign of
$u_*$ and the factor $v^2$. The new unknown in (3) is $D_3-D_4$,
so the original (10) is equivalent up to $o(1)$ to
$$
 J-2H_0-16K-S+16(Z_{\ge5}+D_3-D_4)
 \le 1.361138-16M(1-\pi^2/12)+o(1).
$$
The constant on the right is $1.3345298599\ldots$. This centering
does not require either discrepancy to vanish. In particular,
similarity of the observed percentage to the reference percentage
does not prove an estimate for their difference.

### What remains

The obstacle in (2) is a signed count. The logarithmic gap between
the two selected factors has been paid for. Their product still
has to occur with the required third prime, or with a fourth prime
and the opposite sign, at a distance of two from the prescribed
semiprime. The two regions occupy different ranges of $s+r$,
so there is no pointwise pairing at fixed $(s,r)$. Formula (3)
allows a different comparison at fixed long divisor $h$, where
one must distinguish a prime cofactor from a semiprime cofactor
without losing the weight of $m=hr\mp2$. Lengths five and above
also need their own signed estimate. Their total has not been
discarded in (1) or (2).

The [next comparison](LONG_COFACTOR.md) keeps the common divisor
$h$ fixed inside the absolute value. It enlarges the anchor row
to include explicitly restricted composite quotients, proves
a lower bound for overlap there and identifies the remaining
signed difference.
