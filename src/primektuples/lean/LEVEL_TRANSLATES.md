# Translations of the weight on the regular quartic levels

The [quartic-fibre study](QUARTIC_FIBRES.md#1-setting-and-result)
reduces the fixed-gap question to a signed correlation over
the level $r$. A bound on the number of contributing levels
leaves room for a bias spread across the whole field. Here
we use cancellation to remove a part of the trace function
on **all** levels, keeping the gap fixed.

The part we can remove consists of averages on consecutive
blocks in any arithmetic ordering of the field. We may first
divide out a quadratic phase and restore it after averaging.
The step, phase and partition may be chosen separately for
each denominator pair, even after looking at the data. As
soon as the minimum block length grows, the removed part
contributes $o(1/K)$ to the original signed mean. A second
result gives a power saving for averages of bounded products
at three other terms of an arithmetic progression.

**The unrestricted signed estimate at gap two is still open.**
Section 6 gives an equivalent question about the fluctuations
left within the blocks.

## 1. The correlation and the new estimates

Write $J=K^2$, $p\asymp K^4$ prime, $I=[K,2K)\cap\mathbb Z$,
$M=1080$ and $h\in\mathbb F_p^\times$. The main case is $h=2$.
Use the [previous ordered pairs and triples](GAP_AVERAGES.md#1-statements),
$$
 \mathcal P=\{J<d,e\le2J:(d,e)=(de,Mp)=1\},\qquad
 \mathcal J_{de}=\{1\le j\le J:(j,de)=1\},\qquad
 N=\sum_{\mathcal P}|\mathcal J_{de}|\asymp J^3 .
$$
We take $p>J$. With $e_p(x)=\exp(2\pi i x/p)$ put
$$
 f(s)=p^{-1/2}\sum_{a\bmod p}^*e_p(a+s/a),\qquad
 W_{de,h}(r)=\frac1K\sum_{j\in\mathcal J_{de}} f(hjr).
$$
Recall the [six-dimensional traces](QUARTIC_FIBRES.md#42-six-dimensions-remain-after-the-boundary).
Take distinct rows and distinct columns in $I$, and let $\mathbf c$
be the four corner values of $(dy-ex)/(M(de)^2)$. At a regular
level $r\ne0$, $\tau_{\mathbf c}(r)$ is the number of points of
$\sum X_i=1$, $\sum c_i/X_i=r$ with all $X_i\ne0$, minus
$p^2-4p+11$, divided by $p$. Set
$$
 Y_{de}(r)=\frac{\sqrt p}{K^4}
             \sum_{\text{distinct ordered rectangles}}
                 \mathbf1_{r\ {\rm regular}}\tau_{\mathbf c}(r),
 \qquad Y_{de}(0)=0.
$$
Write $(U,V)=p^{-1}\sum_r U(r)\overline{V(r)}$ and use
normalized norms in $r$. Denote the sum over $\mathcal P$
divided by $J^2$ by $\mathcal D$. The [earlier reduction (2)](QUARTIC_FIBRES.md#1-setting-and-result)
for the signed distinct mean is
$$
 S_h=\frac{J^3}{NK}\mathcal D(Y_{de},W_{de,h})+O(K^{-2}),
 \qquad \mathcal D\|Y_{de}\|_2^2\ll1.                         \tag{1}
$$
This is where we use the earlier geometric proof. The
estimates below for $W$ itself do not require it.

### 1.1 Translation with a linear phase

Fix a pair and write $m=de$, $W=W_{de,h}$. Define its
ambiguity function (the correlation with a translate
multiplied by a linear phase) by
$$
           A(s,\xi)=\mathbb E_r W(r+s)\overline{W(r)}e_p(-\xi r).
$$
We prove, uniformly in the denominator pair and in $h$,
$$
 \boxed{\begin{aligned}
           A(0,0)&=\|W\|_2^2\le1,\\
    \max_{s\ne0}|A(s,0)|&\ll(\log p)^{-1/2+o(1)},\\
    \max_{s,\ \xi\ne0}|A(s,\xi)|&\ll_\epsilon p^{-1/4+\epsilon}.
 \end{aligned}}                                               \tag{2}
$$
The second line uses [Bourgain and Garaev, Theorem 5](https://arxiv.org/pdf/1309.1124#page=4).
The last follows from an integer product count. Keeping the
test $(j,m)=1$ in both estimates matters for the sample.

### 1.2 Removing block averages at a fixed gap

Choose a cyclic ordering $r_i=r_0+i v$ with $v\ne0$, and
partition it into consecutive blocks of lengths at least
$H$, $1\le H\le p$. Fix a phase
$\phi(r)=e_p(\alpha r^2+\beta r)$. For the block $B$ containing
$r$, let
$$
         (P U)(r)=\phi(r)\frac1{|B|}
                         \sum_{z\in B}\overline{\phi(z)}\,U(z).
$$
This is an orthogonal projection. It uses one phase on all
blocks of a given pair. We will show
$$
 \boxed{\displaystyle
       \|P W\|_2\ll \frac{\log(2H)}{\sqrt H}
                 +(\log p)^{-1/4+o(1)} .}                    \tag{3}
$$
If $\alpha\ne0$ the second term may be replaced by
$O_\epsilon(p^{-1/8+\epsilon})$. This is a uniform statement
about projections, so it allows data-dependent choices.

For any collection of these projections $P_{de}$, write
$Y^\circ=(1-P_{de})Y_{de}$ and $W^\circ=(1-P_{de})W_{de,h}$.
By orthogonality the error in replacing the inner product in
(1) by $(Y^\circ,W^\circ)$ is precisely $(P_{de}Y_{de},P_{de}W_{de,h})$
before averaging. Even with absolute values per pair,
$$
 \mathcal D\,|(P_{de}Y_{de},P_{de}W_{de,h})|
       \ll \frac{\log(2H)}{\sqrt H}+(\log p)^{-1/4+o(1)}       \tag{4}
$$
by (1), (3) and Cauchy. With no phase, this controls
the product of the two means in each block. What remains
is their covariance within the blocks.

## 2. Inverse frequencies and their differences

Use $\widehat W(\eta)=\mathbb E_r W(r)e_p(-\eta r)$.
For $a\mid m$, $a\le J$ write
$$
 W_a(r)=\frac1K\sum_{k\le J/a} f(hakr),\qquad
 b_a(n)=\frac1{K\sqrt p}\sum_{k\le J/a}e_p(nk).
$$
As in [the earlier completion (17)](QUARTIC_FIBRES.md#62-completing-the-short-kloosterman-sum),
$$
      W=\sum_{a\mid m,\ a\le J}\mu(a)W_a,\qquad
      W_a(r)=\sum_{n\ne0} b_a(n)e_p(har/n).                   \tag{5}
$$
All $n$ are represented in $[-(p-1)/2,(p-1)/2]$. In
particular, $\widehat W(0)=0$. From the original expression
for $W$, for $\eta\ne0$,
$$
      \widehat W(\eta)=\frac1{K\sqrt p}
                    \sum_{j\in\mathcal J_{de}} e_p(hj/\eta).
$$
Thus $\|\widehat W\|_\infty\ll p^{-1/4}$. Orthogonality in
$h/\eta$ gives $\|W\|_2^2=|\mathcal J_{de}|/J-|\mathcal J_{de}|^2/(Jp)$
and similarly $\|W_a\|_2^2\le1/a$. Finally
$$
 A(s,\xi)=\sum_\eta\widehat W(\eta)
          \overline{\widehat W(\eta-\xi)}e_p(s\eta).           \tag{6}
$$

### 2.1 Nonzero $\xi$

Fix two divisors $a,b$ in (5) and two dyadic blocks
$L/2<|x|\le L$, $R/2<|y|\le R$ with $L,R\le p$.
The corresponding frequency pairs in (6) require
$$
                ha/x-hb/y=\xi,\qquad
                xy=(h/\xi)(ay-bx)\pmod p.                    \tag{7}
$$
We claim their number is
$$
       \ll_\epsilon p^\epsilon
             \left(1+\sqrt{LR(aR+bL)/p}\right).               \tag{8}
$$
For $1\le Q<p$, choose by pigeonhole $1\le q\le Q$ and an
integer $u\equiv qh/\xi\bmod p$ with $|u|\le p/Q$.
Lift the equation to the integers and factor,
$$
      qxy-u(ay-bx)=kp,\qquad
           (qx-ua)(qy+ub)=qkp-u^2ab.
$$
The product is nonzero modulo $p$ and of polynomial size.
Each $k$ therefore gives $O_\epsilon(p^\epsilon)$ possibilities.
There are $O(1+QLR/p+(aR+bL)/Q)$ choices of $k$.
Take $Q$ comparable with $\sqrt{p(aR+bL)/(LR)}$, which lies
between one and $p$ for large $p$ since $a,b\le J$ and
$1\le L,R\le p$. This proves (8).

Put $X=\min(1/a,J/L)$ and $Z=\min(1/b,J/R)$.
The geometric sum gives $|b_a(x)b_b(y)|\ll XZ/J$.
Now
$$
 X^2 Z^2 LR(aR+bL)
    =(LX)(RZ)\big((aX)(RZ)+(bZ)(LX)\big)\le2J^3 .
$$
So the weighted bound from (8) is
$O_\epsilon(p^\epsilon(J^{-1}+\sqrt{J/p}))$ independently
of both divisors and both lengths. Summing the blocks and
divisor pairs costs $p^{o(1)}$ since $m\le4J^2$. This proves
the third line of (2) without cancellation in $e_p(s\eta)$.

## 3. Equal frequencies and a nonzero translation

The argument for $\xi=0$ must exploit $e_p(s\eta)$.
For a fixed sufficiently small $c_0>0$ we use
[Bourgain and Garaev, Theorem 5](https://arxiv.org/pdf/1309.1124#page=4)
in the form
$$
 \left|\sum_{k\le T} e_p(B/k)\right|\ll T\,\Delta_p,\qquad
 \Delta_p=(\log p)^{-1/2}(\log\log p)^{O(1)},                 \tag{9}
$$
for $B\ne0$, $p^{c_0}<T<p$. We can take $c_0<1/8$.
The theorem applies to positive initial intervals. Prefix
differences and negation will suffice below.

### 3.1 Cutting the divisor and frequency ranges

In (5) discard $a>p^{1/16}$ and $|n|>p^{5/8}$. The first
discard has $L^2$ norm at most $\tau(m)p^{-1/32}$ by
$\|W_a\|_2\le a^{-1/2}$. For each remaining $a$ the second
has squared norm
$$
           \ll \sum_{n>p^{5/8}} J/n^2\ll p^{-1/8}
$$
by the geometric sum and Parseval. Thus the total change in
$W$ in $L^2$ is at most $p^{-1/32+o(1)}$. As $\|W\|_2\le1$,
the change in any correlation is of the same order.

An equal-frequency pair $ha/x=hb/y$ in the retained ranges
satisfies $bx=ay$ in the integers, since the absolute
difference is at most $2p^{11/16}<p$. Hence with $g=(a,b)$,
$$
               x=(a/g)k,\qquad y=(b/g)k,\qquad
                    \eta=hg/k .
$$
For each divisor pair $k$ lies in a symmetric interval
with zero deleted. The phase is $e_p(shg/k)$ with nonzero
numerator for every $s\ne0$.

### 3.2 Smooth weights and the greatest common divisor

Set $V=gp/J$ and
$$
 F_a(z)=\frac aJ\sum_{l\le J/a}\exp(2\pi i a z l/(gp)),
$$
and similarly for $b$ with the **same** $g,V$. The contribution
of this divisor pair, up to its Möbius sign, is
$$
  \frac{J}{pab}
    \sum_{0<|k|\le T_{a,b}} F_a(k)\overline{F_b(k)}e_p(shg/k).
                                                                    \tag{10}
$$
On the retained real range
$$
 |F_a(z)|\ll\min(1,V/|z|),\qquad
 |F'_a(z)|\ll V^{-1}\min(1,V/|z|).
$$
Indeed $|az/(gp)|\le p^{-3/8}$ and the first estimate
is the geometric-sum bound. For the derivative use partial
summation in $l$ to bound the sum weighted by $l$ by
$O((J/a)\min(J/a,gp/(a|z|)))$. These estimates hold also
for $b$.

The sum in (10) is $O(V\Delta_p\log\log p)$, as follows.

* On $0<k\le V$ the product weight has bounded size and
  bounded total variation. All prefixes up to $V$ cost
  $O(V\Delta_p)$ by (9) or trivially below $p^{c_0}$ since
  $V\gg p^{1/2}$. Apply partial summation.
* On $U<k\le2U$ with $V\le U\le V\log^2 p$, the supremum
  plus total variation of the product is $O(V/U)$. By (9)
  the cost is $O(V\Delta_p)$ per block. There are
  $O(\log\log p)$ such blocks. Either endpoint can be cut
  at the retained limit.
* Beyond $V\log^2p$ the product is absolutely summable
  with tail $O(V/\log^2 p)$. Negative $k$ give conjugate
  summands.

Multiplying by the prefactor in (10) leaves
$O(\Delta_p\log\log p/[a,b])$, where $[a,b]=ab/g$.
This denominator permits the logarithmic gain to survive
the coprimality restriction **uniformly**. For squarefree
divisors,
$$
      \sum_{a,b\mid m}\frac{|\mu(a)\mu(b)|}{[a,b]}
             =\prod_{\ell\mid m,\ \ell\ {\rm prime}}(1+3/\ell)
             \ll(\log\log p)^{O(1)} .
$$
For example split at $X=\log^2 p$. Larger primes contribute
$O(\log m/X)$ to the logarithm. For smaller primes,
$\sum_{\ell\le X}1/\ell\le \exp(1)\log\zeta(1+1/\log X)$
by the Euler product, and $\zeta(1+1/\log X)\le1+\log X$.
This proves the second line of (2).

## 4. Consequences of the translation estimates

### 4.1 How often can an alignment recur?

At each pair consider the functions
$$
              V_{s,\xi}(r)=W(r+s)e_p(\xi r).
$$
The absolute inner product of two such functions is an
ambiguity coefficient at the parameter difference. For any
$L$ distinct parameter pairs and any coefficients of modulus
one, the squared norm of the sum is at most
$L+L^2\rho$, with $\rho=(\log p)^{-1/2+o(1)}$ by (2).
If the $L$ modulations are distinct one can instead take
$\rho\ll_\epsilon p^{-1/4+\epsilon}$.

For any $U$, choose phases aligning its inner products.
Cauchy gives
$$
      \frac1L\sum_{(s,\xi)\ {\rm chosen}} |(U,V_{s,\xi})|
          \le\|U\|_2 \sqrt{L^{-1}+\rho}.                     \tag{11}
$$
In particular at fixed $h$ the mean over $\mathcal P$ of the
largest $L$ absolute correlations with $Y_{de}$, divided
by $L$, tends to zero whenever $L\to\infty$, by (1).
The choices of translation and modulation can vary with
the pair. The original correlation is at $(s,\xi)=(0,0)$,
and (11) allows it to be an isolated exception.

### 4.2 Proof for the actual block averages

To bound $\|P W\|_2$, remove the phase and write
$w=\overline\phi W$. We have for $t\ne0$
$$
    \big|\mathbb E_r w(r+t)\overline{w(r)}\big|
           =|A(t,2\alpha t)|\le\rho .
$$
Use the logarithmic $\rho$ above when $\alpha=0$ and the
power bound when $\alpha\ne0$, since $p$ is odd.
Let $T$ denote translation by the chosen step $v$ and
$B_k=k^{-1}\sum_{i=0}^{k-1}T^i$. Expanding the norm gives
$$
                 \|B_k w\|_2\le k^{-1/2}+\sqrt\rho
                       \quad(1\le k\le p).                    \tag{12}
$$
A unit vector $u$ constant on the blocks satisfies
$$
                 \|u-T^{-k}u\|_2\le2\sqrt{k/H}
                       \quad(1\le k\le H).                    \tag{13}
$$
Only $k$ terms per boundary can cross into another block.
Bound each squared difference by twice the sum of the two
squared values. Each block value is charged at most $4k$
times its square, while its contribution to the unnormalized
squared norm is at least $H$ times its square.

Use the identity $B_{2k}=(1+T^k)B_k/2$ with $k$ dyadic.
It gives
$$
 |(u,B_k w)-(u,B_{2k}w)|
   =\tfrac12|(u-T^{-k}u,B_k w)|
   \le H^{-1/2}+\sqrt{k\rho/H}.
$$
Sum up to the largest power of two at most $H$, using (12)
at the last scale. The second terms sum geometrically.
The bound for $|(u,w)|$ is
$O(\log(2H)/\sqrt H+\sqrt\rho)$. Taking the supremum over
the block-constant unit vectors proves (3). In particular
there is no loss proportional to the number of blocks.

## 5. A power saving for averages along progressions

The nonzero-modulation bound in (2) also gives
$$
                     \boxed{\|W\|_{U^3(\mathbb F_p)}
                                     \ll_\epsilon p^{-1/16+\epsilon}.} \tag{14}
$$
This part does not need (9). For the normalized Gowers norm
use the eight-vertex average
$$
  \|W\|_{U^3}^8
     =\mathbb E_{r,t_1,t_2,t_3}
         \prod_{\omega\in\{0,1\}^3}
             \mathcal C^{|\omega|} W(r+\omega\cdot\mathbf t),
$$
with $\mathcal C$ complex conjugation. Grouping by the first
difference $s=t_1$ and using Fourier orthogonality on the
other two gives
$$
              \|W\|_{U^3}^8=\mathbb E_s\sum_\xi |A(s,\xi)|^4. \tag{15}
$$
Indeed the parallelogram mean of any function is the sum
of fourth powers of its absolute Fourier coefficients, by
expansion. Here the function is $W(r+s)\overline{W(r)}$
up to conjugation. Also
$$
 \mathbb E_s\sum_\xi |A(s,\xi)|^2=\|W\|_2^4\le1,\qquad
 \mathbb E_s |A(s,0)|^2=\sum_\eta|\widehat W(\eta)|^4
                             \ll p^{-1/2}.
$$
The first is Parseval in $r$. The second follows from (6),
Parseval in $s$ and the supremum bound of Section 2.
In (15) the zero-modulation part costs $O(p^{-1/2})$ since
$|A|\le1$. For the rest bound two powers using (2) and
sum the other two by the first identity. This proves (14).

For arbitrary functions $F_1,F_2,F_3$ bounded by one, set
$$
            V(r)=\mathbb E_t F_1(r+t) F_2(r+2t) F_3(r+3t).
$$
Then
$$
                |(V,W)|\le \|W\|_{U^3}
                              \ll_\epsilon p^{-1/16+\epsilon}. \tag{16}
$$
For completeness apply Cauchy three times to the average
in $(r,t)$. At step $i=1,2,3$, average over translations
$(r,t)\mapsto(r-is,t+s)$ first. This leaves every surviving
copy of $F_i$ fixed. Drop their product, of magnitude at
most one, by Cauchy in the base variables and all previous
shifts, then expand the squared modulus. Translating one
of the two new shifts back to zero leaves the other uniform.
Thus each remaining factor and its conjugate occur at points
differing by this new translation. After all three steps
only the eight copies of $W$ remain, with differences
$-s_1,-2s_2,-3s_3$ independent and uniform for $p>3$.
This gives (16) with no boundedness hypothesis on $W$.

In (16) all three functions may be chosen using the
regular traces themselves. For example one can truncate
$Y_{de}$ at height one and take this truncated function
at all three positions. More generally let $V_{de}$ be
a linear combination of such progression averages with
sum of absolute coefficients at most $L$ per pair.
Replacing $Y_{de}$ by $Y_{de}-V_{de}$ changes the main
term of (1) by at most
$$
                     O_\epsilon(L K^{-5/4+\epsilon}).
$$
This controls an explicitly described class of functions.
We have no representation of the full trace average in
this class with sufficiently small coefficient sum.

## 6. The remaining correlation within blocks

Take $H=J=K^2$, step one and $\phi=1$. Partition the
representatives starting at zero into blocks of length $J$,
merging the final short remainder into the last full block.
Write $\overline Y_B,\overline W_B$ for the means on $B$.
Equations (1) and (4) yield, for **fixed** $h$,
$$
 \begin{aligned}
 S_h&=\frac{J^3}{NK}\mathcal D\left[
         \frac1p\sum_B\sum_{r\in B}
            (Y_{de}(r)-\overline Y_B)(W_{de,h}(r)-\overline W_B)
                                 \right]\\
    &\quad +O\left(K^{-1}(\log p)^{-1/4+o(1)}\right).          \tag{17}
 \end{aligned}
$$
In this real-valued formula the bars denote means only.
The block length could even grow arbitrarily slowly if
one only asks for an $o(K^{-1})$ error. For a nonzero
quadratic coefficient and $H=J$, the corresponding error
with the complex projections in Section 1.2 is
$O_\epsilon(K^{-3/2+\epsilon})$.

Since $N\asymp J^3$, the question $S_2=o(1/K)$ is equivalent
to an $o(1)$ bound for the averaged covariance in (17).
The covariance can also be written using only differences
within each block,
$$
 \sum_{r\in B}(Y(r)-\overline Y_B)(W(r)-\overline W_B)
    =\frac{1}{2|B|}\sum_{r,s\in B}
                 (Y(r)-Y(s))(W(r)-W(s)).
$$
The estimates on $W$ alone cannot settle this last step.
For instance $Y=W$ would have bounded mean square and
negligible block-mean contribution, but
$\mathcal D\|W\|_2^2=N/J^3+O(J/p)\asymp1$ by Section 2.
This example tests the limits of the bounds. The actual
$Y$ comes from the quartic point counts. The
[quartic monodromy argument](QUARTIC_MONODROMY.md) studies
differences of those counts at nearby regular levels. It
gives square-root cancellation for individual mixed differences
and estimates for the covariance on disjoint blocks with
restricted sums of rectangles. The full covariance and the
long signed tail for prime tuples remain open.

## 7. Numerical and formal checks

The [calculation](checks/level_translates.py) recovers the
point counts for every level using two ordinary Fourier
transforms. For each rectangle with scalar product function
$H_{\mathbf c}(t)=\prod_i f(tc_i)$ use
[the orbit identity (6)](QUARTIC_FIBRES.md#3-projective-orbits-and-the-zero-level).
The inverse Fourier transform of its count function
$P_{\mathbf c}(r)$, with positive phase and factor $1/p$,
at $u\ne0$ equals $\sum_t H_{\mathbf c}(t)e_p(-t/u)$.
At zero use $((p-1)^3-(p^2-3p+3))/p$ from the total count.
The forward transform gives the integer counts. To detect
extra nodes we take roots in a quadratic extension and test
which squared signed sums lie in the base field, removing
critical levels separately before averaging the rectangles.

Here are the [archived results](checks/level_translates.csv)
at $h=2$. All columns use the original sample normalization.
The regular column is the main term of (1), which excludes
the elliptic correction and the extra singular levels.
The last two columns add to the regular column before rounding.

| $K$ | $p$ | Signed $S_2$ | Regular | Block means | Within blocks |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 83 | 0.01077172 | 0.00020572 | 0.00292244 | −0.00271672 |
| 4 | 257 | −0.00425602 | −0.00400759 | −0.00400009 | −0.00000750 |
| 5 | 631 | −0.00152062 | −0.00007634 | 0.00045083 | −0.00052717 |
| 6 | 1297 | −0.00064238 | −0.00004041 | 0.00017081 | −0.00021122 |

The [tests](checks/test_level_translates.py) compare the
counts and extra nodes with the two-diagonal method, the
signed estimates with the earlier sample and (15) with a
direct eight-vertex sum. They also check the inverse spectrum,
integer lift, quadratic translation and the projection split.
The examples do not measure an asymptotic rate.

[MixedLevelTranslates.lean](BitstringSieve/MixedLevelTranslates.lean)
checks the finite shift and divisor identities, block weight
bounds, Gram inequalities, dyadic telescoping, projection
split and fourth-power estimate. The short reciprocal sum
input, the geometric reduction and the analytic arguments
are outside Lean. From this directory run

```text
python -B checks/level_translates.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```
