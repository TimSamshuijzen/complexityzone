# Prime squares in the Kloosterman rectangle

At the [previous transition](KLOOSTERMAN_BOXES.md) the scales are
$$
          X=K^{11},\quad H=R=K^6,\quad A=K^2,\quad B=K^4.
$$
The second moment there averages over $y\sim B$. What if the
entire interval in $y$ is replaced by **one prime square**?

There is still a power saving. The calculation at $p^2$ detects
a critical point modulo $p$ and then tests one more digit. For
example, changing one row of a rectangle by $17$ can change a
complete correlation modulo $17^2$ from $5\,953\,400$ to
$-413\,848$ even though all the critical points are preserved.
The exact signed formula is (4) below.

A second improvement concerns the average over $y$. In the
completion argument we can group columns by residue class and
keep the common divisors as weights. This avoids the cutoff on
the square part of the modulus. At the scales above the bounds
for the normalized second moment, up to $K^\epsilon$, are

| Range of $y$ | Bound |
| --- | ---: |
| One $y=p^2$ | $K^{-1/16}$ |
| One squarefree $y$ | $K^{-1/8}$ |
| All $y\sim B$ on average | $K^{-1/8}$ |
| Previous bound on average | $K^{-11/500}$ |

The prime-square rectangle estimate has an elementary proof.
For prime factors of exponent one we retain the
[finite-field estimate (8)](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
using [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4 in version 4](https://arxiv.org/pdf/2511.09459v4#page=14).
The joint estimate and the resulting step ranges use this preprint.

## 1. Consequences for the step

Keep $M=1080$, the gap $h=\pm2$, $m=p\ell$, $r=ce$,
$rt-ms=h$, $D=mr$ and the
[original weights, row cutoffs and centered tests](SHORT_LINES.md#1-statement).
As usual $m\sim H$ means $H<m\le 2H$. All exponent ranges
below are **strict**, with fixed parameters and a power saving
depending on their margins.

* For $0<\delta<16/169$ and some $\sigma>0$ the row sum satisfies
$$
       \boxed{\displaystyle
       \sum_p |S_p(D\le X^{1+\delta},g)|\ll X^{1-\sigma}.}       \tag{1}
$$
  A smaller upper cutoff is allowed. The sum over $c$ with its
  Möbius weight stays inside the absolute value.
* For the [count with interval suprema](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors)
  assume $X\ll HR\ll X^{1+\delta}$ and
  $\min(H,R)\ge X^{1/2-\xi}$ with $\xi>0$ sufficiently small.
  With separate absolute errors for each $m,c$ the count holds
  for $0<\delta<25/373$. With one fixed positive integer $c$
  it holds for $0<\delta<16/169$. Both statements allow primes
  or von Mangoldt weights with their respective comparison terms.
* With $c=1$, the [prescribed three-prime asymptotic (3)](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
  holds with the same leading constant for
$$
                        \frac12<\beta<\frac{23}{42}.            \tag{2}
$$
  This uses the comparable sizes directly. With all $c$ and
  separate absolute values the [comparable range](LOCAL_DENSITIES.md#62-comparable-sizes)
  remains $\beta<7/13$.

These improve on the [previous endpoints](KLOOSTERMAN_BOXES.md#1-results)
$1/11+1/2000$, $3/47+1/2000$ and $6/11+1/4000$, respectively.
The signed tail beyond (1) remains open.

## 2. A signed test at the second digit

Use $p$ locally for the prime in the modulus, independently of
the row prime. Recall
$$
 e_q(z)=\exp(2\pi i z/q),\qquad
 S_q(m,n)=\sum_{x\bmod q}^*e_q(mx+n\bar x),\qquad
 f_q(z)=q^{-1/2}S_q(1,z).
$$
A star requires units. The functions $f_q$ are real. For $I$
an interval of $P$ consecutive integers and independent uniform
draws with replacement write
$$
 T_q(u,v)=\mathbb E_{x_1,x_2,y_1,y_2\in I}
        \prod_{i,j=1}^2 f_q(ux_i+vy_j)
 =\mathbb E_{y_1,y_2}
    \left(\mathbb E_x f_q(ux+vy_1)f_q(ux+vy_2)\right)^2 .
$$
Let $\mathbf w$ consist of four independent rectangles. List
their sixteen corners as $(a_i,b_i)$ with repetitions, and put
$$
 C_q(\mathbf w)=\sum_{u,v\bmod q}^*\prod_{i=1}^{16}f_q(ua_i+vb_i).
 \qquad
 \sum_{u,v\bmod q}^* T_q(u,v)^4
             =\mathbb E_{\mathbf w\in I^{16}} C_q(\mathbf w).
$$

For an odd prime $p$ one has
$$
 f_{p^2}(z)=\sum_{\substack{r\bmod p^2\\r^2=z\bmod p^2}}^*
                       e_{p^2}(2r).                            \tag{3}
$$
Indeed, in the defining sum group the units over each nonzero
residue $x\bmod p$. Varying a chosen lift by $p\eta$ changes
the phase argument by $p\eta(1-z/x^2)$ modulo $p^2$.
The sum over $\eta$ vanishes unless $x^2=z\bmod p$. In that
case the unique root lift $r$ exists since $2x$ is a unit.
It gives $p$ identical terms with phase argument $2r$.
This also gives zero if $p\mid z$.

Take $c$ in a set consisting of $1$ and one nonsquare unit
modulo $p$. Parametrize
$$
          (u,v)=(c b^2,c b^2 t),\qquad b,t\in(\mathbb Z/p^2)^\times .
$$
Each unit pair occurs twice. For $t=t_0+p\tau$, $1\le t_0<p$,
choose signed unit roots $R_i$ and put
$$
  R_i^2=c(a_i+t_0 b_i)\bmod p^2,\qquad
  D_i=\frac{c b_i}{2R_i}\bmod p,\qquad
  S=\sum_i R_i,\qquad D_*=\sum_i D_i .
$$
If any root is absent there is no contribution. The lifted
roots before multiplication by $b$ are $R_i+p\tau D_i$.
Count choices of $c,t_0$ and all sixteen signs, even when
some corners coincide. Write

* $E$ for the number with $S=0\bmod p$ and $D_*=0\bmod p$,
* $L$ for the subset with $S=0\bmod p^2$.

Then
$$
           \boxed{\displaystyle C_{p^2}(\mathbf w)
                         =\frac{p^3 L-p^2 E}{2}.}               \tag{4}
$$
Indeed summing $e_{p^2}(2b(S+p\tau D_*))$ over unit $b$ gives
$$
       p^2\mathbf1_{S+p\tau D_*=0\bmod p^2}
                      -p\mathbf1_{S=0\bmod p}.
$$
When $p\mid S$ and $D_*\ne0$, precisely one $\tau$ works and
the two terms cancel after summing over $\tau$. The remaining
cases give (4). In particular $E$ depends only on the rectangle
coordinates modulo $p$. The extra test for $L$ is independent
of the choice of lift of $t_0$ on this critical set.

### 2.1 Exact cancellation in a single row digit

Fix a rectangle with $y_1\ne y_2\bmod p$. Vary just one of
its row coordinates by $p\eta$, keeping the other fifteen
coordinates fixed. Then
$$
      \sum_{\eta\bmod p} C_{p^2}(\mathbf w+p\eta\,\mathbf e)=0, \tag{4a}
$$
where $\mathbf e$ selects that row. The same holds for one
column if the rows differ modulo $p$.

Indeed for each critical choice in (4), the change in $S$ is
$$
        p\eta\,\frac c2\left(\frac1{R_1}+\frac1{R_2}\right)
                     \pmod {p^2}
$$
for the two roots in that row. The squares differ modulo $p$
since $t_0$ is a unit. Thus the coefficient of $p\eta$ is
nonzero modulo $p$. Exactly one digit gives $S=0\bmod p^2$.
The positive weight $p^3$ occurs once and the subtraction
$p^2$ occurs $p$ times. For a column there is an extra unit
$t_0$ in the coefficient.

### 2.2 What survives averaging every lift

Fix all sixteen coordinates modulo $p$ and independently
average their next digits. By (4a) the average is zero unless
**each** rectangle has equal rows and equal columns modulo $p$.
Write $(a_j,b_j)$ for the common corner of rectangle $j$ in
this remaining case. Let $N$ count the choices of $c,t_0$
for which all four $c(a_j+t_0 b_j)$ are nonzero squares
modulo $p$. The conditional mean of $C_{p^2}$ is exactly
$$
                         8p^2(p-1) N .                         \tag{4b}
$$
To see this take equal initial representatives within each
rectangle. For a critical choice the last digit of $S$ is
affine in the sixteen varying digits. If any coefficient is
nonzero we get the cancellation in (4a) by that coordinate.
For all coefficients to vanish, the signs of the four roots
in each rectangle must be opposite across every edge. Indeed
the sums of the two reciprocal roots in every row and column
must vanish. This leaves two alternating patterns per rectangle.
They automatically give $D_*=0$ and $S=0\bmod p^2$ for the
equal representatives, hence for every lift. The factor in
(4b) is $2^4(p^3-p^2)/2$.

For example, replace $I$ in $T_{p^2}$ by the full inverse
image of any nonempty set $A\subseteq\mathbb F_p$. Put
$n=|A|$ and let $n_{c,t}$ count the pairs $(a,b)\in A^2$
with $c(a+tb)$ a nonzero square. Averaging (4b) now gives
$$
      \sum_{u,v\bmod p^2}^*T_{p^2}(u,v)^4
             =\frac{8p^2(p-1)}{n^{16}}\sum_{c,t} n_{c,t}^4 ,
             \qquad t\in\mathbb F_p^\times .                   \tag{4c}
$$
For $A=\mathbb F_p$ each count is $p(p-1)/2$, so the moment
is $(p-1)^6/p^{10}$. An interval of length $\asymp\sqrt p$
has at most one representative of each residue for large $p$.
We need a different argument there.

## 3. Bounding the exceptional rectangles

For odd $p$, uniformly in the interval, we claim
$$
 \boxed{\displaystyle
 \sum_{u,v\bmod p^2}^*T_{p^2}(u,v)^4
  \ll p^3(1/p+1/P)+p^4(1/p+1/P)^4 .}                           \tag{5}
$$
In particular this is $O(p^{5/2})$ for $P\asymp\sqrt p$.
We prove a version that also works with other prime factors.

Call a condition on the sixteen coordinates modulo $p$ a
condition forcing $j$ coordinates if it is covered by a bounded
number of cases in which at least $j$ coordinates have boundedly
many possible values given the preceding ones. Use the same
order everywhere, all eight column coordinates first, then all
eight row coordinates, ending with the first row of the first
rectangle. All bounds on the number of cases and values are
absolute. We will show
$$
 |C_{p^2}|\ll p^3\mathbf1_{\mathcal E_1}
                  +p^4\mathbf1_{\mathcal E_4},                 \tag{6}
$$
where $\mathcal E_j$ forces $j$ coordinates. For the finitely
many primes below any fixed degree bound we may allow all values
at a forced position by increasing the absolute constant.

### 3.1 A critical point forces one coordinate

Take $\mathcal E_1$ to be the event $E>0$. Denote the last
row coordinate by $z$ and the two column coordinates in its
rectangle by $y,y'$. If $y=y'$ this already forces a column.
Otherwise fix the preceding fifteen coordinates and work over
$\overline{\mathbb F}_p$. After dividing the chosen roots by
$\sqrt c$, the two conditions defining $E$ are the vanishing
of a sum and its partial derivative in $T$ at $(z,t_0)$,
$$
 F(Z,T)=\sqrt{Z+yT}+\sqrt{Z+y'T}+G(T),\qquad F=F_T=0 .
$$
Here $G$ is the signed sum of the other fourteen roots.
All square roots have nonzero values, so the chosen branches
exist in formal power series around the point. In fact each
successive coefficient is determined by dividing by twice the
constant root. The first two roots $r,s$ at the point have
different squares since $t_0\ne0$ and $y\ne y'$. Hence
$G(t_0)=-(r+s)\ne0$ and $F_Z=(r+s)/(2rs)\ne0$.

Solving for the row coordinate on this branch gives
$$
 Z(T)=\frac{G(T)^2}{4}-\frac{(y+y')T}{2}
                   +\frac{(y-y')^2T^2}{4G(T)^2}.               \tag{7}
$$
Indeed the two roots have sum $-G$ and difference
$-(y-y')T/G$, recovering both specified roots at $t_0$.
Thus $F(Z(T),T)=0$, $Z(t_0)=z$, and differentiation gives
$Z'(t_0)=0$.

Here is why there are only $O(1)$ possible critical **values**
$z$, even if the slopes vary. Multiply
$$
        4G^2 Z-G^4+2(y+y')TG^2-(y-y')^2T^2
$$
over all $2^{14}$ sign choices for $G$. This gives a polynomial
$H(Z,T)$ of absolutely bounded degree, since the formal product
is even in each radical. It is nonzero. A factor with $G$
identically zero still has its last term, and every other
factor has a nonzero coefficient of $Z$.

Some irreducible factor $H_i$ of $H$ vanishes identically on
the formal branch (7), since the series ring is a domain.
Differentiating there shows $H_i(z,t_0)=\partial_T H_i(z,t_0)=0$.
If $\partial_T H_i$ is nonzero, the two polynomials are coprime.
Their resultant in $T$ is a nonzero polynomial in $Z$ of bounded
degree vanishing at $z$. Indeed its determinant has bounded
size and entries of bounded degree, and a common root makes the
specialized determinant singular. If $\partial_T H_i$ vanishes
identically, take $p>\deg H$ so that $H_i$ is independent of
$T$ and itself restricts $z$ to boundedly many values. This
proves the assertion for $\mathcal E_1$ without assuming the
sixteen linear forms are distinct.

### 3.2 Many slopes force four coordinates

A corner $(0,0)\bmod p$ makes (3) vanish, so exclude it.
Use the direction $[a_i:b_i]$ of each nonzero corner. If some
direction occurs exactly once, the number of possible slopes
$t_0$ in (4) is bounded. To see this, take the product
$$
        \prod_{\boldsymbol\varepsilon\in\{\pm1\}^{16}}
             \left(\sum_i\varepsilon_i\sqrt{a_i+b_iT}\right).
$$
It is a polynomial of bounded degree, and the slopes are among
its zeros. For a unique direction with $b_i\ne0$, near its
root put $T=-a_i/b_i+w^2$. Its radical has a nonzero term
linear in $w$, while every other radical is even in $w$.
Thus no factor is identically zero. If the unique direction is
constant, interchange the two axes and use $1/t_0$ instead.
The common scaling of the forms leaves the zero-sum condition
over the algebraic closure unchanged. With boundedly many
slopes (4) costs $O(p^3)$ on $\mathcal E_1$.

It remains to examine $\mathcal E_4$, where every direction
occurs at least twice. Call a rectangle bad if a column
coordinate is zero or its two column coordinates coincide.
Each of the $b$ bad rectangles forces a column coordinate.
There are $2(4-b)$ rows in the remaining good rectangles.

Record which row coordinates are zero, each such zero costing
a forced position. For a nonzero good row the two directions
are distinct, so the first corner has a mate in another row.
That mate has nonzero row and column coordinates. Record a
choice of mate and join the two rows by an edge. Each edge
fixes the ratio of the row coordinates by the already known
columns. In every connected component only the earliest row
can be free, since products of known ratios determine the
others in any revelation order. A component meeting a bad row
therefore forces at least as many positions as it has good
rows. A component consisting only of nonzero good rows has at
least two vertices and forces at least half of them. The
number of records is bounded. Counting also the zero rows,
we have at least $b+2(4-b)/2=4$ forced positions. The trivial
$O(p^4)$ bound on this event proves (6).

For a single prime each forced position costs $O(1/p+1/P)$
in the uniform interval average. This proves (5).

### 3.3 Combining prime and prime-square factors

For cubefree $q=q_1 q_2^2$ with $q_1,q_2$ squarefree and
coprime and $(q,M)=1$ we obtain
$$
 \boxed{\displaystyle
      \sum_{u,v\bmod q}^* T_q(u,v)^4
          \ll_\epsilon q^{1+\epsilon}(1+q/P^4)\,q_2^{1/2}.}    \tag{8}
$$
At modulus one use a single pair and the constant function one.
Otherwise put $s=\min(1/4,\log P/\log q)$. By CRT the complete
correlation $C_q$ factors over $p^\nu\parallel q$. The inverse
square of the cofactor multiplies both coefficients and
permutes the unit pairs locally.

Use the [previous counting argument](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors)
in the same coordinate order as in (6). At primes of exponent
one the algebraic exceptional sets there force two and four
coordinates, respectively. If the primes forcing a particular
coordinate have product $b$ and corresponding prime powers
have product $b_*$, the cost for specified residues is at most
$$
             1/b+1/P\le 2 b_*^{-s}
$$
since $b_*\le b^2$ and $b_*\le q$. Thus a condition modulo $p$
at a prime square saves $p^{-2s}$ per forced coordinate. All
bounded choices per prime together cost $O_\epsilon(q^\epsilon)$.
The local costs including these savings are at most constants
times
$$
 \begin{array}{ll}
 p+p^{3/2-2s}+p^{2-4s}\ll p^{2-4s} & (p\mid q_1),\\
 p^{3-2s}+p^{4-8s}\ll p^{4-8s+1/2} & (p\mid q_2).
 \end{array}
$$
Multiplying gives (8) since $q^{2-4s}=\max(q,q^2/P^4)$.

## 4. A weighted second moment

Return to the [corrected inverse sum](SELECTED_FREQUENCIES.md#2-a-second-moment-for-a-single-inverse)
with $d\sim A$, $y\sim B$, $AB\asymp R$, and numerators in an
interval $I\subseteq[K,2K]$ of length $P\asymp K$. Pad with
zero coefficients as necessary. For $(y,Mm)=1$ write
$$
 F_{m,y}=\sum_{\substack{d\sim A\\(d,Mm)=1}}\sum_{k\in I}
    \alpha_{y,d,k} e_{dy}(-hk\overline{Mm}),\qquad
 \alpha_{y,d,k}=a_{y,d,k} e_M(ku\overline{dy}),
$$
where $u$ is the fixed residue of the original line variable
$s\bmod M$. Here $|a_{y,d,k}|\le1$ and the coefficients are
independent of $m$. Set $F_{m,y}=0$ for excluded $y$. Take
all scales $A,B,H,K,R$ at least one and polynomial in $X$.
Define
$$
 \begin{aligned}
 J&=BA^2/H,\qquad
 \mathcal D=(1+B/A^2)(1/J+1/B)(1+B/K^4),\\
 y_2&=\prod_{p^2\parallel y}p,\qquad
 y_3=\prod_{\substack{p^v\parallel y\\v\ge3}}p^v,\qquad
 \mathcal Y(y)=y_3^5\left(y_2^{1/2}+\frac{y_2^3}{K^8}\right).
 \end{aligned}
$$
For each fixed $y\sim B$ we claim
$$
 \boxed{\displaystyle
 \frac1{HA^2}\sum_{m\sim H}|F_{m,y}|^2
 \ll_\epsilon X^\epsilon
 \left(\frac KA+\frac{K^3}{R}
      +(\mathcal D\mathcal Y(y))^{1/16}
                         \frac{K^2\sqrt{AR}}H\right).}          \tag{9}
$$
For the **joint** sum,
$$
 \boxed{\displaystyle
 \frac1{HBA^2}\sum_{y\sim B}\sum_{m\sim H}|F_{m,y}|^2
 \ll_\epsilon X^\epsilon
 \left(\frac KA+\frac{K^3}{R}
      +\mathcal D^{1/16}\frac{K^2\sqrt{AR}}H\right).}          \tag{10}
$$
Indeed $\mathcal Y^{1/16}\ll y_3^{5/16}y_2^{3/16}$ has bounded
mean. Count multiples of the possible $y_2^2 y_3$ and use
the convergent product with local factors
$1+p^{-2+3/16}+\sum_{v\ge3}p^{-11v/16}$.

At the scales in the introduction $J=K^2$,
$\mathcal D\asymp K^{-2}$ and $K^2\sqrt{AR}/H=1$.
For one $y=p^2$ we have $\mathcal Y\ll K$, giving the
$K^{-1/16+\epsilon}$ bound in the table. Only $q=1,p^2$
occur in its proof below, so this case avoids the
finite-field stratification input. The first absolute moment
normalized by $HBA$ is bounded by the square root of (10)
up to a constant by Cauchy–Schwarz.

### 4.1 A matrix inequality for residue classes

Let $f$ be the real $P$ by $P$ matrix with entries
$f_q(Uk+U'l)$ on $I^2$ and let $T=T_q(U,U')$. Suppose
$W_{kl}=a_l b_{k,l\bmod V}$, allowing arbitrary complex
coefficients. Then
$$
 \left|\mathbb E_{k,l} W_{kl} f_{kl}\right|
       \le V^{1/4}\left(\mathbb E_{k,l}|W_{kl}|^2\right)^{1/2}
                        T^{1/4}.                               \tag{11}
$$
To prove it, take the orthogonal projection $\Pi$ onto the span
of the vectors $(\overline{a_l}\mathbf1_{l=i\bmod V})_{l\in I}$
over all classes $i$. Its rank is at most $V$. In each row the
conjugate of the weight vector belongs to this subspace.
Cauchy–Schwarz bounds the unnormalized sum by the Frobenius
norm of $W$ times the square root of the total squared norm
of the projected rows of $f$. That total is
$$
 \operatorname{tr}(\Pi f^{\mathsf T} f)
        \le \sqrt V\,\|f^{\mathsf T}f\|_{\rm F}
        =\sqrt V\,P^2\sqrt T .
$$
This proves (11). The fourth root of the number of classes
and the mean square of the remaining factors will both matter.

### 4.2 Completion and the local factors

As in [the smooth completion (12)](KLOOSTERMAN_BOXES.md#51-complete-in-the-row-modulus),
majorize the interval in $m$ by a fixed smooth nonnegative
weight $w(m/H)$. For $L=ydd'$, $N=kd'-ld$ the summand after
expanding is
$$
 \alpha_{y,d,k}\overline{\alpha_{y,d',l}}
    \frac{H}{L}\sum_{j\in\mathbb Z}
           \widehat w(jH/L) S_L(j,-hN\bar M).                  \tag{12}
$$
Here $(L,M)=1$. At $j=0$ the $N=0$ pairs number
$O_\epsilon(X^\epsilon AK)$ by factoring $kd'$. For $N\ne0$
use $|S_L(0,-hN\bar M)|\le(hN,L)\ll AK$. Since $L\asymp AR$,
these give the first two terms of (9).

For $j\ne0$ keep **all** numerator pairs, including $N=0$.
Split $L=VqDD'$ into coprime factors as follows, using $D,D'$
as local moduli in this section only.

* In $q$ take all $p^m\parallel y$ with $m=1,2$ and
  $p\nmid dd'j$.
* In $D$ take the entire prime powers in $d$ coprime to $yd'$.
  In $D'$ do the same for $d'$ with $yd$.
* Put everything else in $V$.

For each factor $b$ with cofactor $c_b=L/b$ the normalized CRT
factor is
$$
          b^{-1/2} S_b(j\overline{c_b},-hN\overline{Mc_b}).
$$
At $q$ this gives $f_q(Uk+U'l)$ with unit coefficients
$$
       U=s d',\qquad U'=-s d,\qquad
              s=-hj\overline{M c_q^2}\pmod q .                 \tag{13}
$$
The factors at $D,D'$ depend only on $k,l$ respectively, even
if $j$ is a nonunit there. The last factor is periodic in $l$
modulo $V$. Thus their product with the two original coefficients
has the form required of $W$ in (11). By the
[Weil bound for Kloosterman sums](https://arxiv.org/pdf/1502.00769#page=1),
$$
      |W_{kl}|\ll_\epsilon X^\epsilon\sqrt{G},\qquad G=(j,L).
$$

There is a useful support restriction. Put
$$
            R_*=\prod_{\substack{p^2\parallel y,\ p\nmid dd'\\
                                      p\parallel j}}p .
$$
At each of these $p^2$ in $V$ the first Kloosterman argument is
divisible by $p$. Splitting off the last digit of the summation
variable as in (3) gives zero unless the second argument is
also divisible by $p$. Thus $R_*\mid N$. For each $k$ this
restricts $l$ to a single residue class modulo $R_*$, since
$(d,R_*)=1$. By (11) the absolute value of the average over
$k,l$ of the weighted normalized sum in (12) is at most
$$
     O_\epsilon(X^\epsilon W_* T_q(U,U')^{1/4}),\qquad
     W_*=V^{1/4}G^{1/2}(1/R_*+1/K)^{1/2}.                     \tag{14}
$$

### 4.3 Sampling with varying moduli

Use ranges $0<|j|\le Z$ with $Z=2^i J$, $i\ge0$. Ignore
empty ranges. Write $\langle\cdot\rangle$ for the sum over
$d,d'\sim A$ and these $j$, divided by $A^2 Z$, keeping the
unit tests. We prove uniformly for polynomial $Z\ge J$ that
$$
             \left\langle W_* T_q^{1/4}\right\rangle
                \ll_\epsilon X^\epsilon
                        (\mathcal Y\mathcal D)^{1/16}.          \tag{15}
$$
This suffices since $H/L\asymp 1/J$, $L\asymp AR$, and
$\widehat w$ is rapidly decreasing. More explicitly, on the
first range bound the transform by a constant and on successive
shells by $O_N(2^{-iN})$. Allow $2^i$ for the normalization,
then sum. Beyond a sufficiently large polynomial multiple of
$J$ the trivial bound and rapid decay suffice. The factor left
after division by $HA^2$ is $O(K^2\sqrt{AR}/H)$.

Let $q=q_1q_2^2$ as in (8) and set
$$
                    U_*=(d,d')\, (y/q)\, q_2^{1/2}.
$$
With $y$ fixed we have
$$
                 \left\langle T_q^4/U_*\right\rangle
                           \ll_\epsilon X^\epsilon\mathcal D.  \tag{16}
$$
Group by $q\mid y$ and a dyadic range $g\le(d,d')<2g$. Given
a sampled pair in (13), take one preimage $(d_0,d'_0,j_0)$
in this group. Every other preimage satisfies
$$
               d'd_0-dd'_0=n q,\qquad |n|\ll A^2/q .
$$
For each $n$ there are $O(g)$ solutions for $d,d'$ since the
progression steps are $\gg A/g$. Once $d,d'$ are fixed the
first equation of (13) determines $j\bmod q$. Hence the
multiplicity is $O(g(1+A^2/q)(1+Z/q))$, also valid at $q=1$.
Divide by $U_*$, apply (8) over all unit pairs and divide by
$A^2 Z$. The cost for this group, up to $X^\epsilon$, is
$$
        \frac qy(1+q/A^2)(1/Z+1/q)(1+q/K^4)\ll\mathcal D .
$$
There are only divisor and logarithmic losses. This proves
(16). Hölder now gives
$$
 \left\langle W_* T_q^{1/4}\right\rangle
 \le
 \left\langle (W_*^{16}U_*)^{1/15}\right\rangle^{15/16}
 \left\langle T_q^4/U_*\right\rangle^{1/16}.                    \tag{17}
$$

### 4.4 The arithmetic cost in the first factor

We show
$$
      \left\langle(W_*^{16}U_*)^{1/15}\right\rangle
                    \ll_\epsilon X^\epsilon\mathcal Y^{1/15}.   \tag{18}
$$
First estimate the mean with $W_*^{16}U_*$ replaced by
$$
             \mathcal A=V^4 G^8 U_* / R_*^{5/2}.
$$
At a prime $p$ write $m,x,z,n$ for the valuations of
$y,d,d',|j|$ respectively, $u=x+z$, $e=\min(x,z)$ and
$g=\min(n,m+u)$. The exponent relevant for the local sum is
$$
                    v_p(\mathcal A)-15(u+n),
$$
divided by $15$. Indeed the multiples in each of the three
independent ranges cost $p^{-x-z-n}$.

Here are the local bounds before division by $15$.

* For $m=0$ the weight is one if $u=0$ or if $u=1,n=0$.
  Otherwise the exponent is at most
  $4u+8g+e-15(u+n)\le-16$. The tails decrease at least
  linearly by $e\le u/2$, $g\le n$. The local factor is
  $1+O(p^{-16/15})$.
* For $m>0$ and $u=n=0$, the exponent is $0$ for $m=1$,
  $1/2$ for $m=2$, and $5m$ for $m\ge3$. The $1/2$ comes
  from $q_2^{1/2}$ in $U_*$.
* For $m>0$ and $u+n>0$ the entire power $p^{m+u}$ is in
  $V$. Before subtracting the $R_*$ correction the exponent is
$$
        5m+4u+8g+e-15(u+n)\le 5m-21u/2-7n .
$$
  For $m=1,2$ this is nonpositive except at $(m,u,n)=(2,0,1)$.
  There the exact exponent is $3$, and $p\mid R_*$ lowers
  it to $1/2$. For $m\ge3$ the bound already decreases from
  $5m$.

For precision about multiplying these estimates, record the
exact valuations at primes of $y$ and the nontrivial patterns
in the first case outside $y$. For a fixed record bound the
number of triples by counting multiples of the three products
specified by it. This costs $O(A^2 Z\prod p^{-u-n})$, with
one absolute constant, even for large products since $j\ne0$.
Ignore all exclusions in this upper bound. Summing over the
records is therefore bounded by the Euler product of the
listed sums, using a single term $1$ for unrecorded primes.
At primes dividing $y$ the geometric tails cost only a bounded
factor per prime. We get
$$
      \left\langle\mathcal A^{1/15}\right\rangle
          \ll_\epsilon X^\epsilon(y_3^5 y_2^{1/2})^{1/15}.
$$
Finally $R_*\mid y_2$ and
$$
          R_*^{5/2}(1/R_*+1/K)^8\ll 1+y_2^{5/2}/K^8 .
$$
Restoring this factor gives (18), hence (15), (9) and (10).

The two improvements can also be separated logically. For
(10) alone one can keep **all** exact squares of $y$ in $V$.
Use only the squarefree estimate for $q$ and omit the $R_*$
saving. The worst exponent at $m=2$ is now $10$ at $u=n=0$.
This gives the factor $(y_3^5 y_2^{10})^{1/16}$ in (9),
still of bounded mean since $2-10/16>1$. That version loses
the saving for an individual $y=p^2$. Including prime squares
in the rectangle and using their support in (14) is what
gives the stronger fixed-$y$ result.

## 5. From the moment to the new ranges

Use the [previous completion, coefficient separation and Vaughan grouping](SELECTED_FREQUENCIES.md#3-combining-the-estimates).
Set
$$
 \lambda=\log_X H,\quad \rho=\log_X R,\quad t=\lambda+\rho-1,
 \quad a=\log_X A,\quad k=\log_X K .
$$
Here $t,k$ denote exponents only. Work first with
$\lambda,\rho\ge1/2$, $0\le k\le t<1/10$ and put
$$
       C(k)=2\lambda-\rho-4k,\qquad
       E=\lambda-\rho+2t,\qquad F=t+\lambda/2 .
$$
We take $A$ to be the size of the factor independent of $m$.
Throughout $a\ge\rho/5$, so $k-a$ and $3k-\rho$ are strictly
negative. The earlier selected bound succeeds if $a<C(k)$.
For (10) the exponent of the last term multiplied by $16$ is
$$
 \begin{aligned}
 \mathcal L(a,k)={}&16\big(2k+(a+\rho)/2-\lambda\big)\\
 &+[\rho-3a]_++[\rho-a-4k]_+
                         -\min(\rho-a,a+\rho-\lambda).
 \end{aligned}                                                 \tag{19}
$$
Here $[x]_+=\max(0,x)$. This is increasing in both arguments.
Increasing $a$ by $b$ gains $8b$ in the first line and can
lose at most $(3+1+1)b$ in the second. Increasing $k$ by $b$
gains $32b$ and can lose at most $4b$. Thus we can test the
largest remaining factor and frequency together.

We recall the other [moment and free factor tests](SELECTED_FREQUENCIES.md#32-which-factor-sizes-work).
The centered fourth moment on an independent side needs
$B\ll H$, $2K<A$ and negative exponents
$$
       E-a,\quad 4t-\rho,\quad 2t+a-\rho,\quad
          2t+3a-\rho-\lambda,\quad 4t+2a-\rho-\lambda .         \tag{20}
$$
For $\rho/5\le a\le\rho/2$ it suffices that $a>E$.
The uncentered fourth moment on a shorter side of exponent
$b$ allows both coefficients to depend on $m$ and suffices
when $b>E$ and $4t<\rho-b$. For Vaughan cutoff $X^\nu$,
$\rho/5\le\nu\le\rho/3$, the free factor succeeds if
$F<\rho-\nu$ since $2t<\lambda$.

For (10) retain the real correction in the inverse phase.
For (20) separate it into the smooth transform so the inner
weight is a product in $d,k$ independent of $m,y$, as in
[the coefficient argument](SELECTED_FREQUENCIES.md#31-the-role-of-the-coefficients).
In (10) the outer coefficients may depend jointly on $m,y$.
Apply Cauchy after the cutoffs have been separated.

### 5.1 Original rows and fixed partner

For the [original Möbius cutoff](SELECTED_FREQUENCIES.md#4-original-row-weights)
both grouped factors can be made independent of $m$,
and $Y_p\le X^{0.285}<X^{2\rho/3}$ by a power margin.
For [one fixed partner](LOCAL_DENSITIES.md#62-comparable-sizes)
the phase for the absolute error depends only on $m$, and the
interval endpoints separate. In either case take the shorter
side as independent.

If $3\lambda+6t<4\rho$, choose $\nu=\rho/3$. Then
$F<2\rho/3$ and $a\ge\rho/3>E$, so the free and centered
estimates suffice. Otherwise
$$
                       \lambda\ge(4-2t)/7.                     \tag{21}
$$
Choose $\nu=\rho/5$, for which
$F-4\rho/5\le3t/2-3/20<0$. Use (20) for $a>E$ and the earlier
selected estimate for $a<C(k)$. This leaves
$C(t)\le C(k)\le a\le E$, implying $\lambda\le6t$. Then
$$
         \mathcal L(a,k)\le\mathcal L(E,t)=46t-8\lambda .
$$
Indeed $\rho-3E\le0$ by (21), $\rho-E-4t\le0$ by the same
bound and $t\ge1/11$ in this remaining case, and
$\rho-E=2-3\lambda\ge 2-18t>2t=E+\rho-\lambda$.
Using (21) the last exponent test is at most
$(338t-32)/7$, strictly negative for $t<16/169$.
For $\lambda=\rho=\beta$ use $t=2\beta-1$ directly.
The test becomes $84\beta-46<0$, giving (2).
For example at $\beta=23/42$ this test gives equality,
which explains the strict endpoint.

### 5.2 Separate errors for each pair

Keep the arbitrary phase on the side carrying $c$ as in
[the interval comparison argument](SELECTED_FREQUENCIES.md#5-separate-absolute-errors).
Use the factor free of $c$ as independent. For $c\le X^{\rho-\nu}$
this gives $\nu\le a\le\rho-\nu$ on the bilinear pieces.
For larger $c\le R^{3/4}$ take $d=e$ directly, so
$\rho/4\le a\le\nu$. Let $t<25/373$.

When $3\lambda+6t<4\rho$ take $\nu=\rho/3$ again.
For $a\le\rho/2$ apply (20) if $a>E$, and otherwise the
earlier selected estimate since $\lambda\ge1/2>6t$.
For $\rho/2\le a\le2\rho/3$ use the uncentered estimate on
the other side when $a>4t$, as $\rho-a\ge\rho/3>E$.
If $a\le4t$ use (20) on the longer independent side.
Here $B\ll H$ and $2K<A$, and all the exponents are negative.
In particular $2t+3a\le14t<1+t$ and $4t+2a\le12t<1+t$.

Otherwise (21) gives $2\rho/3\le F<3\rho/4$, where the upper
bound follows from $\rho\ge1/2$ and $t<25/373$. Choose
$\rho-\nu=F+\eta$ for a sufficiently small positive $\eta$,
so the free estimate saves and $a\le F+\eta$.
If $C(t)>F$ take $\eta<C(t)-F$ and use the earlier selected
bound. If $C(t)\le F$ we have
$$
 \mathcal L(F,t)=7+48t-37\lambda/2
                \le (373t-25)/7<0 .
$$
Indeed $\rho-3F\le0$ and $\rho-F\le F+\rho-\lambda$.
For the remaining positive part,
$\rho-F-4t=1-3\lambda/2-4t\le0$ follows from (21)
and $C(t)\le F$, which imply $t\ge3/47$.
Now take $\eta$ small enough to preserve strict negativity at
$F+\eta$. By (19) this covers the whole interval of factors.

### 5.3 Transfer and margins

These tests give open neighborhoods of success at every
limiting point. The cutoff is chosen at the outer scales,
before the bilinear factor size is known. For that cutoff
cover the compact intervals of possible factors and frequencies
by the strict tests. They still cover the intervals at nearby
outer scales by continuity. A finite cover of the compact
outer range for any fixed exponents inside the stated ranges
then gives uniform margins. In particular at equality in (21)
the second choice of cutoff works.

Take $\xi$ small enough, then the smoothing parameter and
finally the divisor losses small enough. This absorbs the
changes from fixed factors, smoothing and the slightly longer
frequency range as in the [earlier transfer](KLOOSTERMAN_BOXES.md#63-margins-and-transfer).
The [small partner and edge estimates](SELECTED_FREQUENCIES.md#41-completing-the-step-range)
apply to (1) since $16/169<1/10$. The comparison term vanishes
on the centered test. The [passage from prime powers to primes](DISTINGUISHED_PRIMES.md#62-unequal-sizes)
and [deduction of the three-prime count](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
are unchanged. This proves the claims of Section 1 with the
inputs indicated above. For any fixed $\delta$ in (1), the
remaining signed sum has $st<X^{1-\delta}$ in the original
line variables.

## 6. Checks and the next question

For $p=17$ take three copies of $(x_1,x_2,y_1,y_2)=(1,2,1,2)$
and a fourth rectangle $(z,2,1,2)$. The [lift calculation](checks/prime_squares.py)
counts signs by combining the two halves of the list of roots.

| $z$ | $E$ | $L$ | $C_{289}$ |
| ---: | ---: | ---: | ---: |
| 1 | 2864 | 2592 | 5953400 |
| 18 | 2864 | 0 | -413848 |
| 35 | 2864 | 6 | -399109 |

The [tests](checks/test_prime_squares.py) also sum over all
$272^2$ unit coefficient pairs directly, using a Fourier
transform of the defining inverse phase. They check (3),
(4), (4a), (4c), the matrix inequality, CRT factors, local costs
and the three exponent boundaries. For $I=[P,2P)$ with
$P=\lceil\sqrt p\rceil$,
some [complete fourth moments](checks/prime_squares.csv)
$M_4=\sum^*T_{p^2}^4$ are

| $p$ | $P$ | $M_4/p^2$ | $M_4/p^{5/2}$ |
| ---: | ---: | ---: | ---: |
| 7 | 3 | 18.5292 | 7.0034 |
| 13 | 4 | 25.6032 | 7.1010 |
| 17 | 5 | 16.9336 | 4.1070 |
| 29 | 6 | 23.6187 | 4.3859 |
| 37 | 7 | 19.4242 | 3.1933 |

These are small examples. They do not determine the exponent.
[MixedPrimeSquares.lean](BitstringSieve/MixedPrimeSquares.lean)
checks the algebra of the lifts, the cancellation of a varying
digit, the alternating sign condition, the three weights, the
two-root elimination, finite inequalities, local valuations
and exponent comparisons. The full character sums, exceptional
set argument, analytic estimates and prime-count transfer are
outside Lean. From the Lean directory run

```text
python -B checks/prime_squares.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

### 6.1 The sharp scale for short intervals

Can one get $M_4\ll_\epsilon p^{2+\epsilon}$ at
$P\asymp\sqrt p$? This would be sharp up to $p^\epsilon$.
Indeed the equal-column terms in the sum of squares give
$$
 T_{p^2}(u,v)\ge \frac1P
       \left(\mathbb E_{x,y\in I} f_{p^2}(ux+vy)^2\right)^2 .
$$
For uniform unit $u,v$ and fixed $x,y$ with at least one unit,
$ux+vy$ is a unit with probability at least $(p-2)/(p-1)$,
and is uniform on the units conditional on being one. On units
the mean of $f_{p^2}^2$ is one by (3), since the extra term
sums to $\sum_r^* e_{p^2}(4r)=0$. At most one element of $I$
is divisible by $p$ for large $p$. Averaging the fourth power
and applying Jensen gives $M_4\gg\varphi(p^2)^2/P^4\gg p^2$.

There is an equivalent counting problem. Outside $\mathcal E_4$
the number of critical choices is bounded, so the negative term
in (4) costs $O(p^2)$ there. On $\mathcal E_4$ the contribution
is already $O(p^2)$ by the four forced positions. Consequently
$$
       M_4=\frac{p^3}{2}\mathbb E_{\mathbf w\in I^{16}}
          \left[L(\mathbf w)\mathbf1_{\mathbf w\notin\mathcal E_4}\right]
                  +O(p^2).
$$
Thus the proposed upper bound is equivalent to a bound of
$O_\epsilon(p^{-1+\epsilon})$ on the displayed expectation.
The critical-value argument only gives $O(p^{-1/2})$ here.
It tests the first digit. The example above shows exactly
which further information the second digit can supply. A bound
at this scale would give the squarefree saving $K^{-1/8+\epsilon}$
for a single prime square in the opening example. Indeed in
that case one could omit $q_2^{1/2}$ in $U_*$ and divide by
$R_*^3$ in Section 4.4, since $R_*\le p\asymp K^2$ gives
$R_*^3(1/R_*+1/K)^8\ll1$.

The [column-ratio argument](COLUMN_RATIOS.md) answers this
question with $M_4\asymp p^2$ and an $O(1/p)$ bound even for
the mean of $E$. It also gives the uniform saving above for
every cubefree $y$ at these scales.
