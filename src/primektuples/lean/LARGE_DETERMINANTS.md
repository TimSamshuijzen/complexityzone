# Signed correlations across large determinants at gap two

Keep **both** triangular matrices prescribed. The target is
[the cross term (17)](SHARED_CELLS.md#6-what-remains-at-one-prescribed-row)
from the common-cell calculation. A large determinant forces
two primitive vectors to be far apart in angle. It does not
by itself force cancellation of their signed weights.

I obtain two estimates for a sharp range of determinants.

* For the **whole signed sum**, the eigenvectors beyond the
  first $R$ of a single arithmetic second-moment matrix
  contribute $O(K^{5/2}R^{-3/4})$. For instance we can retain
  $K^{7/2}$ directions in a space of dimension up to order $K^4$
  and incur an $O(K^{-1/8})$ error. The same choice works
  simultaneously for every interval.
* In the large range, the signed sums for **any two nonzero
  residue classes** modulo a prime $q\asymp K^2$ differ by
  $O(K^{-1/6})$. Each class can contain order $K^2$ different
  integer determinants. Counting them separately with the
  previous square bound would give $O(K^{1/2})$. The
  comparison extends to smaller primes in Section 4.

Neither estimate bounds the common contribution of the leading
eigenvectors by $o(1)$. Section 5 gives an obstruction to doing
that from the available norm and centering bounds alone. The
analytic arguments below are for review. Section 6 describes
the numerical and Lean checks.

## 1. The signed matrix at a prescribed pair

Use the [normalization of the shared-cell study](SHARED_CELLS.md#1-normalization-and-results).
Write $N=J=K^2$, $p\asymp K^4$ prime, $h=2$, and take any
set $\mathcal B$ of primitive vectors $u=(m,n)$ with
$1\le m\le CN$, $|n|\le CN$. Put $B=|\mathcal B|\ll N^2$.
Fix $T=\left(\begin{smallmatrix}a&0\\ b&c\end{smallmatrix}\right)$ and
$S=\left(\begin{smallmatrix}a&0\\ b'&c'\end{smallmatrix}\right)$,
$acc'\ne0$ in the field. The moment input allows the matrices
to depend on $p$. For each of the earlier denominator pairs
$(d,e)$ let
$$
 z_u= N^{-2}\big(Y_{mn}(b',c')-\mathbb E_\theta Y_{mn}(\theta)\big),
 \qquad G=\mathbb E_{de}zz^{\mathsf T},\qquad
 E=\mathrm{tr}(G),\quad \Lambda=\|G\|_{\rm op}.
$$
Here $Y$ is the signed rectangle sum with exactly one common
cell, or with each pair weighted by its number of common cells.
Both use the individual scalar exclusions. The subtraction is
the uniform field mean over possible partner rows at this
$u,d,e$. We evaluate the first term at the prescribed partner
throughout. $G$ is a real positive semidefinite matrix. All its
entries use the **same** denominator pair for the two factors.
It is an uncentered second moment with respect to the denominators.

The only analytic input about the Kloosterman weights needed
below is the [individual square bound used in (16)](SHARED_CELLS.md#6-what-remains-at-one-prescribed-row),
$$
                 E=\mathbb E_{de}\sum_{u\in\mathcal B} z_u^2
                         \ll K^{-3/2}.                         \tag{1}
$$
In detail, the previous anchored fourth-moment argument bounds
$\mathbb E_{de}N^{-2}\sum_u |Y_u|^2$ by $O(K^{5/2})$.
The partner means have a smaller bound by Jensen and
[the complete partner second moment](SHARED_CELLS.md#5-one-prescribed-matrix-and-one-variable-row).
The factor remaining after squaring $N^{-2}$ is $N^{-2}=K^{-4}$.
Thus the claims inherit the analytic inputs of that argument.

Let $\Delta(u,w)=m w_2-n w_1$ be an **integer**. For an
interval $I$ define
$$
 M_I(u,w)=\mathbf1_{\Delta(u,w)\in I}\mathbf1_{p\nmid\Delta(u,w)},
 \qquad
 S(I)=\mathbb E_{de}\sum_{u,w} M_I(u,w)z_u z_w
              =\langle M_I,G\rangle_F.                         \tag{2}
$$
Ordered pairs are used. The Frobenius inner product sums
entrywise products. The letter $S$ with an interval argument
denotes this signed sum. For the entire real line (2) is
exactly (17) of the previous study. We can split at the
$O_C(1)$ multiples of $p$ in the determinant range and treat
the resulting ordinary intervals. All bounds below work for
a bounded union of intervals. A **large band** will mean
$|\Delta|\ge c_0N^2$ throughout the intervals, for fixed
$c_0>0$. Constants may depend on $C,c_0$ and the fixed
parameters in (1).

## 2. A reduction for the entire signed band

Choose orthonormal eigenvectors $v_i$ of $G$ in decreasing
order of eigenvalues $g_i\ge0$. Use any fixed basis at ties.
For $R\ge1$ put $G_R=\sum_{i\le R}g_i v_i v_i^{\mathsf T}$,
retaining all terms if $R\ge B$.

**Theorem 1.** Uniformly in the interval, including its endpoints,
$$
 \boxed{\displaystyle
 S(I)=\sum_{i\le R}g_i\,v_i^{\mathsf T} M_I v_i
                 +O(N^2 E R^{-3/4}).}                          \tag{3}
$$
In fact the bound holds with the absolute value taken for
each omitted eigenvector separately. Also
$$
                 |S(I)|\ll N^2 E^{1/4}\Lambda^{3/4}.           \tag{4}
$$
Consequently $R/K^{10/3}\to\infty$ suffices for an $o(1)$
remainder in (3). A sufficient condition for all the sharp
bands to be $o(1)$ is $E\Lambda^3=o(K^{-16})$, for instance
$\Lambda=o(K^{-29/6})$ using just (1). These are **sufficient**
criteria. The full sum over all determinants admits a simpler
test against the constant vector in Section 5.

### 2.1. Approximating a sharp determinant mask

For a dyadic integer $L$ between $1$ and $N$, partition the
$u$-box into $O(L^2)$ squares of side comparable to $N/L$,
using nested partitions. Replace $u$ by one representative
of its occupied square in the mask, leaving $w$ unchanged.
Call this matrix $A_L$. We claim
$$
        \mathrm{rank}(A_L)\ll L^2,\qquad
        \|M_I-A_L\|_F\ll N^2/\sqrt L.                           \tag{5}
$$
The rank bound counts distinct rows. For the error, after
splitting out multiples of $p$, the determinant moves by at
most $O(N^2/L)$. A change requires proximity to an endpoint.
For a fixed nonzero $u$ choose its larger coordinate. Holding
one coordinate of $w$ fixed leaves an interval of length
$O(N^2/(L|u|))$ for the other. Thus at most
$O(N+N^3/(L|u|))$ entries in that row can change. Since
$\sum_{0<|u|\ll N}1/|u|\ll N$, the total is $O(N^4/L)$.
The errors have magnitude at most one. This proves (5) even
at endpoints close to zero. At a last scale comparable to
$N$ we may use the exact mask, with at most $O(N^2)$ rows.

### 2.2. Summing the arithmetic eigenvectors

For any group $F$ of at most $r$ orthonormal vectors $v_i$,
$$
          \sum_{i\in F}|v_i^{\mathsf T}M_I v_i|
                         \ll N^2 r^{1/4}.                      \tag{6}
$$
To see this, put $H=\sum_{i\in F}\epsilon_i v_i v_i^{\mathsf T}$
with the sign of the individual quadratic form. Then
$\|H\|_{\rm op}\le1$ and $\|H\|_F\le\sqrt r$. Telescope from
$A_1$ up to the exact mask. Each difference at scale $L$
has rank $O(L^2)$ and Frobenius norm $O(N^2/\sqrt L)$ by (5).
This includes the first and last steps. For a matrix $D$ of
rank $k$, pairing with $H$ costs at most
$\|D\|_F\min(\sqrt{k},\sqrt r)$. In fact the singular value
decomposition and the operator norm of $H$ bound the pairing
by the sum of the singular values of $D$. Cauchy gives the
first bound, and Frobenius Cauchy gives the second. Hence the
cost summed over dyadic scales is
$$
           \ll N^2\sum_L \min(\sqrt L,\sqrt{r/L})
           \ll N^2 r^{1/4}.
$$
The split is at $L=\sqrt r$. This proves (6).

Apply (6) on each block $r<i\le2r$ starting at $r=R$.
Each $g_i\le E/r$, so its block costs $O(N^2 E r^{-3/4})$.
The geometric sum proves (3). To get (4) take the first
$\lceil E/\Lambda\rceil$ vectors with weights bounded by
$\Lambda$ and apply (3) to the rest. The zero matrix is
immediate. Both arguments work for the nonsymmetric mask
of a one-sided interval.

This reduction involves no new average. Its limitation is
that the largest eigenvalues may concentrate on vectors for
which the quadratic form is large. We now use the arithmetic
of $\Delta$ to compare actual signed pieces of the sum.

## 3. Comparing nonzero determinant residues in a sharp band

Keep a large band $I$ as in Section 1. Let $q$ be an
auxiliary prime and let $a_0\in\mathbb F_q^\times$. Write
$$
 \begin{aligned}
 S_{q,a_0}(I)&=\mathbb E_{de}\sum_{u,w}
         M_I(u,w)z_u z_w\,\mathbf1_{\Delta(u,w)\equiv a_0\bmod q},\\
 \mathcal D_q(I)&=\max_{a_0\ne0}
            \left| S_{q,a_0}(I)-\frac{q}{q^2-1}S(I)\right|.
 \end{aligned}
$$
This compares pieces of the original sum, with no division
by the number of determinants in a class. In particular
$S_{q,a_0}-S_{q,b_0}$ has absolute value at most
$2\mathcal D_q$ for any two nonzero residues.

**Theorem 2.** For every prime $q$,
$$
 \boxed{\displaystyle
 \mathcal D_q(I)\ll E
 \begin{cases}
 N^2 q^{-3/2}+N q^{-1/3}, & q\le N,\\
 N^{2/3},                 & q>N .
 \end{cases}}                                                 \tag{7}
$$
For $q\asymp N$ this is $O(K^{-1/6})$ by (1). For all
$q\ge K^{5/3+\delta}$ it is $o(1)$ for fixed $\delta>0$.
In particular, at $q\asymp N$ the signed sum against **any**
weights on the nonzero classes of sum zero and bounded
$\ell^1$ norm is $O(K^{-1/6})$. The weight and its normalization
matter. The common term $qS(I)/(q^2-1)$ can be larger than
the error, and summing the errors over $q-1$ classes loses
the saving.

### 3.1. The finite field estimate

Here is the weighted two-dimensional calculation, related to
[Le Anh Vinh's bilinear incidence estimate, Lemma 2.1](https://arxiv.org/pdf/0903.1156#page=3).
It is useful to remove the zero vector exactly. On
$V=\mathbb F_q^2\setminus\{0\}$ set
$A_{xy}=\mathbf1_{\det(x,y)=a_0}$. Every row and column has
$q$ entries equal to one. Two independent rows have one
common solution. Two different proportional rows have none
since $a_0\ne0$. Thus
$$
      AA^{\mathsf T}=q\,\mathrm{Id}+\mathbf1\mathbf1^{\mathsf T}
                 -\big(\mathbf1_{[x]=[y]}\big)_{x,y\in V}.
$$
The last matrix groups vectors on each projective line and
is positive semidefinite. Restricted to vectors of sum zero
the operator norm of $A$ is at most $\sqrt q$. For a function
$f$ on $\mathcal B$ let $f_q(x)=\sum_{u\equiv x\bmod q} f(u)$
and let $f_q^0$ denote its projection off constants on $V$.
Primitivity guarantees that no point reduces to zero. For
any two real functions we obtain
$$
 \left|\sum_{u,w} f(u)g(w)
  \left(\mathbf1_{\Delta(u,w)\equiv a_0\bmod q}
                  -\frac{q}{q^2-1}\right)\right|
       \le \sqrt q\,\|f_q^0\|_2\|g_q^0\|_2.                     \tag{8}
$$
This proves the coefficient in (7). For the zero residue
distinct proportional rows have the same neighbors, so (8)
does not give the same estimate there.

### 3.2. Keeping the sharp endpoints

First remove the multiples of $p$ by splitting $I$ as in
Section 1. We work on one resulting interval. Write $t$ for
the side of the squares in the first endpoint, starting at
$t\asymp N$ and halving it. At each scale use the row
representatives of (5). A difference of consecutive masks has
the form
$$
             \sum_U \mathbf1_U(u)\,h_U(w).
$$
The child squares $U$ are disjoint, $|h_U|\le1$, and $h_U$
is the difference between the child and parent tests.
There are two geometric facts.

1. For each $U$ the support of $h_U$ lies in a bounded
   number of strips of length $O(N)$ and width $O(t)$.
2. Each $w$ occurs for $O(N/t)$ different $U$.

Indeed, a change requires the determinant to lie within
$O(Nt)$ of an endpoint. One of the two representatives must
give a determinant of size at least $c_0N^2$. Both that
representative and $w$ have length $\gg N$. Holding the
representative fixed gives the first strip bound. With $w$
fixed the possible child squares meet strips of the same
size in the other variable. Enlarging by $O(t)$ covers the
whole squares and proves the count. At the coarsest scale
the whole box satisfies both bounds.

Apply (8) with $f=z\mathbf1_U$ and $g=z h_U$ for each
denominator pair. A square contains $O((1+t/q)^2)$ lifts
of any residue and a strip contains
$O((1+N/q)(1+t/q))$ by packing disjoint disks of radius
$q/3$. For either function the projected squared norm is
at most its squared norm times the largest lift count by
Cauchy. Sum (8) over $U$ by Cauchy again, using
$$
          \sum_U\|z\mathbf1_U\|_2^2=\|z\|_2^2,\qquad
          \sum_U\|z h_U\|_2^2\ll (N/t)\|z\|_2^2 .
$$
Averaging over the denominators bounds the discrepancy at
this scale by
$$
 \ll E \sqrt{qN/t}\,(1+t/q)^{3/2}(1+N/q)^{1/2}.                 \tag{9}
$$

There is a different bound for the final error after stopping
at side $t$. All differing entries have actual determinant
within $O(Nt)$ of an endpoint. Take $t$ smaller than a
sufficiently small fixed multiple of $N$, so both vectors
have length $\gg N$. For fixed $u$ and one integer
determinant all solutions differ by integer multiples of $u$,
by primitivity. There are $O(1)$ possible $w$, and the reverse
count is the same. In the chosen residue there are
$O(1+Nt/q)$ such determinants. The subtracted constant costs
$O(Nt/q)$ as well. Using $2|z_u z_w|\le z_u^2+z_w^2$ gives
a final error
$$
                         \ll E(1+Nt/q).                        \tag{10}
$$
For the entire large band the same reasoning gives the
direct bound $O(E(1+N^2/q))$. In particular this alone
is $O(K^{1/2})$ for $q\asymp N$ using (1).

If $q\le N$, the expression in (9) divided by $E$ is
$O(Nt q^{-3/2})$ for $t\ge q$ and $O(N/\sqrt t)$ for
$t\le q$. Stop at $t\asymp q^{2/3}$. Summing the two
geometric series and adding (10) gives the first line
of (7). For $N<q\le N^{4/3}$, (9) costs $O(E\sqrt{qN/t})$.
Stop at $t\asymp q/N^{1/3}$ with a sufficiently small
constant. This and (10) give $O(E N^{2/3})$. Above
$N^{4/3}$ use the direct bound. This completes the proof.

## 4. Smaller auxiliary primes on average

For $K\le Q\le N$ the estimate improves on averaging over the
auxiliary primes, with the original matrices and gap still fixed.
For the same large band, fixed independently of $q$,
$$
 \boxed{\displaystyle
 \frac1Q\sum_{\substack{Q\le q<2Q\\q\ {\rm prime}}}
 \mathcal D_q(I)
 \ll E\left(\frac{N\log(2N)}{\sqrt Q}+\frac{N}{Q^{1/3}}\right).} \tag{11}
$$
Conversion to a mean over primes costs $O(\log(2Q))$ by
the prime number theorem. Thus for $Q\ge K^{3/2+\delta}$,
$Q\le N$, this prime mean is $o(1)$ by (1), including the
maximum over nonzero residues **inside** the mean.

We give the sampling argument to specify exactly what is
averaged. For $Q\le D\ll N$ and $f$ supported in a square of
side $O(D)$,
$$
             \sum_{q\sim Q}\|f_q^0\|_2^2\ll D\|f\|_2^2,        \tag{12}
$$
where $q\sim Q$ denotes the same primes as in (11). Extending
by zero at the origin and projecting off constants on the
full plane can only increase the squared norm relative to
projection on $V$. By finite Fourier inversion this bounds
the left side by
$$
   \sum_{q\sim Q}\frac1{q^2}
   \sum_{(\alpha,\beta)\ne(0,0)\bmod q}
   \left|\sum_{m,n} f(m,n)e_q(\alpha m+\beta n)\right|^2.
$$
For $\alpha\ne0$, summing over all $\beta$ costs at most
$O(D)\sum_n|\sum_m f(m,n)e_q(\alpha m)|^2$ by orthogonality
and the lift count in $n$. The fractions $\alpha/q$ are
distinct and separated on the circle by $\gg Q^{-2}$. The
one-dimensional sampling inequality for a trigonometric
polynomial $F$ of frequency span $O(D)$ is
$$
 \sum_{q\sim Q}\sum_{\alpha=1}^{q-1}|F(\alpha/q)|^2
             \ll (Q^2+D)\int_0^1|F(x)|^2\,dx.
$$
Indeed, remove an initial linear phase. Average $|F|^2$ on
disjoint intervals of length comparable to $Q^{-2}$ around
the fractions, bounding the variation by the integral of
$2|FF'|$. Cauchy and Parseval bound its total by
$O(D)\int |F|^2$. This proves the inequality. Since
$D\ll N\le Q^2$, the factor $q^{-2}$ absorbs $Q^2+D$.
The terms $\alpha=0,\beta\ne0$ follow by swapping axes.
This proves (12).

For $t\ge Q$ use (12) with $D=t$ on each first function
and $D=N$ on each second function of Section 3.2. Cauchy
over primes and squares in (8), followed by division by
$Q$, now costs only
$$
        \ll E\,Q^{-1/2}\sqrt{tN}\sqrt{N/t}
               = E N/\sqrt Q
$$
per scale. The functions here come from the same interval
and partitions for every $q$. The right side of (8) is
independent of the choice of nonzero residue. Below $Q$,
(9) gives $O(E N/\sqrt t)$ for each prime up to constants.
Stop at $t\asymp Q^{2/3}$ and use (10) to obtain (11).

## 5. What can be removed from the original sum

### 5.1. The extreme end of a positive box

In the sample of interest $\mathcal B\subset [1,L]^2$ with
$L=\lfloor N/8\rfloor$. More generally let $L\asymp N$.
For $L\le H\le L^2$ we have an absolute estimate
$$
 \boxed{\displaystyle
 \mathbb E_{de}\sum_{|\Delta|\ge L^2-H}|z_u z_w|
       \ll \frac{H^3}{K^8}\left(1+\log\frac{L^2}{H}\right).}    \tag{13}
$$
This bound even allows all pairs divisible in determinant by
$p$. It also holds with the partner centering omitted.

To see it, write $w=(r,l)$ and first take
$ml-nr\ge L^2-H$. Since $L^2-ml+nr\le H$, both $L-m$
and $L-l$ are at most $H/L$, and $nr\le H$. There are at most
$$
  (1+\lfloor H/L\rfloor)^2\sum_{n\le L}\min(L,\lfloor H/n\rfloor)
             \ll (H/L)^2 H\left(1+\log(L^2/H)\right)
$$
choices, by splitting at $H/L$. Exchange the vectors for the
negative sign. Each $z_u$ is $O(K^{-2})$ even before
centering since there are $O(K^6)$ pairs of rectangles
sharing a cell and the weight per pair is $K^{-8}$.
This proves (13). Thus the outer window of width
$K^{8/3-\delta}$ is negligible for each fixed $\delta>0$,
using monotonicity below $L$. This leaves a fixed positive
fraction of the large determinant range to be studied.

### 5.2. The common contribution

On the entire line the excluded pairs with $p\mid\Delta$
are exactly the pairs on the same field direction. Each
direction has boundedly many primitive lifts in this box.
Consequently
$$
 S(\mathbb R)=\mathbf1^{\mathsf T}G\mathbf1 -
     \mathbb E_{de}\sum_{\xi\in\mathbb P^1(\mathbb F_p)}
                  \left(\sum_{[u]=\xi} z_u\right)^2
            =\mathbf1^{\mathsf T}G\mathbf1+O(E).              \tag{14}
$$
With $e_0=\mathbf1/\sqrt B$ for $B>0$, the entire off-diagonal
is $o(1)$ exactly when $B e_0^{\mathsf T}G e_0=o(1)$.
A sufficient condition for that one target is
$\Lambda=o(K^{-4})$. This condition on the largest eigenvalue
is stronger than necessary. What matters in (14) is
$\sum_i g_i|\langle v_i,e_0\rangle|^2$. The previous
[partner mean estimate](SHARED_CELLS.md#1-normalization-and-results)
then returns the second moment of the original uncentered
sum. A signed first moment alone would already suffice for
the prescribed pair in the earlier triangular square.

The following example tests what can be deduced without
new information about the rectangle weights. Keep the two
matrices of Section 6 and the positive primitive box. Remove
the bounded number of pairs where either matrix has equal or
zero outputs. Write $s_u=2m$, $r_u=m+7n$, using the scalars
before the nonzero denominator multiplier. Replace the
actual centered vector by the following uniform family over
partner rows $\theta$,
$$
 z_u^{\rm test}(\theta)=K^{-11/4}
 \left(\mathbf1_{\theta\cdot u=r_u}
        -\frac{\mathbf1_{\theta\cdot u\notin\{0,s_u\}}}{p-2}\right).
                                                                    \tag{15}
$$
It is zero at the excluded partner values and has exact mean
zero over the plane. Two different field directions give
independent evaluations. Even the variance of its total over
all partner rows is $O(B K^{-11/2}/p)=O(K^{-11/2})$, by the
bounded group sizes. At every row its sum of squares is at
most $B K^{-11/2}\ll K^{-3/2}$. Yet at $\theta=(1,7)$ all
entries are positive and equal to
$K^{-11/4}(1-1/(p-2))$.

In the band $|\Delta|\ge L^2/2$ there are $\gg L^4$ ordered
pairs. For example take $m,l$ between $7L/8$ and $L$ and
$n,r$ between $1$ and $L/8$. Each corner contains
$\gg L^2$ primitive vectors by Möbius inversion, with the
area times $1/\zeta(2)$ and error $O(L\log L)$. Removing
$p\mid\Delta$ loses $O(B)$ pairs. The test sum in this band
is therefore of order $K^{5/2}$ at the prescribed partner,
entirely in one eigenvector. The example is an artificial
array. It establishes a limitation of arguments using only
size, partner centering and direction orthogonality. It makes
no assertion that the Kloosterman products have this behavior.

## 6. Numerical and formal checks

The [calculation](checks/large_determinants.py) uses the
[earlier prescribed pair](SHARED_CELLS.md#8-finite-checks-and-a-prescribed-pair)
$$
         T=\begin{pmatrix}2&0\\0&5\end{pmatrix},\qquad
         S=\begin{pmatrix}2&0\\1&7\end{pmatrix},
$$
with $g=1$, $p$ the first prime above $K^4$ and the positive
primitive box of side $L=\lfloor K^2/8\rfloor$. It requires
exactly one common cell, before giving priority to other input
equalities. The band is $2|\Delta|\ge L^2$ and $p\nmid\Delta$.
To match the earlier normalization the numerical vector is
$16z$, so all second moments in the [archive](checks/large_determinants.csv)
include a factor $256$ relative to (2).

The field mean for each rectangle is computed with a Gram
matrix in the column coordinates for each fixed row pair.
This allows us to subtract both excluded scalars exactly
without storing a table of every pair and every field value.
The absolute column takes absolute values of the centered
products **before** averaging over denominators. The last
column is the signed sum from the omitted eigenvectors when
retaining $R=\lceil B^{5/6}\rceil$. This finite diagnostic
uses the critical exponent in (3). An asymptotically vanishing
bound there requires a growing factor beyond $K^{10/3}$.

| $K$ | Ordered pairs | Signed | Absolute | First eigenvector | Tail |
| --- | --- | --- | --- | --- | --- |
| 7 | 82 | $-1.0172\cdot10^{-7}$ | $1.2980\cdot10^{-5}$ | $5.3430\cdot10^{-8}$ | $-1.4608\cdot10^{-7}$ |
| 8 | 304 | $-3.9946\cdot10^{-7}$ | $1.7435\cdot10^{-5}$ | $-1.4280\cdot10^{-7}$ | $3.0005\cdot10^{-7}$ |
| 9 | 562 | $1.8708\cdot10^{-8}$ | $1.3305\cdot10^{-5}$ | $3.0509\cdot10^{-8}$ | $5.5905\cdot10^{-8}$ |
| 10 | 1160 | $3.9294\cdot10^{-9}$ | $1.2194\cdot10^{-5}$ | $-1.0436\cdot10^{-8}$ | $-3.8701\cdot10^{-8}$ |

At $K=10$ the first 43 of 91 eigenvectors contribute about
$4.2630\cdot10^{-8}$ together. The tail has opposite sign.
The maximum error in a nonzero residue class for $q=13$ is
$1.1632\cdot10^{-8}$. This exceeds the magnitude of the
whole signed sum.

The final three columns of the archive concern (14) **without**
a band restriction. They give the total squared sum, the
squared overlap with the constant unit vector of a leading
eigenvector, and its contribution to the total. The following
table uses ratios that are independent of the factor $256$.
Here $v_1$ belongs to the largest eigenvalue.

| $K$ | $\Lambda/E$ | Squared overlap | Leading share of $\mathbf1^{\mathsf T}G\mathbf1$ |
| --- | --- | --- | --- |
| 7 | 0.2220 | 0.1641 | 60.40% |
| 8 | 0.1068 | 0.01167 | 4.92% |
| 9 | 0.03519 | 0.01144 | 2.51% |
| 10 | 0.02375 | 0.005178 | 1.28% |

The squared overlap is $|\langle v_1,e_0\rangle|^2$. The
leading share is $B\Lambda|\langle v_1,e_0\rangle|^2/(\mathbf1^{\mathsf T}G\mathbf1)$. At $K=10$ the constant
direction total in archive units is $2.03875\cdot10^{-6}$.
The box is small enough that distinct primitive vectors have
different field directions, so (14) subtracts exactly the
trace $2.33376\cdot10^{-6}$. The full cross term is therefore
$-2.95014\cdot10^{-7}$, opposite in sign to the large band.
These small samples give no reliable decay rate.

The [tests](checks/test_large_determinants.py) compare the
centered coefficients with complete partner enumeration and
the full off-diagonal with the previous archive. They check
the incidence Gram identity, signed contractions, the spectral
tail by independent projection, the mask approximation, the
outer band count and the artificial array.
[MixedLargeDeterminants.lean](BitstringSieve/MixedLargeDeterminants.lean)
verifies the determinant displacement, signed matrix identities,
Frobenius inequality, eigenvalue tail inequality, independent
and parallel incidence calculations, a centered Gram bound,
the constant coefficient and exponent arithmetic. The analytic
estimates in (1), (3), (4), (7), (11) and (13) are outside Lean.
From this directory run

```text
python -B checks/large_determinants.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

My next target is the projection onto the constant vector in
(14). In particular, a large eigenvalue could be harmless
if its eigenvector has small signed sum. This asks for
information about the Kloosterman products beyond the
norm bound (1). The prescribed-partner estimate, the other
parts of the [triangular square](FIXED_TRIANGLES.md) and
the prime-tuple problem remain open.
