# Fourth powers on aligned pairs of Gram rows

The [selected fourth-moment question](TWO_ROOT_TAIL.md#6-next-question)
has a power-saving answer. In fact the lower cutoff on the
direct entry suffices. The argument below also gives a power
saving for the [one-private-row contribution](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction)
with disjoint column triples.

The main estimate is a sampled **absolute thirteenth moment**
of a direct Gram entry. The idea is to move the column interval
while compensating both row offsets. This provides a fourth
complete parameter. Different original inputs can lead to the
same shifted data. The sixteenth moment pays the reciprocal
multiplicity of this map, and a tenth moment pays the
multiplicity itself.

This note is an analytic proof for review. It uses the earlier
cycle and row estimates and the trace results cited below.
The [Lean companion](BitstringSieve/MixedAlignedEdges.lean)
covers finite steps. The result concerns one configuration in
the auxiliary gap-two calculation. Other configurations and
the Hardy–Littlewood conjecture remain open.

## 1. Statement

Keep the [arithmetic law](TWO_ROOT_TAIL.md#1-sample-and-pair-statistics).
In particular $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$I=[K,2K)\cap\mathbb Z$. The denominators $d,e$ are uniform
over coprime pairs in $(K^2,2K^2]$ with $(de,1080p)=1$.
Take a uniform sign $\sigma$, put $\gamma=2\sigma g_0/(1080e^3)$
with $g_0$ fixed and nonzero, and take $\tau$ uniform in
$(e/d)(\mathbb F_p^\times)^2$. Write $\omega=(\gamma,\tau)$.

For an active primitive vector $b$ of height $O(K^2)$
and either role $j=t,r$, put
$$
 A=\gamma\tau s(b),\qquad B=\gamma\tau j(b),\qquad
 M(x,c)=f(A(c-\tau x))f(B(c-\tau x)),\qquad
 G=K^{-1}MM^{\mathsf T}.
$$
Here $f$ is the normalized rank-two Kloosterman trace.
The fixed linear forms are pairwise independent, and activity
requires nonzero distinct values. The slope letters $A,B$ are
local to the shift argument. As before, matrices are set to
zero when the $K^2$ grid labels are not distinct and nonzero.
Those samples keep their probability. For any prescribed
subset of the active vectors use
$$
 \int Z=K^{-4}\mathbb E_\omega\sum_{b,j} Z_{bj}(\omega).
$$
For $x\ne y$ let $g_{xy}=|G_{xy}|$, $z_{xy}=g_{xy}^2$.
All pair sums in this note are **ordered**.

The new estimate is
$$
 \boxed{D_{13}=\sum_{x\ne y}g_{xy}^{13},\qquad
             \int D_{13}\ll K^{-2}\sqrt{\log(2K)}.}              \tag{1}
$$
In particular for $Z>0$,
$$
 \int\sum_{x\ne y}G_{xy}^4\mathbf1_{z_{xy}>Z}
       \ll K^{-2}Z^{-9/2}\sqrt{\log(2K)}.                        \tag{2}
$$
Indeed on this set $g_{xy}^4\le Z^{-9/2}g_{xy}^{13}$.

Every pair counted by $D_*$ in
[the preceding note](TWO_ROOT_TAIL.md#6-next-question)
has $z_{xy}>K^{-2/5-\epsilon}$. Thus
$$
 \int\mathbf1_{E_*}D_*\le\int D_*
       \ll K^{-1/5+(9/2)\epsilon}\sqrt{\log(2K)}.                \tag{3}
$$
For any fixed $0<\epsilon<1/72$ the exponent is strictly
below $-11/80$ and the logarithm can be absorbed in part of
the gap. With $\epsilon=1/200$ this is
$O(K^{-71/400}\sqrt{\log(2K)})$, giving (20) of that note,
for example with $\delta=1/50$. No condition on the angle,
the energies or the event $E_*$ was used in (2).

Section 5 uses (1) directly to obtain
$$
 \boxed{|\mathcal T(E)|\ll K^{-1/130}(\log(2K))^{1/26}}          \tag{4}
$$
uniformly for the sample event and bounded anchor weights
allowed in [the definition of $\mathcal T$](PRIVATE_ROW.md#1-the-target-and-the-sample-restriction).
This includes the unrestricted event.

## 2. A complete shifted moment

### 2.1. Four independent parameters

Over $\mathbb F_p$ let
$$
 \mathcal P=\{(A,B,h,k):AB(A-B)(h-k)\ne0\},\qquad
 P_\xi(c)=\prod_{\alpha\in\{A,B\}}
               \prod_{\beta\in\{h,k\}} f(\alpha(c+\beta)).
$$
The offsets may individually vanish. For $J$ an interval
of $N\ll K$ consecutive integers, the bound we need is
$$
      p^{-4}\sum_{\xi\in\mathcal P}
            \left|\sum_{c\in J}P_\xi(c)\right|^{16}\ll N^8.      \tag{5}
$$
The normalization $p^{-4}$ is convenient even though
$\mathcal P$ is open. We will apply (5) with no arithmetic
restriction left on the four parameters.

Use the same definition over every extension of size $q=p^n$,
lifting the additive character by trace and normalizing by
$\sqrt q$. For $\mathbf c=(c_1,\ldots,c_{16})$ let
$$
   T_q(\mathbf c)=\sum_{\xi\in\mathcal P(\mathbb F_q)}
                            \prod_{i=1}^{16} P_\xi(c_i).
$$
We claim
$$
           \sum_{\mathbf c\in\mathbb F_q^{16}}
                     |T_q(\mathbf c)|^4\ll q^{24}.               \tag{6}
$$
The traces are real. Expanding the fourth power and using
the independence of the sixteen coordinates gives the sum
over $\xi_1,\ldots,\xi_4$ of
$$
          \left(\sum_{c\in\mathbb F_q}
                      \prod_{\ell=1}^4 P_{\xi_\ell}(c)\right)^{16}.
$$
An affine map $\alpha(c+\beta)$ is determined by the pair
$(\alpha,\beta)$ since $\alpha\ne0$. Each $\xi_\ell$
contributes the four distinct corners of a rectangle in
slope and offset. If a pair occurs just once, the inner
sum is $O(\sqrt q)$ by the geometric normality criterion
of [Fouvry, Kowalski and Michel, Theorem 1.5 and Section 3.2](https://arxiv.org/pdf/1405.2293#page=5).
For the [even-rank input](https://arxiv.org/pdf/1405.2293#page=17)
and the use over extensions see the
[affine trace argument](KLOOSTERMAN_BOXES.md#31-an-estimate-over-every-finite-extension).
The same reasoning applies to sixteen maps, with bounded
conductor. Changing the convention at a zero of a map
affects only boundedly many summands.

If no pair occurs once, each of the eight slope slots must
have its value repeated in another slot. Otherwise the
two corners from that slope would both be singletons.
The same is true of the eight offset slots. At most four
distinct slopes and four distinct offsets occur. These
tuples therefore cost $O(q^8 q^{16})$ by the trivial bound.
All other tuples cost $O(q^{16}q^8)$, proving (6).

### 2.2. The interval and a maximal version

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with moment parameter $m=2$ and exponent $24$. For precision,
one can use the compact direct image to the sixteen $c_i$
coordinates of the additive character sheaf with phase
$$
       \sum_{i,\alpha,\beta}
          \left(v_{i,\alpha,\beta}+
                \frac{\alpha(c_i+\beta)}{v_{i,\alpha,\beta}}\right)
$$
on the four-parameter open set above with 64 independent
nonzero $v$ variables. Here $\alpha,\beta$ index the two
slope and two offset positions. Twist by 32. The trace is
$T_q$ over every extension, including at zero arguments.
The fixed dimensions, rational degrees and open conditions
give bounded complexity and the weights are integral, as in
[the earlier stratification](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
using [Sawin et al., Quantitative sheaf theory](https://arxiv.org/pdf/2101.00635#page=30).

The weight-$w$ locus has dimension at most $24-2w$
and bounded degree. For $5\le w\le8$ write it as $V_w$,
of codimension at least $2(w-4)$ in $\mathbb A^{16}$.
Off $V_5$ the bound is $O(p^2)$. On successive differences
it is $O(p^{w/2})$, and on $V_8$ the trivial bound suffices.
A bounded-degree set of dimension $d$ meets $J^{16}$ in
$O(N^d)$ points by slicing a nonconstant coordinate on
each positive-dimensional component and inducting on dimension.
The coordinates of $J$ are distinct modulo $p$ for large $K$.
Thus the expansion of the left side of (5) is bounded by
$$
  \ll N^{16}p^{-2}+N^{14}p^{-3/2}
                   +N^{12}p^{-1}+N^{10}p^{-1/2}+N^8\ll N^8,
$$
since $N^4\ll p$. This proves (5).

Put
$$
 F(\xi)=K^{-1}\max_{J\subset[1,2K]\ {\rm interval}}
                       \left|\sum_{c\in J}P_\xi(c)\right|.
$$
Then
$$
                       p^{-4}\sum_\xi F(\xi)^{16}\ll K^{-8}.     \tag{7}
$$
Embed $[1,2K]$ in a dyadic interval of length $O(K)$.
Each subinterval is a disjoint union of at most two dyadic
blocks of any given length $N$. The $L^{16}$ norm in
$p^{-4}\sum_\xi$ of the largest absolute block sum at that
level is at most $O((K/N)^{1/16}N^{1/2})$ by (5), using the
sum of the sixteenth powers over all blocks. The sum of
these norms over dyadic lengths is $O(K^{1/2})$ by geometric
summation. Dividing by $K$ proves (7). The maximum permits
all $K$ shifts in the next section with no endpoint error.

## 3. Multiplicities of the two offsets

For the formulas in Sections 3 and 4, let $\nu$ denote the
measure on triples $(A,B,\tau)$ induced by $\int$ on admissible
grids. All the quantities being summed vanish on discarded
grids. We need the pointwise bound
$$
                \nu(A,B,\tau)\ll K^{-6}p^{-1}.                  \tag{8}
$$
This is the [short-denominator count](COMMON_HEIGHTS.md#4-using-the-short-denominator)
in slope coordinates. Given the role, $B/A$ fixes the projective
direction of $b$. There are [boundedly many primitive lifts](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs)
in the box. Indeed, nonproportional integer lifts have
determinant of magnitude at least $p$ and lengths $O(K^2)$,
so their angles are separated. For each lift and sign the
scale fixes $e^3$ modulo $p$, leaving at most three possible
$e$ in the interval. Each has probability $O(K^{-2})$ and
prescribing $\tau$ costs $O(p^{-1})$. Include the factor
$K^{-4}$ in $\int$. This deduction requires averaging over
the short denominators.

For every translation $r\in\{0,\ldots,K-1\}$ write
$$
              h=r-\tau x,\qquad k=r-\tau y.
$$
With $x\ne y$ we have $h\ne k$. Substituting $n=c-r$ gives
$$
      G_{xy}=K^{-1}\sum_{n\in I-r}P_{(A,B,h,k)}(n),
         \qquad g_{xy}\le F(A,B,h,k).                            \tag{9}
$$
In particular all translations represent the very same
entry with its original summation length.

Let $m(h,k)$ count all preimages $(\tau,x,y,r)$ with
$\tau\ne0$, distinct $x,y\in I$ and $0\le r<K$. This count
can include inadmissible directions. For a function of
these data write
$$
    \mathcal I(Q)=\int\sum_{x\ne y} K^{-1}\sum_{0\le r<K} Q.
$$
On every preimage $m\ge1$. By (7)–(9),
$$
\begin{aligned}
 \mathcal I(g_{xy}^{16}/m)
 &\ll K^{-7}p^{-1}\sum_{A,B,h,k:\,m>0}^{*}
                 F(A,B,h,k)^{16}
            \sum_{(\tau,x,y,r)\mapsto(h,k)}\frac1{m(h,k)}\\
 &\ll K^{-7}p^3 K^{-8}\ll K^{-3}.                               \tag{10}
\end{aligned}
$$
The star means membership in $\mathcal P$. The first factor
includes $1/K$ from averaging translations. The inner sum
is exactly one when all preimages are included.

We also need an upper bound on the same $m$. A second preimage
$(v,a,b,s)$ satisfies
$$
 r-\tau x=s-va,\qquad r-\tau y=s-vb,\qquad
             \tau(xb-ya)=(r-s)(b-a).                           \tag{11}
$$
Here $a,b$ are row indices.

* If $s=r$, then $xb-ya=0$ over the integers since its magnitude
  is $O(K^2)<p$. The second pair is a positive integer multiple
  of the primitive pair $(x,y)/\gcd(x,y)$. There are at most
  $2\gcd(x,y)$ possibilities, and each fixes $v$.
* Otherwise put $l=s-r$. Then $0<|l|<K$, and the right side
  of (11) is nonzero modulo $p$. Each choice of $x,y,a,b,l$
  therefore determines at most one $\tau$. Given the first
  preimage and $a,b,l$, the second translation and direction
  are forced as well.

Let $N_\tau(x,y)$ count triples $(a,b,l)$ in the second case
satisfying the determinant equation, with $a\ne b$ and
$0<|l|<K$. We drop the endpoint restriction on $r+l$.
Uniformly in $r$,
$$
 m(r-\tau x,r-\tau y)\le 2\gcd(x,y)+N_\tau(x,y),\qquad
      \sum_{\tau\ne0}\sum_{x\ne y}N_\tau(x,y)\ll K^5.           \tag{12}
$$
In the last bound $l$ ranges over differences. Counting both
translations separately there would lose a full factor $K$.

## 4. Paying the multiplicity in the other direction

We claim
$$
                  \mathcal I(m g_{xy}^{10})
                       \ll K^{-1}\log(2K).                      \tag{13}
$$
For the first part of (12) we can average over directions.
For **each** distinct row pair the
[fixed-pair tenth moment](TWO_ROOT_TAIL.md#41-a-further-gain-from-the-tenth-moment-of-one-edge)
gives $\int g_{xy}^{10}\ll K^{-3}$. To recall the powers,
the complete moment over three parameters is
$O(K^{-10}(K^5+K^9p^{-1}+K^{10}p^{-3/2}))=O(K^{-5})$.
The transfer (8) costs $O(K^2)$. Consequently the first
part contributes at most
$$
  \ll K^{-3}\sum_{x,y\in I}\gcd(x,y)
   \ll K^{-3}\sum_{d\le 2K} d(2K/d)^2
   \ll K^{-1}\log(2K).
$$

For $N_\tau(x,y)$ a bound **at fixed direction** is essential.
Fix an admissible $\tau$ and distinct roots. Over all distinct
nonzero slopes we have
$$
      p^{-2}\sum_{A,B}^{*} |G_{xy}|^8\ll K^{-4}.                \tag{14}
$$
To prove it expand over eight columns. There are $O(K^4)$
tuples without a column occurring exactly once. Otherwise
admissibility makes the two labels from any singleton
column distinct from one another and all other labels, and
all are nonzero. The sum over each scalar separately costs
$O(\sqrt p)$ by [Fouvry, Kowalski and Michel, Corollary 3.3](https://arxiv.org/pdf/1405.2293#page=18).
Removing $A=B$ costs $O(p)$. This gives
$O(K^{-4}+p^{-1})$ in (14).

Since $|G_{xy}|\le16$, (8) and (14) imply
$$
        \sum_{A,B} \nu(A,B,\tau)g_{xy}^{10}
             \ll K^{-6}p^{-1} p^2 K^{-4}\ll K^{-6}.            \tag{15}
$$
This includes the probability of the specified direction.
For an excluded direction the left side vanishes. Multiply
by $N_\tau(x,y)$ and sum using (12) to obtain $O(K^{-1})$.
This proves (13).

Finally $g_{xy}$ does not depend on $r$. By Cauchy in the
same positive measure,
$$
 \left(\int D_{13}\right)^2
   = \mathcal I(g_{xy}^{13})^2
   \le \mathcal I(g_{xy}^{16}/m)\,\mathcal I(mg_{xy}^{10})
   \ll K^{-4}\log(2K).
$$
This proves (1) and hence the selected fourth-power estimate.
No independence between the edge and its selection test
has been assumed.

## 5. Direct power saving for the signed sum

Here revert to the [two-root notation](TWO_ROOT_TAIL.md#3-keeping-the-interaction-between-the-roots).
For one matrix let
$$
 \begin{gathered}
 B=K^{-1}\operatorname{tr}G^3,\quad d_x=(G^2)_{xx},\quad
 H_4=K^{-1}\sum_x d_x^4,\quad W=G-\operatorname{diag}G,\\
 U_{xy}=(W^2)_{xy}=\sum_{a\ne x,y}G_{xa}G_{ay}\quad(x\ne y),
 \qquad L=K^{-1}\sum_{x\ne y}g_{xy}^{2}U_{xy}^{2}.
 \end{gathered}
$$
Thus $B$ now denotes the trace statistic. We use
$\int B\ll1$, $\int B^2\ll K^{4/5}$ from
[the six-cycle estimate](PRIVATE_ROW.md#2-first-moments-and-a-six-cycle-estimate)
and $\int H_4\ll K^{3/4}$ from
[the row-energy estimate](ROW_ENERGY_TAIL.md#1-two-positive-moments).

By Cauchy $U_{xy}^2\le d_x d_y$. The following
factorization retains both the direct entry and the
correlation through the other rows,
$$
 (g_{xy}^2 U_{xy}^2)^{39}
   \le (g_{xy}^{13})^6(U_{xy}^2)^{31}(d_x^4d_y^4)^2 .
$$
Use Hölder over ordered pairs with reciprocal exponents
$6/39,31/39,2/39$. The
[spectral bound](TWO_ROOT_TAIL.md#32-a-five-factor-inequality)
is $\sum_{x\ne y}U_{xy}^2\le16(KB)^{4/3}$. Also
$\sum_{x\ne y}d_x^4d_y^4\le(KH_4)^2$. Therefore
$$
 L\ll K^{-1}D_{13}^{2/13}(KB)^{124/117}(K H_4)^{4/39}.
$$
For Hölder over the arithmetic sample write
$B^{124/117}=B^{50/117}(B^2)^{37/117}$. The powers of
$D_{13},B,B^2,H_4$ are $18,50,37,12$ divided by 117.
They sum to one. Applying (1) gives
$$
 \boxed{\int L\ll K^{12/65}(\log(2K))^{1/13}.}                  \tag{16}
$$
The exponent is
$-1+124/117+4/39-4/13+(37/117)(4/5)+(4/39)(3/4)$.

For clarity, the signed configuration consists of two clean
shapes, one common row private to both, and disjoint column
triples. The anchor weight can be any function of magnitude
at most one of the arithmetic sample and the two anchors,
independent of the two shape choices. By
[the reduction (8)](TWO_ROOT_TAIL.md#31-return-to-the-signed-sum),
$$
 |\mathcal T(E)|\ll K^{-1}
       +K^{-1/10}\left(1+\int\mathbf1_E L\right)^{1/2}
 \ll K^{-1/130}(\log(2K))^{1/26}.
$$
This proves (4), since $-1/10+6/65=-1/130$. The proof bypasses
the unweighted simultaneous cubic-tail test $P_2$.
It does not establish that stronger sufficient estimate.

### 5.1. Alignment without a cutoff on the direct entry

The tests in (3) can also be relaxed in the other direction.
Keep **only** the condition $U_{xy}^2>K^{6/5-\epsilon}z_{xy}$,
allowing direct entries of all sizes. Then (16) gives
$$
 \int\sum_{x\ne y}z_{xy}^2
       \mathbf1_{U_{xy}^2>K^{6/5-\epsilon}z_{xy}}
 \le K^{-1/5+\epsilon}\int L
 \ll K^{-1/65+\epsilon}(\log(2K))^{1/13}.                       \tag{17}
$$
This gives decay for the alignment test in Section 6 without
the direct-entry band whenever $\epsilon<1/65$.

An absolute threshold on the correlation through other rows
works as well. The spectral bound and
$\int B^{4/3}\le(\int B)^{2/3}(\int B^2)^{1/3}\ll K^{4/15}$
give $\int\sum_{x\ne y}U_{xy}^2\ll K^{8/5}$. Hence, for $T>0$,
$$
 \int\sum_{x\ne y}G_{xy}^4\mathbf1_{|U_{xy}|>T}
  \le \left(\int D_{13}\right)^{4/13}
       \left(T^{-2}\int\sum_{x\ne y}U_{xy}^2\right)^{9/13}
  \ll K^{32/65} T^{-18/13}(\log(2K))^{2/13}.                   \tag{18}
$$
This already saves a power for $T\ge K^{16/45+\eta}$ with
any fixed $\eta>0$. Neither relaxation alone supplies the
exponent of (3).

### 5.2. Transposing the grid

The same argument gives (1)–(4) for the transposed matrices
and the transposed overlap condition. Indeed the new direction
is $\tau^{-1}$ and the new slopes are
$-\gamma\tau^2(s(b),j(b))$. Prescribing the new direction
still fixes $\tau$, and the slope ratio and the equation for
$e^3$ give exactly (8). Admissibility is unchanged under
transposition and multiplication of the labels by a nonzero
scalar. These are all the sampling properties used in
Sections 2–4, including the complete tenth moment and its
transfer. For the other inputs, $B$ is unchanged by
transposition, and the complete row fourth-moment estimate
applies after interchanging the grid variables and inverting
the complete direction, with the same transfer bound.
The coloring and cleanliness argument exchanges rows and
columns, preserving the uniform bounded-weight hypothesis.
This treats a single common private column with disjoint
row triples. It does not cover simultaneous row and column
overlaps.

## 6. Measuring the selection

The [calculation](checks/aligned_edges.py) uses the same
[inner box and arithmetic law](TWO_ROOT_TAIL.md#5-arithmetic-calculation)
as the preceding two-root computation. Here $1\le m,n\le
\lfloor K^2/8\rfloor$, $(m,n)=1$, $(s,t,r)=(2m,5n,m+7n)$,
$g_0=1$, and all active vectors are used. Directions are
exhaustive and the sign and denominator weights are grouped
by common scale with their exact multiplicities. Traces and
sums are evaluated in double precision. As in that computation,
the tables use the mean over the $N$ active vectors and two
roles, keeping excluded grids at zero with their original
probabilities. Multiply by $2N/K^4$ to obtain $\int$.

### 6.1. The direct entry and the alignment test

Take $\epsilon=1/200$ and
$a=\sum_{c\ne x,y}G_{xc}^2$, $b=\sum_{c\ne x,y}G_{yc}^2$.
Use the following tests with $z=G_{xy}^2$, $u=U_{xy}$.

* The direct entry is **large** if $z>K^{-2/5-\epsilon}$.
  The **band** adds $z<K^{-17/60+\epsilon}$.
* The **angle** test is $|u|>K^{-3/70-\epsilon}\sqrt{ab}$.
  For **alignment** also require
  $\min(a,b)>K^{-1/5-\epsilon}\max(a,b)$ and
  $u^2>K^{6/5-\epsilon}z$.
* **Selected** pairs satisfy the band, alignment, and the
  energy cap $\max(d_x,d_y)\le K^{11/20+\epsilon}$.
  This is the definition of $D_*$ before imposing $E_*$.

Here $D=\sum_{x\ne y}G_{xy}^4$. The last three columns all
give **fourth-power mass** on the indicated pairs, using the
same normalization as $D$.

| $K$ | $p$ | $N$ | Mean $D$ | Mean $D_{13}$ | Band | Band and alignment | Selected |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 7 | 4.08825 | 4113.302 | 0.141413 | 0.00055815 | 0 |
| 6 | 1297 | 11 | 4.01483 | 1964.161 | 0.202923 | 0.00047059 | 0 |
| 7 | 2437 | 22 | 3.98873 | 684.722 | 0.263675 | 0.00034405 | 0 |
| 8 | 4099 | 41 | 3.91730 | 264.150 | 0.322794 | 0.00022113 | 0 |
| 9 | 6571 | 61 | 3.85085 | 117.014 | 0.379081 | 0.00012842 | 0 |
| 10 | 10009 | 89 | 3.79414 | 58.464 | 0.431318 | 0.00006968 | 0 |

Without any band restriction, the fourth-power mass for
the alignment test is 0.016307, 0.008998, 0.004836,
0.002354, 0.001141 and 0.000545 in increasing order of $K$.
At $K=10$ the alignment test retains about 0.0162% of the
band's fourth-power mass and 0.0163% of its ordered pairs.
The full selection is empty at each tested size even before
the sample restriction. The earlier calculation also found
$E_*$ empty. These figures cannot test decay on $E_*$.
Moreover the large-entry cutoff alone retains about 74.9%
of $D$ at $K=10$. The proof uses that larger set and does
not infer any asymptotic exponent from the numerical drop
under alignment.

### 6.2. Reproduction and formal scope

The [archive](checks/aligned_edges.csv) records the mean
number of ordered pairs, the fourth and absolute thirteenth
power sums, and $K^{-1}\sum z u^2$ on each test. No division
by the number of qualifying pairs is made. Run from the
Lean directory. The first command prints CSV and accepts
an optional smaller maximum $K$.

```text
python -B checks/aligned_edges.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [tests](checks/test_aligned_edges.py) enumerate shift
fibers and check the collision bounds on a small prime,
compare the short complete moment with its expansion,
check the pair sums against direct ordered enumeration,
regenerate $K=5$, and compare the unrestricted $D$ and $L$
at each size with the [Gram](checks/private_row_gram.csv)
and [two-root](checks/two_root_tail.csv) archives.

[MixedAlignedEdges.lean](BitstringSieve/MixedAlignedEdges.lean)
checks translation, the determinant equation and forced
direction, reciprocal weights on finite fibers, weighted
Cauchy for the thirteenth moment, the fourth-power cutoff,
the pair factorization and exponent arithmetic. The
extension-field trace estimates, maximal argument, arithmetic
multiplicity bounds, matrix estimates and asymptotic conclusions
are outside Lean.

## 7. Next question

With the private-to-private overlap controlled, a natural
next configuration has exactly one common row which is an
anchor row on one side and private on the other, still with
disjoint column triples. One root is then prescribed by the
opposite anchor. The sum over the common row used in the
two-root reduction changes, so (4) alone does not give
this case.

The [anchor-row calculation](ANCHOR_PIN.md) now reduces
this configuration to a product of three factors. It gives
an unrestricted $O(K^{1/30})$ bound and a power saving
outside a simultaneous tail of two cycle averages.
