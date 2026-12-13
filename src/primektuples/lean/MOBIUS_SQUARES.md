# Möbius cancellation in the dilate squares

I follow the [height band on the two cubic lines](COMMON_HEIGHTS.md#8-the-next-correlation)
at gap two. The Möbius sum has two sources of
cancellation. The diagonal is repeated many times and
disappears identically. Farther from the diagonal, the
signs depend on the actual correlations between traces.

The main results of this calculation for fixed rational
matrices are as follows.

* At the **original parameter**, all the terms with
  $0<|m-n|\le K^{1/36-\epsilon}$ in the lifted square
  are negligible, even summing their absolute costs over
  the Möbius divisors. This also works for
  $0<|a m-b n|\le K^{1/36-\epsilon}$ with any one
  prescribed coprime slope $b/a$ of height at most $J$.
  The line itself can be handled after inversion.
* The matrix of all dilate correlations out to
  $J=\lfloor\sqrt p/2\rfloor$ has Frobenius norm
  $O(K^{-1/9+o(1)})$ in the normalization below. This
  includes the repeated fractions.
* Insert the quadratic phase $e_p(tu^2)$ in each
  dilate sum and use $d^2t$ at divisor $d$. The Möbius
  sum over the **entire band** has root mean square
  $O(K^{-1/9+o(1)})$ over $t$. The requested value is
  $t=0$. The mean square leaves this particular value
  open.

These are analytic arguments for review, using the
previous sixth moment and an energy theorem for
two-dimensional progressions. Section 7 gives the
computations and the scope of the Lean proofs.

## 1. The square at each divisor

Use the [common-cell setup](COMMON_HEIGHTS.md#1-statement).
In particular $p\asymp K^4$ is prime, $G=\mathbb F_p^\times$,
$I=[K,2K)\cap\mathbb Z$, and the primitive vectors have
height $O(K^2)$. The three scalar forms are fixed rational
linear forms, pairwise independent. The expectation uses
the original short coprime denominators $d_0,e$, sign and
the uniform coset parameter $\tau$ from the completed first
denominator. Below $d$ is reserved for a Möbius divisor.

For an active index $i$ consisting of a vector $b_i$ and
common cell $(x_i,y_i)$ let $A_i$ be the clean sum of
the two rectangles through that cell, normalized by
$K^{-4}$ as before. Its first input is
$\xi_i=\gamma\tau s(b_i)(y_i-\tau x_i)$.
Everything is zero on inadmissible grids. Write
$$
 v_\xi=K^{-4}\sum_{i:\xi_i=\xi} A_i,\qquad
 C(a)=\mathbb E\sum_{\xi\in G}v_\xi v_{a\xi},\qquad
 Z_c=\sum_\xi v_\xi .
$$
Here $C$ includes **all** the averages, so it is
$\overline C$ of the preceding note. It is real with
$C(a)=C(a^{-1})$. We will bound it by the envelope
$$
 B(a)=K^{-8}\mathbb E\sum_{i,i'}|A_i A_{i'}|
                    \mathbf1_{\xi_{i'}=a\xi_i}.
$$
The absolute values are taken after adding the shapes
for a given vector and common cell. We use the
[anchored moment estimates](COMMON_HEIGHTS.md#4-using-the-short-denominator)
$$
 \mathbb E\sum_i |A_i|^3\ll K^{17/6},\qquad
 \mathbb E\sum_i A_i^2\ll K^{35/9}.                            \tag{1}
$$

Let $\mathfrak h$ be the minimum height of a signed
fraction modulo $p$ and $F_X=\{a:\mathfrak h(a)\le X\}$.
For $1\le m,n\le J$ define
$$
 L_{mn}=C(m/n)+C(-m/n),\qquad
 W(X,t)=\frac12\mathbb E\sum_{\xi\in G}
    \left|\sum_{u=1}^{X} e_p(tu^2)(v_{u\xi}+v_{-u\xi})\right|^2
$$
where $e_p(x)=\exp(2\pi i x/p)$. Expansion gives
$W(X,t)=\sum_{m,n\le X}e_p(t(m^2-n^2))L_{mn}$,
so $L$ is a real positive semidefinite Gram matrix.
The two simultaneous signs account for the factor $1/2$.

Put $S=F_J\setminus F_K$. For sufficiently large $K$
we have $J>K$ and $2J^2<p$. In this range distinct
reduced signed fractions remain distinct modulo $p$.
The Möbius sum is
$$
 \begin{aligned}
 P(t)&=\sum_{d\le J}\mu(d)
  \left[W(\lfloor J/d\rfloor,d^2t)-W(\lfloor K/d\rfloor,d^2t)\right]\\
 &=\sum_{\substack{1\le m,n\le J\\ \max(m,n)>K\\(m,n)=1}}
       e_p(t(m^2-n^2)) L_{mn},\\
 P(0)&=\sum_{a\in S}C(a).
 \end{aligned}                                                 \tag{2}
$$
Indeed, in the $d$ term lift the two indices $u,v$ to
$m=du,n=dv$. Both $L_{uv}=L_{mn}$ and the displayed
phase are independent of the chosen divisor of $(m,n)$.
Thus the coefficient is $\sum_{d\mid(m,n)}\mu(d)$.
For $m=n>K$ this is zero. In the first line the diagonal
before weighting is exactly
$(\lfloor J/d\rfloor-\lfloor K/d\rfloor)(C(1)+C(-1))$.

One can also delete from each large square all pairs
whose **reduced** height $\max(u,v)/(u,v)$ is at most
$K$, then omit the small square altogether. The same
divisor calculation proves this, and leaves only
$d\le J/(K+1)$. Reduced height and the size of the
indices before reduction play different roles here.

## 2. Multiplicity and the cubic norm of the correlation

For a fixed admissible sample let $n(w)$ count indices
giving input $w$, with zeros for the other field values.
We need
$$
          \max_w n(w)\ll K^{3+o(1)},\qquad
          \sum_w n(w)^2\ll K^{8+o(1)}.                        \tag{3}
$$
The first is the [specified input count](CUBIC_LINES.md#4-counting-the-ways-to-obtain-a-specified-input).
For the second, write $E_\times(f)$ for the sum of
squares of the multiplicative ratio counts
$r_f(a)=\sum_w f(w)f(aw)$, using indicator functions
for sets. All weights here are real and nonnegative.
The number of product coincidences between two weighted
lists is $\sum_a r_f(a)r_g(a)$, bounded by the geometric
mean of their energies.

After clearing a fixed denominator the scalar $s(b_i)$
is an integer of size $O(K^2)$ with $O(K^2)$ vector
lifts per value. The nonzero integers in this range
have energy $K^{4+o(1)}$ at most, by lifting two
congruent products of size $O(K^4)$ and counting divisors.
The other factor belongs to
$$
                 Y_\tau=\{y-\tau x:x,y\in I\}.
$$
This is a proper rank-two arithmetic progression by
admissibility, of size $K^2$ with zero excluded. By
[Alsetri and Shao, Theorem 1.2](https://arxiv.org/pdf/2509.07765#page=3)
its multiplicative energy is
$O((K^4+K^8/p)\log p)$. Cauchy for product coincidences
and the squared vector multiplicity $O(K^4)$ give (3).
The common unit multiplying all the inputs has no effect.

Here is a first consequence. Put $b_w=K^{-4}\sum_{\xi_i=w}|A_i|$
at a fixed sample. By Hölder on each fibre and then Cauchy,
$$
      \sum_w b_w^{3/2}\le
        K^{-6}\left(\sum_w n(w)^2\right)^{1/2}
                  \left(\sum_i |A_i|^3\right)^{1/2}.
$$
In counting measure $\|r_b\|_3\le\|b\|_{3/2}^2$.
For example apply Hölder in $w$ to the three factors
$(b_w b_{aw})^{1/2}, b_w^{1/2}, b_{aw}^{1/2}$, cube
and sum over $a$. Taking the norm after averaging
$r_b$ and using (1) by concavity gives
$$
      \boxed{\|B\|_3\ll K^{-8+16/3+(2/3)(17/6)+o(1)}
                             = K^{-7/9+o(1)}.}                 \tag{4}
$$
In particular $\sum_a B(a)^2\ll K^{-2/9+o(1)}$ by
Hölder over $p-1$ values. To control repeated fractions
we will need a local version of this last bound.

## 3. A set of ratios with small multiplicative energy

For any prescribed $\Omega\subset G$ of size $M$
and energy $E=E_\times(\Omega)$ we have
$$
       \boxed{\sum_{a\in\Omega} B(a)
       \ll K^{o(1)}(K^{-19/9}M+K^{-23/18}E^{1/4}).}            \tag{5}
$$
Here $\Omega$ is fixed independently of $\tau$.
The estimate is useful for sets of size about $K^2$
when the energy is appreciably less than the maximum
$M^3$. We give the proof because the gain will be
small for the strips in Section 4.

### 3.1. Two bounds on a count

Select any two subsets $X,Y$ of indices, possibly
depending on all the parameters. Let $x(w),y(w)$ count
their inputs and let $T$ count pairs with right to
left ratio in $\Omega$. If $z(v)=\sum_{a\in\Omega} x(v/a)$,
then $T=\sum_v y(v)z(v)$. Hence
$$
 \begin{aligned}
 T &\le \|y\|_2 E^{1/4} E_\times(x)^{1/4},\\
 E_\times(x)&\le |X|^2\sum_w x(w)^2,\qquad
 \|y\|_2^2\le |Y|\max_w n(w).
 \end{aligned}
$$
The first line uses the product coincidence bound for
$\|z\|_2^2$. The second follows from $r_x(a)\le r_x(1)$
and $\sum_a r_x(a)=|X|^2$. Using (3) and Cauchy
over the samples gives
$$
     \mathbb E T\le U s_0,\qquad
     s_0=(\mathbb E|X|\ \mathbb E|Y|)^{1/2},\qquad
     U\ll K^{7/2+o(1)} E^{1/4}.                                \tag{6}
$$

For the second count use the
[parallel projection variance](COMMON_HEIGHTS.md#51-the-variance).
Here are details with the energy retained. After clearing
units, the full degree at a left index is at most a
constant times the projection count $D_\tau(w_i)$ from
the points
$$
         (l/a)(x,y),\quad 0<|l|\le C_0K^2,\quad
                       a\in\Omega,\quad x,y\in I ,
$$
each of mass $K^2$, projected by $(u,v)\mapsto v-\tau u$.
The target $w_i$ is the input divided by a common unit.
For right degrees invert $\Omega$. The field mean $m_0$
is $O(K^2 M)$. With masses $\nu(P)$ added at coincident
points,
$$
 \mathbb E_\tau\sum_w(D_\tau(w)-m_0)^2\ll\sum_P\nu(P)^2.
$$
Indeed two distinct points collide for at most one
direction. Expand the square over all directions and
subtract the field mean, then restrict the nonnegative
sum of squares to the prescribed coset.

Group $(x,y)=k z_0$ by primitive ray $z_0$ of height
$h\le 2K$. The rays remain distinct modulo $p$ by
the determinant bound. The integers $kl$ have size
$O(V_h)$ with $V_h=K^3/h$ and multiplicity $K^{o(1)}$.
Their energy is $O(K^{o(1)}(V_h^2+V_h^4/p))$ by
counting congruent integer products as in Section 2.
Cauchy with the energy of $\Omega$ thus gives
$$
 \sum_P\nu(P)^2
 \ll K^{4+o(1)} E^{1/2}
       \sum_{h\le 2K}h(V_h+V_h^2/\sqrt p)
 \ll K^{8+o(1)} E^{1/2}.
$$
Every target $w_i$ has multiplicity $O(K^{3+o(1)})$
by (3). The expected sum of squared deviations over
all indices on either side is consequently bounded by
$V\ll K^{11+o(1)} E^{1/2}$. The degree bound summed
over $X$ and Cauchy give
$\mathbb E T\le m_1\mathbb E|X|+ (V\mathbb E|X|)^{1/2}$
after absorbing constants with $m_1\ll K^2 M$.
The right side gives the same bound with $Y$.
Taking the smaller of the two cardinality means yields
$$
                  \mathbb E T\le m_1s_0+(Vs_0)^{1/2}.          \tag{7}
$$

### 3.2. Interpolation

The excess above $m_1s_0$, when positive, is bounded
by both $Us_0$ and $(Vs_0)^{1/2}$. Multiplying one
copy of the first estimate and two of the second gives
$$
           \mathbb E T\le m_1s_0+(UV)^{1/3}s_0^{2/3}.
$$
Group indices by dyadic $|A_i|$ between $K^{-20}$ and
a constant, discarding smaller values at cost $O(K^{-16})$
by boundedness and the $O(K^6)$ indices. For levels with
upper endpoints $a,b$ use their sets as $X,Y$. Then
$a(\mathbb E|X|)^{1/j}\ll(\mathbb E\sum_i |A_i|^j)^{1/j}$
for $j=2,3$, and likewise for $b,Y$. Sum over the
logarithmically many level pairs and apply (1). We get
the reusable bound
$$
 \sum_{a\in\Omega} B(a)
 \ll K^{o(1)}\left(K^{-37/9}m_1+
                      K^{-55/9}(UV)^{1/3}\right).              \tag{8}
$$
The empty set costs zero. For nonempty sets the discarded
error is absorbed by the given majorants. Inserting (6)
and the projection estimate proves (5).

## 4. A saving at the original phase

Take positive coprime $a,b$ with $A=\max(a,b)\le J$.
For any nonzero integer $r$ with $|r|\le J$,
$$
 \boxed{\sum_{\substack{1\le m,n\le J\\ a m-b n=r}}
            |L_{mn}|\ll K^{-1/36+o(1)} A^{-1/8}.}             \tag{9}
$$
This is uniform in the slope and the offset. In particular
the slope can be selected after computing $C$.

Interchange the two coordinates if necessary, so $b=A$.
Let $\Omega$ be the set of ratios $m/n$ in (9).
The size is $M\ll J/A$ since consecutive solutions have
step $(b,a)$. The ratios are distinct. Indeed a congruent
pair has zero determinant over the integers by the box
size, and two proportional points on the same line of
nonzero offset are equal. Multiplication by $a/b$ turns
the ratios into
$$
                \frac{x+r}{x},\qquad x=bn,\qquad
                   1\le x\le AJ .
$$
Neither factor vanishes in the field. This common
multiplication preserves multiplicative energy.

### 4.1. Quotients of shifted reciprocal values

We use the equal-interval modular hyperbola argument of
[Cilleruelo and Garaev, Theorem 1, equation (4)](https://arxiv.org/pdf/1007.1526#page=2).
Here is the calculation including why we can use just
one interval. For $\alpha\ne1$ the quotient equation is
$$
       (x+r)y=\alpha x(y+r).
$$
Replace $y$ by $Y=-y-r$ as a new variable. Equivalently
$$
       (\alpha-1)xY=r(x+Y)+r^2,\qquad
       xY+c(x+Y)=c_0,\quad
       c=-r/(\alpha-1),\quad c_0=r^2/(\alpha-1).
$$
We have $c_0+c^2=\alpha r^2/(\alpha-1)^2\ne0$
for $\alpha\in G$. Both $|x|,|Y|$ are at most $2AJ$.
The shift $c$ is the same in both factors.

For detail put $L=AJ$ and $Q=\lfloor\sqrt{p/L}\rfloor$.
By pigeonholing multiples of $c$ choose $1\le q\le Q$
with $q c\equiv u\bmod p$, $|u|\ll p/Q$. The integer
$q xY+u(x+Y)$ has fixed residue $q c_0$ and size
$O(QL^2+pL/Q)$. Thus it has
$O(1+L^{3/2}/\sqrt p)$ possible lifts $v$. Each yields
$$
                     (q x+u)(qY+u)=qv+u^2 .
$$
The right side is nonzero modulo $p$ and of polynomial
size in $K$, so each lift permits $K^{o(1)}$ pairs
by divisor counting. This proves that every quotient
except one has multiplicity at most $K^{1+o(1)} A^{3/2}$.
At one the multiplicity is $M$. Consequently
$$
     E_\times(\Omega)\ll M^2+K^{1+o(1)}A^{3/2}M^2
                         \ll K^{5+o(1)} A^{-1/2}.
$$
Apply (5) to $\Omega$ and $-\Omega$. The two terms are
$K^{-1/9+o(1)}/A$ and $K^{-23/18+5/4+o(1)} A^{-1/8}$.
This proves (9).

### 4.2. Applying the strip bound before inversion

At divisor $d$, use $m=du,n=dv$ as in (2). Every pair
in the lifted annulus occurs at most as many times as
there are divisors of $(m,n)$, a factor $K^{o(1)}$.
In fact on the line of offset $r$ we have $d\mid r$.
For any $1\le R\le J$, (9) gives
$$
 \sum_{d\le J}|\mu(d)|
 \sum_{\substack{K<d\max(u,v)\le J\\0<d|a u-b v|\le R}}
               |L_{uv}|
      \ll K^{-1/36+o(1)} R A^{-1/8}.                           \tag{10}
$$
This tends to zero for $R\le K^{1/36-\epsilon}$.
It remains valid with any phases of modulus at most one.
On the central line $a m=b n$, inversion itself leaves
at most the pair $(b,a)$ if $A>K$, of cost
$O(K^{-23/18+o(1)})$ by (5) for singletons. For $a=b=1$
the whole line disappears. Taking absolute values before
the divisor sum on the central line would miss this fact.

The width in (10) is in **lifted** integer coordinates.
A fixed width in every unscaled square would become a
different, wider condition at large $d$.

## 5. All repeated fractions in squared norm

The height set $F_H$ has additional structure. For
$1\le H\le J$ we claim
$$
          \sum_{a\in F_H} B(a)
         \ll K^{o(1)}(K^{-19/9}H^2+K^{-10/9}H).                \tag{11}
$$
This extends the range used for the saving in the
[previous height calculation](COMMON_HEIGHTS.md#1-statement).
Large values of the right side will only be used
together with (4).

Use (8) with $m_1\ll K^2H^2$. A full row degree is
at most $|F_H|^{1/2}(\sum n(w)^2)^{1/2}$ by Cauchy
and the targets being distinct. This also holds for
columns, so we may take $U\ll K^{4+o(1)}H$.
For the variance use the
[integer product count on each ray](COMMON_HEIGHTS.md#51-the-variance)
instead of Cauchy with $E_\times(F_H)$. In detail, use
all numerator and denominator pairs, allowing repeats,
in the projection majorant. At height $h$ the numerator
after multiplying by $kl$ has size $O(V_h H)$ and
multiplicity $K^{o(1)}$. Equating two fractions means
equating two integer products of size $O(V_h H^2)$
modulo $p$. Each has $K^{o(1)}$ decompositions. Summing
over rays and restoring the masses gives
$$
 \sum_P\nu(P)^2\ll K^{4+o(1)}
       \sum_{h\le 2K}h\big(V_h H^2+V_h^2 H^4/p\big)
           \ll K^{o(1)}(K^8 H^2+K^6 H^4).
$$
All factors in these products are units. In particular
the bound still applies when the integer products
exceed $p$. Thus $V\ll K^{o(1)}(K^{11}H^2+K^9 H^4)$.
The two deviation terms of (8) become
$K^{-10/9}H$ and $K^{-16/9}H^{5/3}$ up to $K^{o(1)}$.
The latter is dominated by the former for $H\le K$
and by $K^{-19/9}H^2$ for $H\ge K$. This proves (11).

Now use the following local square estimate throughout
the range.
$$
           \boxed{\sum_{a\in F_H} B(a)^2
                        \ll K^{-20/9+o(1)} H.}                 \tag{12}
$$
For $H\le K$, $B(a)\le B(1)$ by Cauchy, and
$B(1)\ll K^{-10/9+o(1)}$ by (11) at one. Multiply by
(11). For $H\ge K$ apply Cauchy in the form
$$
   \sum_{a\in F_H} B(a)^2
       \le \left(\sum_{a\in F_H} B(a)\sum_{a\in G} B(a)^3\right)^{1/2}.
$$
Equations (11) and (4) give exactly (12).

For $1\le X\le J$ the multiplicity of a reduced ratio
of height $h$ among the signed fractions is $\lfloor X/h\rfloor$.
Therefore, by (12) in dyadic height ranges,
$$
 \boxed{\sum_{m,n\le X}|L_{mn}|^2
      \le 2\sum_{a\in F_X}\lfloor X/\mathfrak h(a)\rfloor B(a)^2
      \ll K^{-20/9+o(1)} X.}                                  \tag{13}
$$
In particular the Frobenius norm at $J$ is at most
$K^{-1/9+o(1)}$. Even summing the **squared** norms
over $X=\lfloor J/d\rfloor$ for all $d\le J$ costs only
$K^{-2/9+o(1)}$. The harmonic sum over $d$ is absorbed
in $K^{o(1)}$.

## 6. Quadratic phases across the whole band

The following stronger form of the mean-square estimate
holds for the sum in (2). Let $P_D(t)$ denote its first
line truncated at $d\le D$ with the diagonal of each
difference removed. For $D=J$, $P_J(t)=P(t)$ since the
full diagonal cancels. Then
$$
          \boxed{\frac1p\sum_{t\in\mathbb F_p}
                     \max_{D\le J}|P_D(t)|^2
                         \ll K^{-2/9+o(1)}.}                  \tag{14}
$$
This estimate even allows replacing $\mu(d)$ by any
prescribed coefficients of modulus at most one in
the off-diagonal sums. Thus it measures cancellation
from the quadratic phase. The arithmetic role of
$\mu$ in (2) is exact selection of primitive pairs.

For any interval of divisors, expand into terms $(d,u,v)$
with $m=du$, $n=dv$, $m\ne n$. Orthogonality in $t$
groups them by $m^2-n^2$ modulo $p$. These differences
have absolute value less than $p/2$, so a nonzero
residue fixes the signed integer difference if it occurs.
Its factorization $(m-n)(m+n)$ gives at most $K^{o(1)}$
pairs. Each pair allows only $K^{o(1)}$ divisors $d$.
By Cauchy in each frequency the mean square is at most
$$
           K^{o(1)}\sum_{d\ {\rm in\ interval}}
                   \sum_{u,v\le J/d}|L_{uv}|^2 .
$$
Pad the divisor list by zeros up to the next power of two.
Each prefix is a disjoint union of at most one dyadic
interval per level. Cauchy bounds the squared maximum
by $O(\log(2J))$ times the sum of squared interval
sums over all levels. At each level the intervals
partition the divisors. Apply (13) and sum over levels
to obtain (14). The proof also survives deletion of
any prescribed set of lifted pairs, including the strips
in (10).

For $0<\eta<1/9$, the fraction of phases with any
prefix exceeding $K^{-\eta}$ in magnitude is
$O(K^{-2/9+2\eta+o(1)})$. This conclusion does not
identify any particular phase as typical.

## 7. Numerical and formal checks

The [calculation](checks/mobius_squares.py) uses the
[earlier fixed matrices, primitive sample and factor 256](COMMON_HEIGHTS.md#7-numerical-and-formal-checks).
For every admissible $\tau$ it lists the two rectangles
at each anchor by their private corners. For a fixed
first rectangle, summing the other rectangles by row
and column excludes shared edges. A bit mask then removes
the remaining input coincidences, keeping just the
forced shared $s$ input. Both rectangles are checked for
internal coincidences first. There are $(K-1)^2$ possible
private corners per anchor. The signed 64-bit masks in
this implementation allow up to 63.

A cyclic autocorrelation in multiplicative order computes
[all the values of $C$](checks/mobius_correlations.csv).
The [individual divisors](checks/mobius_scales.csv) and
the [summary](checks/mobius_squares.csv) are computed
from this archive. All entries in the next two tables
other than $K,J$ and counts are in units of $10^{-6}$.

The first three numerical columns after $J$ take the
sum of absolute values over $d$ **after** multiplying by
$\mu(d)$. They use respectively the first line of (2),
its version with the diagonal subtracted, and the shorter
version keeping only reduced heights above $K$ within
each large square. All three have the same signed sum.

| $K$ | $J$ | Raw | Diagonal removed | Reduced height above $K$ | Signed $P(0)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 8 | 992.140663 | 13.794055 | 13.506928 | −13.506928 |
| 5 | 12 | 1142.394637 | 1.791356 | 0.578025 | 0.554682 |
| 6 | 18 | 834.779957 | 0.466649 | 0.170468 | −0.170468 |
| 7 | 24 | 702.022160 | 0.400780 | 0.028774 | −0.001549 |
| 8 | 32 | 594.586845 | 0.013754 | 0.018502 | −0.006119 |

At $K=6$ the two nonzero terms of the shorter version
have the same sign after weighting. At $K=7$ they are,
now in units of $10^{-9}$,
$$
              -15.161462 + 9.596918 + 4.016012
                              \simeq -1.548532.
$$
This is about $5.4\%$ of their absolute sum.
At $K=8$ the same comparison is
$-12.310705+2.730665+3.460901\simeq-6.119139$,
about $33.1\%$ in absolute value. Removing the smaller
fractions before summation can even increase the sum of
absolute values, as happens at $K=8$. With only one to
three surviving divisors these short sums show no
reliable asymptotic trend.

The next table splits the primitive sum at $|m-n|=1$.
The count in the last column includes zero and gives
the number of phases satisfying $|P(t)|\ge|P(0)|$.
The root mean square uses the full sum at each phase.

| $K$ | Distance one | Distance above one | Phase RMS | Phase count |
| ---: | ---: | ---: | ---: | ---: |
| 4 | −3.174107 | −10.332822 | 8.225562 | 17 of 257 |
| 5 | −0.000759 | 0.555441 | 0.627261 | 247 of 631 |
| 6 | −0.079018 | −0.091449 | 0.148813 | 315 of 1297 |
| 7 | 0.015968 | −0.017517 | 0.038794 | 2335 of 2411 |
| 8 | 0.001192 | −0.007312 | 0.013945 | 2719 of 4099 |

The [tests](checks/test_mobius_squares.py) compare the
masked rectangle sums with direct shape enumeration,
recover the earlier height bins, compare the phase
transform with literal twisted squares, and check
divisor multiplicities, the prefix estimate, the
slope congruence, incidence inequalities, a constant
vector and the archives.

[MixedMobiusSquares.lean](BitstringSieve/MixedMobiusSquares.lean)
checks the Möbius divisor coefficient and its weighted
exchange on a finite region, diagonal cancellation, the
lifted phase identity, an orthogonal sum identity over
the reals, the two hyperbola identities, interpolation,
the local Cauchy inequality and exponent arithmetic.
For real coefficients the real orthogonal identity applies
to the cosine-plus-sine transform, whose squared norm
agrees with that of the complex transform by pairing
$t$ and $-t$. The finite-field energy theorem, trace
estimates, counting arguments and asymptotic conclusions
remain outside Lean.

From this directory the following commands print the
three tables and run the checks. The last two table
commands read the archived correlations.

```text
python -B checks/mobius_squares.py --correlations
python -B checks/mobius_squares.py --scales
python -B checks/mobius_squares.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. What is missing at phase zero

Here is a test of what the estimates can imply. Replace
the input vector by the deterministic constant
$v_\xi=1/(p-1)$. Then $C(a)=1/(p-1)$ for every ratio,
$W(X,0)=2X^2/(p-1)$, and
$$
          P(0)=\frac{|F_J|-|F_K|}{p-1}\asymp 1 .
$$
This example satisfies the correlation bounds (4), (5),
(11)–(13) and hence the same phase bound (14). Its
diagonal cancels just as in (2). It shows why neither
the divisor identity nor a small phase mean square
by itself gives smallness at zero. It is an example
for the abstract input vector, with no assertion that
it arises from the Kloosterman traces.

For the actual weights set $q=p-1$, $\delta=|S|/q$.
Orthogonality on $G$ gives the exact separation
$$
 \begin{aligned}
 P(0)&=\delta\,\mathbb E Z_c^2+
 \frac1q\sum_{\chi\ne1}
    \mathbb E\left|\sum_\xi v_\xi\chi(\xi)\right|^2
       \sum_{a\in S}\overline{\chi(a)},\\
 \sum_{a\in S}\overline{\chi(a)}
 &= (1+\chi(-1))\sum_{d\le J}\mu(d)
    \left(\left|\sum_{n\le J/d}\chi(n)\right|^2
            -\left|\sum_{n\le K/d}\chi(n)\right|^2\right).
 \end{aligned}
$$
In particular odd characters disappear. The constant
term has a coefficient bounded below. A next target is
to control the alignment of the trace energies with
these signed short character sums for the **nontrivial
even characters**. One also needs a bound for $P(0)$
on the remaining pairs of (2). Smallness of both
would control the clean square and hence the two cubic
lines by [the partner estimate](COMMON_HEIGHTS.md#1-statement).
Both bounds and the prime-tuple conjecture remain open.

The [phase-zero calculation](PHASE_ZERO.md) centers the
two nonprincipal lists, bounds the energy at large
character orders and separates the contribution between
orders from the pairing within each order.
