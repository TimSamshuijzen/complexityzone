# Signed sums at large rational height

The [relative direction problem](DIRECTION_LAGS.md#7-next-question)
asks for cancellation between two independent samples with
the same physical anchors. The largest sets of ratios have
height comparable to $\sqrt p$. A bound by the number of
ratios loses almost a factor $p$ there.

Here is a reduction that uses the signs and works for **any**
set of relative directions, including the entire large-height
tail. Group the primitive vectors at a cell by their first
scalar. Within one such group take the inner product of the
two lists of anchored rectangle sums at the two samples.
Call it $u$. Its first absolute moment is $O(K^{-2})$ for
each cell and scalar.

* The contribution in which both inner products have size
  at most $K^{-2+1/36}$ costs $O(K^{-1/36+o(1)})$.
  The bound even sums absolute values **over the relative
  directions**, after summing with signs over the scalar pairs.
* For each fixed cell and scalar the probability that the
  inner product exceeds that threshold in absolute value
  is $O(K^{-1/36})$. The remaining term has at least one
  such large inner product. The probability bound gives no
  corresponding bound on its weighted contribution.

The analytic step is a fourth moment of the character
coefficients of $F(g)F(\rho g)$, where $F$ is the signed
height test of a triple. It yields cancellation in a matrix
on the **short first scalars**. Sections 2–3 prove this using
the rational fractions in the test. Section 4 proves the
first absolute moment even at a prescribed primitive vector.
The large inner products remain an open problem. The
asymptotic arguments are for review and are outside Lean.

## 1. The sum and the cutoff

Use the [original law at gap two](DIRECTION_LAGS.md#1-the-probability-law-and-the-estimate).
Here $p\asymp K^4$ is prime, $p\equiv1\bmod 6$, $G=\mathbb F_p^\times$,
$H=\{\pm1,\pm\zeta,\pm\zeta^2\}$ with $\zeta$ of order three,
$N=K^2$, $J=\lfloor\sqrt p/2\rfloor$. For $g\in G$ put
$$
 \mathfrak h(g)=\min_{m/n=g\bmod p}\max(|m|,n),\qquad
 \mathfrak h_H(g)=\min_{a\in H}\mathfrak h(ag)
$$
using integer $m$ and positive $n$ prime to $p$. Set
$$
 h(g)=\mathbf1_{K<\mathfrak h(g)\le J},\qquad
 F(g)=\frac{h(\zeta g)+h(\zeta^2g)-2h(g)}3 .
$$
Use zero at $0,\infty$. The mean of $F$ on $G$ is zero.
The numerical large-height cutoff here is $\mathfrak h_H(\rho)>J$.
The theorem also works at every other cutoff.

The two samples $\omega=(\gamma,\tau)$ and
$\omega'=(\gamma',\tau')$ are independent with the original
short denominators and signs. Conditional on $d,e$ the direction
$\tau$ is uniform on $(e/d)G^2$. The scale is
$\gamma=2\sigma g_0/(1080e^3)$ as before. In particular
each direction has marginal probability $O(1/p)$, with no
assumption that the scales and directions are independent
**within** a sample.

Use the primitive box and fixed independent pairs of forms
$s,t,r$ from the earlier note. Write $a_{bz}(\omega)$ for the
[clean normalized weight](COMMON_HEIGHTS.md#1-statement) through
$z=(x,y)\in I^2$, $I=[K,2K)\cap\mathbb Z$. It is a sum of
16-trace products divided by $K^4$ and is zero on inadmissible
grids. Only vectors with nonzero pairwise distinct scalar
values matter since the three slots at the anchor must be
distinct. Clear a fixed denominator in the first form, writing
$\ell_b$ for the resulting nonzero integer. Its ratios are
unchanged. Place all these integers in
$$
 \mathcal L=\{\ell\in\mathbb Z:1\le|\ell|\le C N\},
                   \qquad L=|\mathcal L|\asymp N.
$$
Here $C$ is fixed, large enough to contain the range.
Unused scalar values have zero weight. Define the signed
inner products and their total absolute mass at one cell by
$$
 u_z(\ell)=\sum_{b:\ell_b=\ell}a_{bz}(\omega)a_{bz}(\omega'),
          \qquad P_z=\sum_{\ell\in\mathcal L}|u_z(\ell)|.       \tag{1}
$$
The set of $b$ with one $\ell$ is called a fibre below.

For nonparallel $z,z'$ put
$$
 M(v)=\frac{y'-x'v}{y-xv},\quad
 \rho=\frac{M(\tau')}{M(\tau)},\qquad
 f_c(v)=F(cM(v))-\mathbb E_{w\in vG^2}F(cM(w)).
$$
The test depends on $z,z'$, suppressed in the notation.
For the scalar ratio $c=m/\ell$ set
$$
 T_{\ell m}=f_{m/\ell}(\tau) f_{m/\ell}(\tau').
$$
Whenever one of $M(\tau),M(\tau')$ is zero or infinite, set
the matrix to zero and ignore the pair. One grid is then
inadmissible. The lag $\rho$ is independent of the two scalar
indices since the factor $m/\ell$ cancels. This allows the
exact regrouping of [the signed contribution at lag $d_0$](DIRECTION_LAGS.md#5-the-remaining-correlation-by-relative-direction)
as
$$
 D(d_0)=K^{-4}\sum_{z,z'\ {\rm nonparallel}}
      \mathbb E_{\omega,\omega'}\mathbf1_{\rho=d_0}
          \sum_{\ell,m\in\mathcal L}u_z(\ell)T_{\ell m}u_{z'}(m).
                                                                  \tag{2}
$$
Indeed expand the two inner products in (1). The same $b$
occurs at both samples on each side, and the two centered
tests depend on the vectors only through the scalar ratio.

For $R\ge1$ put $v_z(\ell)=u_z(\ell)\mathbf1_{|u_z(\ell)|\le R/N}$.
Write $D_{\le R}$ for (2) with both $u$'s replaced by $v$'s,
and $D_{>R}=D-D_{\le R}$. Thus $D_{>R}$ includes the two
mixed cases as well as the case where both entries are large.
The estimate is
$$
 \boxed{\begin{aligned}
   \sum_{d_0\in G}|D_{\le R}(d_0)|&\ll K^{-1/16+o(1)} R^{5/4},\\
   \sup_{z,\ell}\mathbb P\{|u_z(\ell)|>R/N\}&\ll R^{-1}.
 \end{aligned}}                                                 \tag{3}
$$
The first line saves a power for $R\le K^{1/20-\epsilon}$.
The choice $R=K^{1/36}$ balances the two displayed bounds.
Neither the proof nor the cutoff changes the denominator law.

## 2. A fourth moment for the height test

All averages on $G$ in this section are uniform. Use
$\widehat f(\chi)=\mathbb E_g f(g)\overline{\chi(g)}$.
Write
$$
 \begin{aligned}
 B(x,y)&=\mathbb E_g F(g)F(gx)F(gy)F(gxy),\\
 F_x(g)&=F(g)F(gx).
 \end{aligned}
$$
We will show
$$
 \boxed{\mathbb E_x\sum_\chi |\widehat{F_x}(\chi)|^4
            =\mathbb E_{x,y}|B(x,y)|^2
            \ll K^{-1/4+o(1)}.}                               \tag{4}
$$
The equality follows from
$B(x,y)=\mathbb E_g F_x(g)F_x(gy)$ and Parseval. The
inequality needs the arithmetic form of $F$.

### 2.1. Short character averages

For $1\le U<p$ write
$\beta_U=\max_{\chi\ne1}|\mathbb E_{1\le n\le U}\chi(n)|$.
The [Burgess bound, parameter two](https://people.kth.se/~kurlberg/expsum/burgess.pdf#page=1)
gives
$$
         \beta_U\ll \min(1,K^{3/4+o(1)}U^{-1/2}).              \tag{5}
$$
The same estimate holds for the symmetric signed interval
excluding zero, since the two halves differ by $\chi(-1)$.
Also
$$
                \|\widehat F\|_\infty\ll K^{-1/2+o(1)}.       \tag{6}
$$
For the principal character use the zero mean. For the others
use the [short fraction expansion](PHASE_ZERO.md#1-centering-the-actual-lists).
Indeed for a test $\Psi$ and an integer $X\le J$,
$$
 \mathbb E_g\mathbf1_{\mathfrak h(g)\le X}\Psi(g)
   =\frac1{p-1}\sum_{\epsilon=\pm1}\sum_{d\le X}\mu(d)
         U^2\mathbb E_{m,n\le U}\Psi(\epsilon m/n),
                         \qquad U=\lfloor X/d\rfloor .        \tag{7}
$$
Both integers in the last average are positive. Distinct signed
reduced fractions represent different residues by $2J^2<p$.
Möbius inversion gives (7). For a nonprincipal character the
last average has absolute value at most $\beta_U^2$.
Sum $O(K^{3/2+o(1)}U)$ over $d\le X$ and divide by $p-1$.
Use $X=J,K$ and the three rotations to obtain (6).

### 2.2. Keeping the two numerator copies

For $\lambda\in G$ define
$$
 W_{U,\lambda}(x,y)=\mathbb E_{m,n\le U}
     F(\lambda mx/n)F(\lambda my/n)F(\lambda mxy/n).
$$
We claim, with the $L^2$ norm in uniform $x,y$,
$$
       \|W_{U,\lambda}\|_2^2
            \le \beta_U+\beta_U^2+\|\widehat F\|_\infty^2.    \tag{8}
$$
Use Cauchy in the denominator $n$ before squaring the numerator
average. For each pair $m,m'$ let
$A(g)=F(\lambda m g)F(\lambda m'g)$. With $X=x/n$ and
$Y=y/n$, the resulting upper bound is the average over $m,m'$
of
$$
 \mathbb E_{n\le U}\mathbb E_{X,Y\in G} A(X)A(Y)A(nXY)
     =\sum_\chi \widehat A(\chi)\widehat A(\bar\chi)^2
                              \mathbb E_{n\le U}\chi(n).
$$
The nonprincipal terms cost at most $\beta_U$ since $A$ is
real, $|\widehat A|\le1$ and $\sum|\widehat A|^2\le1$.

The principal term is bounded above by $|\mathbb E A|^2$.
Write $b_\chi=|\widehat F(\chi)|^2$. Its average bound over
the two numerator copies is
$$
 \mathbb E_{m,m'\le U}\left|\sum_\chi b_\chi\chi(m'/m)\right|^2
 =\sum_{\chi,\psi} b_\chi b_\psi
          |\mathbb E_{m\le U}(\chi\bar\psi)(m)|^2
 \le \|\widehat F\|_\infty^2+\beta_U^2 .
$$
Here $\sum b_\chi\le1$ and the $\chi=\psi$ terms cost at most
$\max b_\chi$. This proves (8).

Expand **only the first** $F(g)$ of $B(x,y)$ by (7), with
both endpoints of the band and the rotations. The other three
factors give precisely $W_{U,\lambda}$ for suitable $\lambda$.
By (5), (6), (8) and $\beta_U\le1$,
$$
 \begin{aligned}
 \|B\|_2
   &\ll \frac{K^{o(1)}}p\sum_{X\in\{K,J\}}\sum_{d\le X}
            U^2\left(K^{3/8}U^{-1/4}+K^{-1/2}\right)\\
   &\ll \frac{K^{o(1)}}p (K^{3/8}J^{7/4}+K^{-1/2}J^2)
      \ll K^{-1/8+o(1)}.
 \end{aligned}
$$
The $d^{-7/4}$ and $d^{-2}$ sums are bounded. Squaring proves
(4). The fourth moment covers all relative directions, including
the ones of large height.

## 3. Cancellation on the short scalar matrix

For any fixed nonparallel cells the matrix $T$ of Section 1
satisfies
$$
       \boxed{\mathbb E_{\omega,\omega'}
             \left(\frac{\|T\|_{\rm op}}{N}\right)^4
                   \ll K^{-1/4+o(1)}.}                        \tag{9}
$$
This is a norm on the $L$ scalar positions, using the usual
Euclidean norm. The constants allow $L\asymp N$.

### 3.1. Four entries

First remove the two centering constants and let
$$
            T^0_{\ell m}=F(a m/\ell)F(b m/\ell),
            \quad a=M(\tau),\quad b=M(\tau').
$$
For an upper bound on the expected fourth trace we may use
independent uniform $a,b\in G$ up to a constant. Indeed $M$
permutes the projective line, each direction has mass $O(1/p)$,
and the fourth trace is nonnegative. This domination takes
place **before** expanding the trace into signed terms.

For a real matrix $P$,
$$
 \|P\|_{\rm op}^4\le\operatorname{tr}((PP^\mathsf T)^2)
    =\sum_{u,v,w,z}P_{uw}P_{vw}P_{uz}P_{vz}.
$$
Here $u,v,w,z$ are scalar indices. For the factor from $a$
the four arguments are $g,gx,gy,gxy$ with
$g=aw/u,\ x=u/v,\ y=z/w$. The factor from $b$ gives an
independent copy with the same $x,y$. Consequently
$$
 L^{-4}\mathbb E_{a,b\in G}
        \operatorname{tr}((T^0(T^0)^\mathsf T)^2)
      =\mathbb E_{x,y\sim\nu} B(x,y)^2,                       \tag{10}
$$
where $x,y$ are independent and $\nu$ is the law of a ratio
of two independent uniform elements of $\mathcal L$.

### 3.2. Why the short ratios suffice

For fixed $x$, the Fourier coefficients in $y$ of $B(x,y)$
are $|\widehat{F_x}(\chi)|^2$. They are nonnegative and sum
to $B(x,1)\le1$. Squaring convolves this list with itself.
Thus $B(x,y)^2$ has nonnegative coefficients summing to
at most one. The same holds in $x$ for fixed $y$ by symmetry.
For nonprincipal $\chi$,
$$
       |\mathbb E_{v\sim\nu}\chi(v)|
           =|\mathbb E_{\ell\in\mathcal L}\chi(\ell)|^2
                 \ll K^{-1/2+o(1)}
$$
by (5). Replace $\nu$ with uniform measure in each variable
in succession. The cost in (10) is $O(K^{-1/2+o(1)})$.
Now apply (4). This proves the claimed fourth moment for $T^0$.

### 3.3. Centering in the actual square classes

Write $d_C(c)=\mathbb E_{v\in C} F(cM(v))$. By the earlier
[direction mean estimate](PARTIAL_TRIPLES.md#2-cancellation-on-the-actual-direction-coset)
with the trivial direction frequency,
$\sum_{c\in G}|d_C(c)|^2\ll1$ for each of the two classes.
For clarity, that estimate expands the mean-zero $F$ in
characters of $G$. On each nontrivial character the average
over $C$ of $\chi(M(v))$ is $O(p^{-1/2})$, by the two distinct
nonzero roots and the quadratic class mask. Parseval then
gives the stated sum of squares.

Each ratio $m/\ell$ has at most $L$ representations, since
$\ell$ determines $m$ and the short scalar interval reduces
injectively. Therefore each of the three centering terms in
$T-T^0$ has squared Frobenius norm $O(L)$, bounding any
other factor by one. This costs $O(N^{-2})$ in the fourth
power of the normalized operator norm. The triangle inequality
proves (9). All direction averages in (9) use the original
two samples. No shift of the band or averaging in the prime
was used.

## 4. A first moment at a single primitive vector

Here a uniform estimate on individual anchors is useful.
I claim
$$
           \boxed{\mathbb E_\omega |a_{bz}(\omega)|
                                        \ll K^{-2}}            \tag{11}
$$
for **each** allowed $b,z$. The [earlier first moment](DIRECTION_LAGS.md#21-a-first-absolute-moment)
summed in $b$ permits a small exceptional set of vectors.
We can avoid that exception by first enforcing cleanliness
separately inside each rectangle.

### 4.1. Clean single rectangles

Fix $d,e,\sigma,b,z$ with the three scalars nonzero and
distinct. Give one rectangle $R$ through $z$ its product
$w_R$ of eight normalized Kloosterman traces with forms
$s,t$ or $s,r$, including the admissible grid mask and
requiring eight distinct values inside $R$. For any family
$\mathcal A$ of $M_0$ such rectangles with the same two forms,
chosen independently of $\tau$,
$$
     \mathbb E_{\tau\in C}\left|\sum_{R\in\mathcal A} w_R\right|^2
                        \ll M_0+K^{-2}M_0^2.                  \tag{12}
$$
Each argument has the polynomial
$\gamma j(b)\tau(y_0-\tau x_0)$ for a slot at $(x_0,y_0)$.
If two polynomials coincide identically inside $R$, the weight
is zero. Otherwise the extra mask for equality within $R$
removes only $O(1)$ directions, uniformly for the rectangle.
For two surviving rectangles with different sets of eight
polynomials there is a singleton. The
[quadratic trace estimate](CUBIC_LINES.md#2-a-trace-estimate-for-quadratic-inputs)
gives $O(K^{-2})$ for that pair, including the grid mask.
The further $O(1)$ excluded directions cost $O(1/p)$.
For a fixed rectangle at most eight partners can have the
same polynomial set. The partner's $s$ slot at its opposite
corner is one of those eight polynomials, and its two
coefficients determine the corner since $\gamma s(b)\ne0$.
This proves (12), also when the ratio of the two forms is
a ratio of short grid coordinates.

### 4.2. Removing extra overlaps and cross collisions

Take the two sums of clean single rectangles for $(s,t)$
and $(s,r)$. By (12) with $M_0=O(K^2)$ their product has
first absolute moment $O(K^2)$. The normalization for the
anchored product is $K^{-4}$.

The product includes pairs sharing a private row. For each
fixed private row each sum has $O(K)$ rectangles, so (12)
and Cauchy bound the first absolute moment of that row's
product by $O(K)$. Sum over the $O(K)$ rows. The identical
argument with a fixed private column bounds pairs sharing
a column. The intersection has $O(K^2)$ pairs and bounded
weights. Inclusion-exclusion therefore costs $O(K^{-2})$
after normalization.

For pairs with both private rows and columns different,
remove the remaining cross collisions, ignoring the intended
double slot at $z$. If a polynomial equality is not an
identity, it costs $O(1/p)$ in the direction mean per pair.
For an identity between slots of different forms with scalar
values $j,j'$ we need
$$
                   j x_1=j'x_2,\qquad j y_1=j'y_2.
$$
Both anchor coordinates are nonzero and $j\ne j'$. A row
equation with both coordinates fixed to the anchor is
impossible. Otherwise it leaves at most $O(K)$ choices of
the two private rows, since at least one appears, and
its nonzero coefficient determines it. Likewise the column
equation leaves $O(K)$ choices. The two rectangles have
separate private coordinates. Thus each identity costs only
$O(K^2)$ shapes at this fixed anchor and vector. Equal forms
at distinct cells cannot collide on an admissible grid.
This proves (11), already for fixed denominators and sign.

### 4.3. The two-sample consequence

There are $O(N)$ vector lifts of a prescribed $\ell$ because
one fixed nonzero linear form is prescribed in a box of side
$O(N)$. By independence of the samples and (11),
$$
 \mathbb E_{\omega,\omega'}|u_z(\ell)|
       \le \sum_{b:\ell_b=\ell}(\mathbb E_\omega |a_{bz}|)^2
            \ll N^{-1},\qquad \mathbb E P_z\ll1.              \tag{13}
$$
This gives the probability bound in (3) by Markov. It is
uniform in the choice of cell and scalar before sampling.

## 5. The signed bound and what survives

Put $q=\|T\|_{\rm op}/N$ and $U_z=\sqrt N\|v_z\|_2$.
The entry cutoff first gives $U_z\ll R$ by the length
of $\mathcal L$. It also gives
$$
    U_z^2\le R P_z,\qquad
    U_z\ll R^{5/8}P_z^{3/8}.                                 \tag{14}
$$
The second bound takes the geometric mean of the first two
bounds on $U_z$ with weights $1/4$ and $3/4$.
For each fixed pair of cells, Hölder with exponents
$4,8/3,8/3$ and (9), (13) give
$$
 \begin{aligned}
 \mathbb E\left|\sum_{\ell,m}v_z(\ell)T_{\ell m}v_{z'}(m)\right|
 &\le \mathbb E\,q U_z U_{z'}\\
 &\ll R^{5/4}(\mathbb E q^4)^{1/4}
            (\mathbb E P_z)^{3/8}(\mathbb E P_{z'})^{3/8}\\
 &\ll R^{5/4}K^{-1/16+o(1)} .
 \end{aligned}
$$
The two cells need no independence. At this stage the signed
sum over both scalar indices has already been taken. For each
sample pair and cell pair there is just one lag in (2), so
summing the absolute values over lags costs no more than this
bound times $K^{-4}$ summed over $O(K^4)$ cell pairs. This
proves (3).

In particular, at $R=K^{1/36}$ for any set $\mathcal T\subset G$,
$$
 \boxed{\displaystyle
       \sum_{\rho\in\mathcal T} D(\rho)
          =\sum_{\rho\in\mathcal T}D_{>R}(\rho)
                                  + O(K^{-1/36+o(1)}).}       \tag{15}
$$
This applies to $\mathfrak h_H(\rho)>J$, to arbitrary unions
of shells, and to the entire complement of $H$. There is an
important difference between the two lines of (3). The first
bounds a weighted sum. The second controls a probability,
so large values on the exceptional event can still account
for the main contribution.

By [the lag identity and its diagonal bound](DIRECTION_LAGS.md#51-character-twists-after-grouping-into-triples)
we have
$$
         \mathcal S=\sum_{\rho\notin H}D_{>R}(\rho)
                            +O(K^{-1/36+o(1)}).                \tag{16}
$$
A signed $o(1)$ estimate on the right would suffice for the
partial-triple problem via [the covariance reduction](DIRECTION_LAGS.md#22-the-earlier-losses-in-the-reduction).
Equation (16) uses all nonidentity quotient classes, including
intermediate heights. An estimate just for $\mathfrak h_H>J$
would address one part of that problem.

### 5.1. A direct consequence before squaring

There is a separate, somewhat larger cutoff for the original
[signed sum $\Delta(F)$](PARTIAL_TRIPLES.md#1-the-signed-sum-before-averaging).
Here there is only one sample. Define
$$
          w_z(\ell)=N^{-1}\sum_{b:\ell_b=\ell}a_{bz}(\omega).
$$
The nonparallel part of $\Delta(F)$ is exactly
$$
 K^{-4}\sum_{z,z'\ {\rm nonparallel}}\mathbb E_\omega
       \sum_{\ell,m} w_z(\ell)F((m/\ell)M(\tau))w_{z'}(m).
$$
The two factors $N^{-1}$ restore the $K^{-8}$ anchor
normalization. In this calculation there is no centering
in the directions.

With $P_{\ell m}=F((m/\ell)M(\tau))$ the one-sample version
of (10) has $\mathbb E_{x,y\sim\nu} B(x,y)$ on the right,
since there is just one uniform multiplier. The coefficients
of each slice of $B$ itself are nonnegative and sum to at
most one. Replacing the short ratio laws costs $O(K^{-1/2+o(1)})$.
The uniform average is $\sum_\chi|\widehat F(\chi)|^4\ll K^{-1+o(1)}$
by (6) and Parseval. The same domination by uniform measure,
with the zero and pole omitted, gives
$$
           \mathbb E_\omega (\|P\|_{\rm op}/N)^4
                                  \ll K^{-1/2+o(1)} .
$$
By (11), $\mathbb E\sum_\ell|w_z(\ell)|\ll1$ and
$\mathbb E|w_z(\ell)|\ll N^{-1}$. Repeating (14) and Hölder
gives $O(K^{-1/8+o(1)}R^{5/4})$ for the part with
$|w_z(\ell)|,|w_{z'}(m)|\le R/N$.

A different truncation gives the same estimate. Replace
each $a_{bz}$ by $a_{bz}\mathbf1_{|a_{bz}|\le R/N}$
**before** forming $w_z$. The truncated $w_z$ is bounded
by $O(R/N)$ using the lift count. Its expected absolute sum
is still $O(1)$ by (11), so the argument goes through. The
two truncations select different terms.

In particular, take $R=K^{1/18}$. Using the
[parallel-cell bound](DIRECTION_LAGS.md#22-the-earlier-losses-in-the-reduction),
$$
 \boxed{\Delta(F)=K^{-8}\sum_{(b,z),(b',z')\ {\rm nonparallel}}
    \mathbb E_\omega\!
      \left[a_{bz}a_{b'z'} F(cM(\tau))
       \mathbf1_{\max(|a_{bz}|,|a_{b'z'}|)>K^{-2+1/18}}\right]
            +O(K^{-1/18+o(1)}),}                              \tag{17}
$$
where $c=\ell_{b'}/\ell_b$. For each prescribed pair the
event in (17) has probability $O(K^{-1/18})$ by (11).
This is a second way to locate the missing cancellation.
It does not require decay of the stronger second moment
$\mathcal S$.

## 6. The large-height data

The [calculation](checks/large_height.py) uses the same
two independent sample laws and the same vector selections
as the [lag archive](checks/direction_lags.csv). The
[new table](checks/large_height_shells.csv) has one row per
attained value of $\mathfrak h_H$, with $R=K^{1/36}$. The
cutoff is applied to the unscaled anchored sums in (1).
The table counts field lags before passage to $G/H$.

For $\mathfrak h_H(\rho)>J$ the contributions are as follows.
The $K=5,6$ rows use $10^{-12}$ units with 7 and 11 vectors
in the full earlier inner-box samples. The $K=8$ row uses
$10^{-15}$ units and just $b=(1,1)$ as in the earlier run,
so it does not measure alignment between different vectors.

| $K$ | $p$ | $J$ | Lags | $\sum \lvert D(\rho)\rvert$ | $\sum D(\rho)$ | Both below cutoff | At least one large |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | 12 | 192 | 108.132393 | 34.588516 | 4.060028 | 30.528488 |
| 6 | 1297 | 18 | 450 | 22.870862 | 1.069071 | 0.363200 | 0.705872 |
| 8, one vector | 4099 | 32 | 1332 | 120.182524 | 1.549152 | −2.938961 | 4.488113 |

For comparison the maximum pair probability of a large inner
product, over the occupied scalar fibres and cells, is
$8.683\cdot10^{-5}$, $1.195\cdot10^{-4}$ and $2.004\cdot10^{-5}$
in those runs. These are probabilities over **all** independent
samples at a fixed fibre, without conditioning on a height
or on admissibility. In the first two samples the rare terms
carry most of the signed high tail. In the one-vector sample
the two parts have opposite signs. This illustrates why a
probability estimate alone is insufficient. None of the three
runs establishes an asymptotic rate.

### 6.1. How the split is checked

For each cell and scalar retain the vector of amplitudes
$(a_{bz}(\omega))_{b:\ell_b=\ell}$ at each sample. Sort by
its Euclidean norm. If the product of two norms is below
$R/N$, Cauchy excludes a large inner product at that pair.
For the remaining candidates compute (1) with signs. When
only the first fibre is large, add the reversed pair at
$\rho^{-1}$ as well. If both are large, each order already
occurs in the enumeration. Reversal inverts the first-input
ratio and leaves its centered test unchanged by inversion
symmetry of the band. Subtract the large contribution from
each archived signed lag before summing in the height shells.

The last column of the CSV is the shell average of
$\sum_\chi|\widehat{F_\rho}(\chi)|^4$ using field characters
and the normalization in (4). The weighted means across all
shells are $4.833864\cdot10^{-6}$, $2.535519\cdot10^{-6}$
and $8.922796\cdot10^{-7}$, respectively. This diagnostic
depends only on the band, including for $K=8$.

### 6.2. Two further checks

The [one-sample calculation](checks/large_height_fibres.py)
compares both cutoffs in Section 5.1. The
[table](checks/large_height_fibres.csv) uses the old factor
of 256 for the last three columns only. Here are the
nonparallel contributions in units of $10^{-9}$ with
that factor, and $R=K^{1/18}$.

| $K$ | Unrestricted | After cutting the scalar sums | After cutting individual anchors |
| ---: | ---: | ---: | ---: |
| 5 | −1465.985066 | −219.939208 | −11.574951 |
| 6 | 119.544398 | 75.852236 | 1.126922 |
| 8, one vector | −0.193256 | −0.577058 | −0.023709 |

The two right columns give the respective retained parts.
Each is a signed sum, so its absolute value can increase
under truncation. For the full $K=5,6$ samples the program
checks the unrestricted column against the earlier
[determinant archive](checks/partial_triples_by_det.csv).
Those two runs retain less than one percent of the signed
total after cutting individual anchors. Small samples and
the inner-box vector selection limit this observation.

### 6.3. Reproduction and formal scope

The [tests](checks/test_large_height.py) check the rational
fraction expansion and numerator exchange, Fourier fourth
moment, positive coefficients for the squared slices, short
ratio matrix identity, both anchor orders against direct
enumeration, and reconstruction of the shell table. They
regenerate the $K=5$ split. Run from this directory

```text
python -B checks/large_height.py
python -B checks/large_height_fibres.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[MixedLargeHeight.lean](BitstringSieve/MixedLargeHeight.lean)
checks the three-factor change of variables, multiplicative
derivative identity, cubic bound for real magnitudes, four
corners, fourth trace inequality, two-sample factorization,
truncation, large-mass inequality and exponent arithmetic.
The character estimates, Fourier and probability arguments
for the actual sample, and asymptotic conclusions are
outside Lean.

## 7. Next question

For a fixed $z,\ell$ the two-sample second moment has the
exact form
$$
 \mathbb E_{\omega,\omega'} u_z(\ell)^2
    =\sum_{b,b':\,\ell_b=\ell_{b'}=\ell}
         \left(\mathbb E_\omega a_{bz}(\omega)
                                  a_{b'z}(\omega)\right)^2 .
$$
It follows by expanding the square and using independence.
The $b=b'$ part measures the individual second moments.
The $b\ne b'$ part measures alignment of distinct vectors
with the same first scalar at the same physical cell. All
terms here are nonnegative. The first two numeric columns
after the vector count in the [additional table](checks/large_height_fibres.csv)
give the two pieces summed over cells and scalar values.
The individual-vector diagonal accounts for **99.27%** at
$K=5$ and **99.82%** at $K=6$. The restricted one-vector run
has no off-diagonal by construction.

This identity concerns the full squared inner products,
without the height test or the large-value cutoff. The
percentages therefore cannot be transferred directly to
the signed large-height sums. They suggest studying the
distribution of large single-anchor values first. Equation
(17) gives a precise target for that investigation, including
the terms where only one of the two anchored sums is large.

The [single-anchor investigation](ANCHOR_TAILS.md) separates
the common traces, private sums and overlap correction. It
derives a correlation law for the two private energies and
sharpens (17) by cutting on the product of the two anchor
magnitudes.
