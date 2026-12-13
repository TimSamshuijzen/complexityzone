# Quartic fibres in the fixed-gap Fourier sum

The [gap-average study](GAP_AVERAGES.md#6-which-frequencies-could-sustain-a-bias-at-gap-two)
shows how a bias of size $1/K$ at gap two would have to
appear in about $K^2$ scalar Fourier coefficients. This
note studies the source of those coefficients. It gives
an exact transformation and rules out several possible
sources of a bias. **The signed estimate $o(1/K)$ at gap
two remains open.**

The main result is a reduction to a correlation of
six-dimensional Frobenius traces with short Kloosterman
sums. The zero level and all levels with extra singularities
together cost only $O(K^{-2})$ in the original sample.
Moreover, even a set of regular levels chosen separately
for every denominator pair contributes $o(K^{-1})$ if its
average size is at most $p^{3/4-\delta}$ for fixed $\delta>0$.
This last assertion concerns the levels after averaging the
rectangles for each pair.

## 1. Setting and result

Use [the same sample](GAP_AVERAGES.md#1-statements),
$p\asymp K^4$ prime, $J=K^2$, $I=[K,2K)\cap\mathbb Z$,
$M=1080$, and $h\in\mathbb F_p^\times$, in particular $h=2$.
Write $\mathcal P$ for the ordered pairs
$J<d,e\le2J$ with $(de,Mp)=(d,e)=1$,
$\mathcal J_{de}=\{1\le j\le J:(j,pde)=1\}$, and
$N=\sum_{\mathcal P}|\mathcal J_{de}|\asymp J^3$.
For $(d,e)\in\mathcal P$ use the linear form
$$
     l(x,y)=\frac{dy-ex}{M(de)^2}\pmod p,\qquad
     f(s)=p^{-1/2}\sum_{a\bmod p}^* e_p(a+s/a),
     \quad e_p(s)=\exp(2\pi i s/p).
$$
For $x\ne X$, $y\ne Y$ in $I$ order the four values by
**diagonals**,
$$
       (a,b,c,d_0)=(l(x,y),l(X,Y),l(x,Y),l(X,y)).
$$
Write $\mathbf c$ for this tuple. For large $K$ these are
different nonzero elements with $a+b=c+d_0$. Indeed the
integer numerators and differences are $O(K^3)<p$.
An equality $dy=ex$ forces $d\mid x$, impossible, and
the argument for a difference is the same.

For each rectangle and direction let
$H_{\mathbf c}(t)=\prod_i f(t c_i)$, and let brackets
denote summation over the distinct ordered rectangles
divided by $K^4$. Thus $T_{de}(t)=\langle H_{\mathbf c}(t)\rangle$
is the earlier distinct part at scalar $t$. The target is
$$
                S_h=N^{-1}\sum_{(d,e)\in\mathcal P}
                        \sum_{j\in\mathcal J_{de}}T_{de}(hj).
$$

For $r\ne0$ consider the affine surface in four nonzero
coordinates given by
$$
              \sum_{i=1}^4 X_i=1,\qquad
              \sum_{i=1}^4 c_i/X_i=r .                         \tag{1}
$$
Call $r$ **regular** for $\mathbf c$ when (1) is smooth
over the algebraic closure. At most eight nonzero levels
are excluded per rectangle. Put
$$
  P_{\mathbf c}(r)=\#\{\text{points in (1) over }\mathbb F_p\},
 \qquad
  \tau_{\mathbf c}(r)=\frac{P_{\mathbf c}(r)-(p^2-4p+11)}p .
$$
Use the same definition of $P_{\mathbf c}(0)$ by setting
$r=0$ in (1). Sections 3 and 4 explain the polynomial
$p^2-4p+11$ and give $|\tau_{\mathbf c}(r)|\le6$ for
$r\ne0$. At a regular level this is the normalized trace
on a six-dimensional part of the second cohomology of a
resolved quartic K3 surface.

Set
$$
 Y_{de}(r)=\sqrt p\,
      \langle\mathbf1_{r\ {\rm regular}}\tau_{\mathbf c}(r)\rangle,
 \qquad W_{de,h}(r)=K^{-1}\sum_{j\in\mathcal J_{de}}f(hjr)
$$
for $r\ne0$, and $Y_{de}(0)=0$. Use the following convention
for the average of functions of the pair and the level,
$$
        \mathcal A B =\frac{1}{J^2 p}
                    \sum_{(d,e)\in\mathcal P}\sum_{r\bmod p} B_{de}(r).
$$
The denominator uses $J^2$, even with the coprimality tests.
Then
$$
 \boxed{\displaystyle
 S_h=\frac{J^3}{NK}\mathcal A(Y W_h)+O(K^{-2}),\qquad
 \mathcal A Y^2\ll1,\quad \mathcal A W_h^2\ll1 .}              \tag{2}
$$
In particular the fixed-gap target is equivalent to
$\mathcal A(Y W_h)=o(1)$. For any sets
$\Omega_{de}\subseteq\mathbb F_p^\times$, write
$B=J^{-2}\sum_{\mathcal P}|\Omega_{de}|$. We prove
$$
 \boxed{\displaystyle
      \mathcal A(\mathbf1_\Omega |Y W_h|)
          \ll_\epsilon p^\epsilon (B/p^{3/4})^{1/4}.}           \tag{3}
$$
We also exclude concentration in any arithmetic progression
of length $o(p)$ per pair, even above this size threshold.
The inputs to (2) include the written geometric estimate
in [Reciprocal sections](RECIPROCAL_SECTIONS.md#62-prime-moduli-and-a-leading-term).
The new geometric and analytic arguments are outside Lean.

## 2. First view of the scalar frequencies

Put $\widehat H(n)=p^{-1}\sum_t H(t)e_p(-nt)$, including
$t=0$. Pair the two factors on one diagonal. At $u\ne0$,
$$
 \begin{aligned}
 \widehat{f(a\,\cdot)f(b\,\cdot)}(u)
    &=p^{-1}\sum_{x\ne0,u} e_p(a/x+b/(u-x))\\
    &=p^{-1/2} e_p((a+b)/u) f(ab/u^2)-p^{-1}.
 \end{aligned}
$$
The first equality uses orthogonality. For the second,
substitute $z=(u-x)/x$. The excluded $z=-1$ contributes
one before division by $p$. At $u=0$ the transform is
$-1/p$ since $a\ne b$. The part before subtraction, extended
by zero at $u=0$, therefore sums to $1+1/p$ by inversion
at zero.

Writing $m=a+b=c+d_0$, convolution gives
$$
 \widehat H_{\mathbf c}(n)
   =\frac1p\sum_{u\ne0,n}
       e_p\left(\frac{m n}{u(n-u)}\right)
       f\left(\frac{ab}{u^2}\right)
       f\left(\frac{c d_0}{(n-u)^2}\right)
               -\frac1p-\frac2{p^2}.                          \tag{4}
$$
For $n\ne0$ equality of the two arguments forces
$ab(n-u)^2=c d_0 u^2$, at most two terms. Thus the exact
coincidences and the constant subtractions in (4) cost
$O(1/p)$ per frequency by Weil. On a fixed window
$|n|\asymp p/J$ in [the earlier decomposition (16)](GAP_AVERAGES.md#6-which-frequencies-could-sustain-a-bias-at-gap-two)
they cost $O(K^{-2})$ per fixed divisor. The earlier
convention of extending the rectangle product by zero at
$t=0$ changes the transform by just $-p^{-3}$.

We next derive a second formula for the same coefficients.
It permits a bound for the contribution of exceptional
levels without any frequency truncation.

## 3. Projective orbits and the zero level

Expand the four factors, inverting the summation variables.
On the projective torus of $w=(w_i)_{i=1}^4$ put
$L=\sum c_i w_i$, $D=\sum 1/w_i$ on representatives.
The phase before summing the scaling orbit is $D+tL$.
When $L\ne0$ normalize $L=1$ and put $X_i=c_i w_i$.
The invariant $LD$ becomes the level $r$ of (1). The
orbit sum is $\sqrt p\, f(tr)$ for $t\ne0$. When $L=0$
the orbit contributes $p-1$ if $D=0$, otherwise $-1$.
Write $U=\#\{L=0\}=p^2-3p+3$ and
$C=\#\{L=D=0\}$ in the projective torus. The count for
$U$ follows by excluding the four coordinate lines in
the plane. Thus for $t\ne0$
$$
 H_{\mathbf c}(t)=\frac{pC-U}{p^2}
                   +p^{-3/2}\sum_{r\bmod p}P_{\mathbf c}(r)f(tr).
                                                                    \tag{5}
$$
Alternatively, performing the $t$ sum first imposes $L=n$
on affine representatives. For $n\ne0$ this gives
$$
           \widehat H_{\mathbf c}(n)
             =p^{-2}\sum_r P_{\mathbf c}(r)e_p(r/n).           \tag{6}
$$
For $n=0$ it gives $(pC-U)/p^2$. The quantity
$P_{\mathbf c}(0)=U-C$ since inverting the coordinates
identifies $D=0$ with another open plane of size $U$.

### 3.1 The elliptic trace

In $X$ coordinates the projective closure defining $C$ is
a cubic in the plane $\sum X_i=0$, obtained by clearing
denominators in $\sum c_i/X_i=0$. There are six rational
boundary points with two nonzero coordinates. They are
smooth since the partial derivatives on the two zero
coordinates are nonzero and the other two partials vanish.

A singular point on the torus would have $c_i/X_i^2$ constant
by the multiplier rule. Hence there would be signed square
roots $A,B,E,F$ of the four diagonal entries with
$A+B+E+F=0$. But $A^2+B^2=E^2+F^2$ then gives
$2(A+E)(A+F)=0$, contradicting distinctness. This proves
smoothness. The cubic has a rational point, so
[Hasse's bound](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=1)
gives an integer $\alpha_{\mathbf c}$ with
$$
              C=p-5-\alpha_{\mathbf c},\qquad
                           |\alpha_{\mathbf c}|\le 2\sqrt p . \tag{7}
$$

## 4. The nonzero levels

For $r\ne0$, append a fifth coefficient $c_5=r$ and use
projective coordinates $X_1,\ldots,X_5$. In the hyperplane
$\sum X_i=0$ in $\mathbb P^4$ consider the quartic
$$
                     \sum_{i=1}^5 c_i\prod_{j\ne i}X_j=0.     \tag{8}
$$
In the torus set $X_5=-1$ to recover (1). This is the
Sylvester form of a Hessian quartic. For background on the
configuration see [Dolgachev and Keum, p. 2](https://arxiv.org/pdf/math/0103186#page=2).
We check the required properties here, including special
parameters in positive characteristic. All geometric
arguments are over the algebraic closure, in odd characteristic.

### 4.1 Nodes and resolution

The boundary is the union of the ten lines obtained by setting
two coordinates to zero. With precisely two zero coordinates,
the corresponding two partials of (8) are nonzero and the
others vanish. With three zero coordinates we get the ten
nodes indexed by the pair of nonzero coordinates. Indeed
the three small coordinates give local parameters on the
ambient three-space. Up to a unit the initial quadratic is
$c_i yz+c_j xz+c_k xy$, nondegenerate. There are exactly
$10(p-2)+10=10p-10$ rational boundary points by support size.

At a torus singularity in (1), $c_i/X_i^2$ is constant for
$i\le4$. Its value is $r$ by pairing with $X$. Thus
$$
         X_i^2=c_i/r,\qquad
           r=\left(\sum_{i=1}^4\pm\sqrt{c_i}\right)^2.        \tag{9}
$$
Conversely the signed roots divided by their sum give
exactly these points. Section 3.1 excluded a zero sum.
Modulo global sign there are eight choices. Each gives a
point on one level, with possibly several on the same level.
They are all nodes. The Hessian of the reciprocal sum is
$2\operatorname{diag}(c_i/X_i^3)$, nonsingular before
restriction. The orthogonal complement of the tangent
hyperplane $\sum v_i=0$ is spanned by $X$, which lies
outside it since $\sum X_i=1$.

The singular locus is finite, so the quartic is geometrically
integral. A repeated component or an intersection of two
components in projective three-space would give singularities
in positive dimension. Blow up the nodes, including the
geometric torus nodes over the level in question. This is
defined over $\mathbb F_p$ using the reduced singular locus.
The resulting surface $\widetilde X$ is smooth, since the
tangent conic at each node is smooth. It is K3. Indeed on
the ambient blowup $B$ of $\mathbb P^3$ its class is
$4H-2\sum E_i=-K_B$, with $H$ a pulled-back plane and
$E_i$ exceptional planes. Adjunction gives trivial canonical
bundle. The sequence for the divisor with ideal $K_B$ gives
$H^1(\widetilde X,\mathcal O)=0$ by Serre duality and
$H^1(B,\mathcal O)=0$ (blowing up smooth points preserves
structure-sheaf cohomology).

### 4.2 Six dimensions remain after the boundary

Use geometric $\ell$-adic cohomology with $\ell\ne p$.
The Betti numbers of a K3 surface are $1,0,22,0,1$ also
in this characteristic. See
[Huybrechts, Chapter 1, Remark 3.7](https://ncatlab.org/nlab/files/HuybrechtsLecturesOnK3.pdf#page=18).
The ten exceptional conics at boundary nodes and the ten
strict transforms of the lines are rational curves of
self-intersection $-2$ by adjunction. The lines separate
on resolution since the branches through any node have
distinct directions. Each incident line meets the corresponding
conic transversely once. Index the lines by their two zero
coordinates, and the nodes by their two nonzero coordinates.
The intersection matrix is therefore
$$
       \begin{pmatrix}-2I&P\\P&-2I\end{pmatrix},
       \qquad P_{ij}=\mathbf1_{i\cap j=\varnothing}
$$
on the two-element subsets of a five-element set. The
Petersen adjacency matrix $P$ has row sum three and
$P^2=2I-P+\mathbf1\mathbf1^{\mathsf T}$ by counting
common neighbors. Its eigenvalues are $3,1,-2$ with
multiplicities $1,5,4$ by the trace. The intersection
matrix has rank sixteen.

Select sixteen classes with nondegenerate intersection
pairing, possible by the rank of the symmetric matrix.
Their span contributes $16p$ to the trace of geometric
Frobenius, since the curves are defined over $\mathbb F_p$.
The choice suffices even if there are additional algebraic
classes. Let $\nu_r$ be the number of geometric torus nodes
on the level, $n_r$ the number of rational ones. Their
exceptional conics are orthogonal to the selected classes
and have matrix $-2I$. Frobenius acts on their span as $p$
times a permutation, contributing $pn_r$. The orthogonal
complement has dimension $6-\nu_r$. Write $p\,t_r$ for
its trace. By the [weight bound and duality](https://www.math.columbia.edu/~kyc2130/Weil_II__perverse_sheaves.pdf#page=2)
on the smooth projective resolution, $|t_r|\le6-\nu_r$.

A rational node gains $p$ points on resolution since a
smooth plane conic over a finite field has $p+1$ points.
Nonrational nodes add none. The trace formula therefore
gives
$$
 \begin{aligned}
 P_{\mathbf c}(r)
   &=1+p^2+16p+p n_r+p t_r
          -p(10+n_r)-(10p-10)\\
   &=p^2-4p+11+p t_r .
 \end{aligned}                                                \tag{10}
$$
This identifies $t_r=\tau_{\mathbf c}(r)$, including at the
exceptional nonzero levels. We use only this residual trace.
We make no generic Picard-rank or irreducibility assumption
on the six-dimensional representation.

### 4.3 The exact product formula

We have $f(0)=-p^{-1/2}$ and $\sum_{r\ne0} f(tr)=p^{-1/2}$
for $t\ne0$. Combining (5), (7) and (10) gives
$$
 \boxed{\displaystyle H_{\mathbf c}(t)=
    \frac1{\sqrt p}\sum_{r\ne0}\tau_{\mathbf c}(r)f(tr)
                  -\frac{2p+(p+1)\alpha_{\mathbf c}}{p^2}.}    \tag{11}
$$
The correction is $O(p^{-1/2})$. Removing all nonregular
$r\ne0$ also costs $O(p^{-1/2})$ for **every** $t\ne0$
by (9), (10) and $|f|\le2$. Thus these contributions remain
$O(K^{-2})$ after averaging in the original sample.

For clarity the frequency version for $n\ne0$, by (6), is
$$
 \widehat H_{\mathbf c}(n)
   =\frac1p\sum_{r\ne0}\tau_{\mathbf c}(r)e_p(r/n)
                         +\frac{\alpha_{\mathbf c}-3}{p^2}.   \tag{12}
$$
Here $P_{\mathbf c}(0)=p^2-4p+8+\alpha_{\mathbf c}$.
This specifies the inverse phase in the critical window.
Also the total mass on nonzero levels satisfies
$$
       p\sum_{r\ne0}\tau_{\mathbf c}(r)=-5p-1-\alpha_{\mathbf c}.
                                                                    \tag{13}
$$
Indeed their point counts sum to $(p-1)^3-U-(U-C)$ by
projective orbits. In particular removing the at most
eight exceptional levels leaves a bounded sum of traces.

## 5. The two factors of the correlation

Averaging (11) in the distinct rectangles gives
$$
 T_{de}(t)=p^{-1}\sum_{r\ne0}Y_{de}(r) f(tr)+O(p^{-1/2}),
                 \qquad t\ne0.                               \tag{14}
$$
Taking $t=hj$ and summing gives the first assertion of (2)
since $J^2 K=J^3/K$. We need the mean-square control of $Y$
to use this identity on subsets of levels.

For $r,s\ne0$ orthogonality in the definition of $f$ gives
$$
      \sum_{t\ne0}f(tr)f(ts)
                      =p\mathbf1_{r=s}-1-1/p.                 \tag{15}
$$
In fact the complete sum reduces to
$\sum_{x\ne0}e_p((1-s/r)x)$, and $t=0$ contributes $1/p$.
Consequently
$$
 \sum_{t\ne0}\left|p^{-1}\sum_{r\ne0}Y_{de}(r)f(tr)\right|^2
  =p^{-1}\sum_{r\ne0}Y_{de}(r)^2
    -\frac{1+1/p}{p^2}\left(\sum_{r\ne0}Y_{de}(r)\right)^2 .
$$
The last term is $O(1/p)$ by (13) and the bounded removals.
The error in (14) has bounded squared sum in $t$. Finally
$$
 \sum_{(d,e)\in\mathcal P}\sum_{t\ne0} |T_{de}(t)|^2
       \ll \sum_{u,v\bmod p}^* T_{\rm dist}(u,v)^2
       \ll p^2/K^4\asymp J^2.
$$
This uses the [bounded number of denominator pairs per direction](GAP_AVERAGES.md#3-the-overlaps-of-two-gap-samples)
and [the complete second moment](RECIPROCAL_SECTIONS.md#62-prime-moduli-and-a-leading-term).
It proves $\mathcal A Y^2\ll1$. Equation (15) applied to
the distinct values $hj$ also gives
$p^{-1}\sum_r W_{de,h}(r)^2\le |\mathcal J_{de}|/K^2\le1$,
including $r=0$. This completes (2).

## 6. How widely the levels must contribute

We control the second factor in (2) on subsets. All norms
in this section use the uniform probability measure on
$\mathbb F_p$ for the variable $r$.

### 6.1 Multiplicity of inverse differences

For $1\le L\le p$ and nonzero $b$ the number of solutions of
$$
          1/x-1/y=b\bmod p,\qquad
                   0<|x|,|y|\le L,\quad p\nmid xy
$$
is
$$
                    \ll_\epsilon p^\epsilon
                         (1+L^{3/2}/\sqrt p).                 \tag{16}
$$
This is a modular hyperbola estimate. Compare
[Cilleruelo and Garaev](https://arxiv.org/abs/1007.1526).
Here is the short argument for the form we need.

Take $Q=\lfloor\sqrt{p/L}\rfloor$. By the pigeonhole
principle choose $1\le q\le Q$ and an integer $a$ with
$a\equiv q/b\bmod p$, $|a|\le p/Q$. Then
$$
       qxy-a(y-x)=mp,\qquad (qx-a)(qy+a)=qmp-a^2 .
$$
There are $O(1+QL^2/p+L/Q)$ choices for $m$.
The right side of the product is nonzero modulo $p$ and
of polynomial size. The integer divisor bound, including
both signs, gives (16). This also bounds each nonzero
difference after multiplying all inverses by any one
nonzero scalar.

### 6.2 Completing the short Kloosterman sum

By Möbius inversion
$$
 W_{de,h}(r)=\sum_{\substack{a\mid de\\a\le J}}\mu(a) W_a(r),
 \qquad W_a(r)=K^{-1}\sum_{k\le J/a} f(hakr).
$$
For $n\ne0$ take its least absolute representative. Completing
in the scalar or just expanding $f$ gives
$$
 W_a(r)=\sum_{n\ne0} b_a(n)e_p(har/n),\qquad
 b_a(n)=\frac{1}{K\sqrt p}\sum_{k\le J/a} e_p(nk).              \tag{17}
$$
Indeed in the expansion for $k$ substitute the unit $nk$
for the Kloosterman variable. On a dyadic block
$L/2<|n|\le L$ the geometric sum gives
$$
                  |b_a(n)|\ll B_L,\qquad
               B_L=K^{-1}\min(a^{-1},J/L).
$$
Write $V_L$ for this block of (17). For the unweighted
inverse differences in the block let $m_b$ denote their
multiplicities. We have $m_0\ll L$ and $\sum_b m_b\ll L^2$.
Thus by (16) and orthogonality
$$
 \|V_L\|_4^4\le B_L^4\,O\left(\sum_b m_b^2\right)
       \ll_\epsilon p^\epsilon B_L^4 L^2(1+L^{3/2}/\sqrt p).   \tag{18}
$$
We can take blocks with $L=(p-1)/2$ and successive halves
down to one. The bound for the fourth norm increases by
geometric powers up to $L=aJ$ and then decreases, using
$K^2=J\asymp\sqrt p$. Evaluating at that scale, also when
it lies above the range, gives
$$
  \|W_a\|_4\ll_\epsilon p^{1/16+\epsilon}a^{-1/8},\qquad
  \|W_{de,h}\|_4\ll_\epsilon p^{1/16+\epsilon}.
$$
The second bound uses the divisor bound for $de$. Now
Hölder with exponents $4,2,4$ gives
$$
 \mathcal A(\mathbf1_\Omega |Y W_h|)
       \le (B/p)^{1/4}(\mathcal A Y^2)^{1/2}
                           (\mathcal A W_h^4)^{1/4}.
$$
This proves (3). In particular if an exceptional set is chosen
after observing both $Y$ and $W_h$, and captures a fixed
positive part of the normalized correlation, its average
size must be at least $p^{3/4-o(1)}$.

### 6.3 Progressions can be longer

Let $\Omega\subseteq\mathbb F_p$ have density $\delta$
and $A=\sum_b|\widehat{\mathbf1_\Omega}(b)|$ with the
$p^{-1}$ Fourier normalization. The zero difference in
$\|\mathbf1_\Omega V_L\|_2^2$ contributes $O(\delta B_L^2L)$.
Apply (16) to each other difference and sum with the absolute
Fourier weights. This gives
$$
 \|\mathbf1_\Omega V_L\|_2
  \ll_\epsilon B_L\left(\sqrt{\delta L}
      + p^\epsilon\sqrt A(1+L^{3/4}/p^{1/4})\right).
$$
Summing the dyadic bounds as before, absorbing a logarithm
in the second term, gives
$$
 \|\mathbf1_\Omega W_a\|_2
    \ll_\epsilon \sqrt{\delta/a}
         +p^{-1/8+\epsilon}\sqrt A\,a^{-1/4}.                  \tag{19}
$$
For a progression of distinct residues with any nonzero
step, $A\ll\log(2p)$ by the geometric sum after rescaling.

For the first term of (19) we need to avoid a divisor loss
when $\delta$ goes to zero slowly. The mean over the pairs of
$(\sum_{a\mid de}a^{-1/2})^2$ is bounded. Indeed the divisor
sum is submultiplicative by prime factorization and
$$
   J^{-1}\sum_{d\le2J}\left(\sum_{a\mid d}a^{-1/2}\right)^2
     \le 2\sum_{a,b\ge1}\frac{1}{\sqrt{ab}\,[a,b]}<\infty .
$$
Here $[a,b]$ is the least common multiple. Writing $a=gx$,
$b=gy$, $(x,y)=1$ reduces convergence to sums of
$g^{-2}(xy)^{-3/2}$. The second term of (19) allows the
ordinary divisor loss. By Cauchy with (2), for progressions
of length at most $\delta p$ chosen separately for each pair,
$$
       \mathcal A(\mathbf1_\Omega |Y W_h|)
             \ll_\epsilon \sqrt\delta+p^{-1/8+\epsilon}.       \tag{20}
$$
This excludes any single progression of vanishing relative
length per pair as the source of a bias. It does not exclude
contributions dispersed throughout the field.

## 7. Numerical and formal checks

The [point counter](checks/quartic_fibres.py) splits (1)
into its two diagonals. The number of pairs with
$X+Y=u$ and $a/X+b/Y=z$, $X,Y\ne0$, is
$$
  1+\chi((uz-a-b)^2-4ab)-\mathbf1_{u=0}-\mathbf1_{z=0},
$$
where $\chi$ is the quadratic character, extended by zero.
For $uz\ne0$ solve the quadratic in $X/u$. The two axes
follow directly since $a\ne b$. Circular convolution of
the two tables gives all the counts. To detect extra
geometric nodes even with nonsplit roots, start with $P(T)=T$
and replace $P$ by $P(T+\sqrt{c_i})P(T-\sqrt{c_i})$ for each
coefficient. The resulting polynomial in $T^2$ has the
levels in (9) as roots with their multiplicities.

Some [archived examples](checks/quartic_fibres.csv) follow.
The node counts are for geometric torus nodes above rational
levels. The boundary nodes are excluded.

| $p$ | Diagonal entries | Elliptic trace | Critical levels | Nodes | $\max_{r\ne0}\lvert\tau_{\mathbf c}(r)\rvert$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 7 | 1,4,2,3 | −4 | 1 | 2 | 1.7143 |
| 73 | 1,4,2,3 | −6 | 8 | 8 | 2.0822 |
| 83 | 48,2,43,7 | −4 | 0 | 0 | 3.4940 |
| 101 | 1,64,16,49 | 6 | 7 | 8 | 2.2772 |
| 631 | 209,143,535,448 | 8 | 0 | 0 | 2.7163 |

The [tests](checks/test_quartic_fibres.py) compare with direct
projective enumeration, check the intersection rank over
the rationals, verify (4), (11), (13), (15), (17), and
reconstruct the complete selected signed mean at $K=3$,
$p=83$, $h=2$ using the level counts. They check identities
in finite examples, without establishing an asymptotic.

[MixedQuarticFibres.lean](BitstringSieve/MixedQuarticFibres.lean)
checks the signed-root obstruction, finite phase and point-count
algebra, the transform norm from its column correlations, the
integer factorization and finite moment inequalities. It does
not formalize the geometry, the incidence matrix calculation,
the analytic estimates or the original prime-tuple problem.
From this directory run

```text
python -B checks/quartic_fibres.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The next question is cancellation between the regular traces
$Y_{de}(r)$ and the inverse phases in (17) on the full range
of $r$. Equations (3) and (20) concern concentration, so
neither gives a sign saving in the unrestricted correlation.
Even resolving this sample question leaves the long signed
tail in the prime-tuple problem open.

The [level-translation study](LEVEL_TRANSLATES.md) gives
a signed saving for the part of the trace average obtained
by taking means on growing blocks in any arithmetic ordering.
It reduces the fixed-gap question to covariance within blocks.
