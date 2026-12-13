# Varying the gap in the selected Kloosterman average

The [reciprocal-section study](RECIPROCAL_SECTIONS.md#8-checks-and-a-remaining-question)
asks whether the distinct rectangles have signed mean $o(1/K)$
in the arithmetic sample with gap $h=\pm2$. This note proves
the stronger mean absolute estimate for all but a small
exceptional set of gap multipliers. **It does not exclude
$2$ from that set.** It also improves the estimate for the
repeated coordinates at every gap and isolates the scalar
frequencies that remain at a fixed gap.

## 1. Statements

Use $I=[K,2K)\cap\mathbb Z$, $J=K^2$ and a prime $p\asymp K^4$.
Take $K$ a positive integer tending to infinity and $M=1080$.
Let $\mathcal P$ consist of ordered pairs $J<d,e\le2J$ with
$(de,Mp)=(d,e)=1$. For $h\in\mathbb F_p^\times$ average
over $(d,e)\in\mathcal P$ and $1\le j\le J$, $(j,pde)=1$.
Write $\mathbb E_h$ for the uniform average over these $N$
triples, including multiplicities. The arguments are
$$
     (u,v)=hj\,c_{de},\qquad c_{de}=\frac{(-e,d)}{M(de)^2}
                                      \pmod p.                 \tag{1}
$$
This is the [earlier sample](COLUMN_RATIOS.md#8-the-pairs-actually-selected-by-the-arithmetic)
with $d'=e$. In particular $N\asymp J^3$, $|\mathcal P|\asymp J^2$.
The new variable $h$ is a scalar in this finite-field sample.
A statement averaged over $h$ here is not an assertion about
prime counts averaged over integer gaps.

Let $T_p$ be the mean product of the four corner entries of
the matrix $(f_p(ux+vy))_{x,y\in I}$ for independent uniform
rows and columns, where
$$
 f_p(s)=p^{-1/2}\sum_{a\bmod p}^* e_p(a+s/a),
 \qquad e_p(z)=\exp(2\pi i z/p).
$$
Use [the same decomposition](RECIPROCAL_SECTIONS.md#1-notation-and-consequences)
$T_p=T_{\rm rep}+T_{\rm dist}$ according as a row or column
repeats, or both pairs are distinct. Both use denominator $K^4$.
Put
$$
 F(u,v)=|T_{\rm dist}(u,v)|+|T_{\rm rep}(u,v)-2/K|,\qquad
 A_h=\mathbb E_h F(u,v),\qquad S_h=\mathbb E_h T_{\rm dist}(u,v).
$$
In particular $|S_h|$ and $\mathbb E_h|T_p-2/K|$ are each
at most $A_h$. Swapping $d$ and $e$ and negating $h$ transposes
the matrix. Thus $A_{-h}=A_h$ and $S_{-h}=S_h$ exactly.

**Fourth moment across the gaps.** The sum is unnormalized.
$$
            \boxed{\displaystyle
                  \sum_{h\in\mathbb F_p^\times}(K A_h)^4\ll1.} \tag{2}
$$
For each $\eta>0$ only $O(\eta^{-4})$ gaps can have
$A_h>\eta/K$, uniformly in $K$. For any set of $L$ distinct
nonzero gaps their mean $A_h$ is $O(K^{-1}L^{-1/4})$.
Thus **every growing set of gaps** gives the asymptotic
$2/K$ on average, even with the absolute error taken inside
both averages. Over all gaps the mean absolute error is
$O(K^{-2})$. More quantitatively, outside $O(K^{4\alpha})$
gaps we have $A_h\le K^{-1-\alpha}$ for $0<\alpha<1$.
The exceptions can vary with $p$ and $K$.

**Small sets.** For any fixed integer $r\ge2$ and any $L$
distinct gaps with $L^{2r-2}\le p$, we obtain
$$
 \frac1L\sum_{h\ \mathrm{in\ the\ set}} A_h
       \ll_r K^{-1} L^{-1/2+1/(2r)}(\log(2L))^{(r+1)/2}.       \tag{3}
$$
In particular for $L=K^{o(1)}$ tending to infinity one gets
$K^{-1}L^{-1/2+o(1)}$ as an upper bound. For consecutive
$1\le h\le H$ with $HJ<p$ the simpler bound
$O(K^{-1}\sqrt{\log(2H)/H})$ holds.

**Fixed gap.** For every nonzero $h$, including $\pm2$,
$$
        \boxed{\displaystyle
       \mathbb E_h |T_{\rm rep}-2/K|\ll K^{-11/8}.}            \tag{4}
$$
This uses the [eighth moment (20)](COLUMN_RATIOS.md#81-repeated-rows-and-columns)
and hence the trace-function stratification input of that
study. We also obtain $O(K^{-5/4})$ for this mean absolute
error using a complete fourth moment alone. Neither (2) nor
(3) uses (20). Both use the geometric second-moment argument
of the reciprocal-section study, which is outside Lean.

## 2. A complete second moment about the constant

We first show
$$
           \sum_{u,v\in\mathbb F_p^\times} F(u,v)^2
                          \ll p^2 K^{-4}\asymp K^4.            \tag{5}
$$
For $T_{\rm dist}$ this is [the prime bound (11)](RECIPROCAL_SECTIONS.md#62-prime-moduli-and-a-leading-term).
Here is a separate argument for the other summand.

Put $g=f_p^2-1$. We use the following consequence of
[Fouvry, Kowalski and Michel, Corollary 1.7(1)](https://arxiv.org/pdf/1405.2293#page=6)
and [their Section 3.2 on even rank](https://arxiv.org/pdf/1405.2293#page=17).
For at most four nonconstant affine maps of one variable,
the complete mean of the product of their $g$ values is
$O(p^{-1/2})$ if one map occurs exactly once. Expand the
centered factors. Pair each term containing that map squared
in the $f_p$ factors with the term omitting it. Inserting a
new pair of a distinct map multiplies the main coefficient
by one, so the two main terms cancel. The empty product has
mean one. The boundedly many points at which some argument
vanishes can be omitted at cost $O(1/p)$.

Write $Z(a,b)=\mathbb E_{y\in I} g(a+by)$. Then
$$
             p^{-2}\sum_{a,b}^* |Z(a,b)|^4\ll K^{-2}.         \tag{6}
$$
Indeed, for each fixed $b\ne0$, average in $a$. Among the
four $y$ indices the tuples without a singleton number
$O(K^2)$ and the rest cost $O(p^{-1/2})=O(K^{-2})$ in mean.

Let $B=\mathbb E_{x,y}g(ux+vy)$ and let
$Q_R=\mathbb E_x Z(ux,v)^2$, $Q_C=\mathbb E_y Z(vy,u)^2$.
For complete unit coefficient pairs the means of $Q_R^2$
and $Q_C^2$ are both $O(K^{-2})$ by Jensen and (6).
The mean of $B^2$ is also $O(K^{-2})$. Expand it and
restore the axes at a cost $O(1/p)$. For two linearly
independent arguments the complete mean factors as
$(\mathbb E_{\mathbb F_p}g)^2=p^{-2}$ by orthogonality in
the definition of $f_p$. Two different proportional arguments
give $O(p^{-1/2})$ by the affine-map bound. Identical
arguments have proportion $K^{-2}$.

The exact row and column decomposition is
$$
 T_{\rm rep}-2/K=
    K^{-1}(4B+Q_R+Q_C)-K^{-2}\mathbb E_{x,y} f_p(ux+vy)^4.    \tag{7}
$$
The last term subtracts the double count. Squaring, using
the three mean-square bounds and $|f_p|\le2$, proves (5).

## 3. The overlaps of two gap samples

For $\rho\in\mathbb F_p^\times$ let $H(\rho)$ be the least
$\max(a,b)$ among positive reduced fractions $a/b$ representing
$\rho$ modulo $p$ with $p\nmid b$. Two elementary counts will
be used.

* For $R\ge1$ there are at most $R^2$ residues of height at
  most $R$.
* For $P\le 2J$ the number of ordered pairs $1\le a,b\le P$
  representing one residue is $O(P/H(\rho))$ if $H(\rho)\le P$,
  and zero otherwise. To see this, reduce each fraction.
  Distinct reduced lifts have nonzero cross determinant
  divisible by $p$. Their directions in the first quadrant
  are separated by an angle at least $p/(2P^2)$, by the
  determinant formula for the sine. Thus there are $O(1)$
  reduced lifts, each with at most $P/H(\rho)$ multiples.

In particular each direction $[c_{de}]$ occurs $O(1)$ times
because $(d,e)=1$. Work with the indices $z=(d,e,t)$,
$(d,e)\in\mathcal P$, $t\in\mathbb F_p^\times$. Set
$$
 V_z=F(t c_{de}),\qquad
 W_{hz}=N^{-1}\mathbf1_{\{t=hj\ \mathrm{for\ an\ allowed}\ j\}}.
$$
This repeats a coefficient pair only boundedly often on
the enlarged index set. Therefore
$$
       \sum_z V_z^2\ll K^4,\qquad A_h=\sum_z W_{hz}V_z.        \tag{8}
$$
In the second identity each allowed $j$ contributes once,
since $J<p$. Retaining the direction index in $z$ is
important. It lets us compare two samples using the same
pair $(d,e)$ even when several pairs determine the same line.

Normalize the Gram matrix by setting
$$
   \sum_z W_{hz}W_{gz}=s C_{hg},\qquad
               s=|\mathcal P|J/N^2\asymp K^{-6}.
$$
For each direction, overlap requires $hj=gk$ with
$1\le j,k\le J$. Dropping the coprimality tests and using
the rational count gives
$$
        0\le C_{hg}\ll
           \mathbf1_{H(h/g)\le J}/H(h/g).                    \tag{9}
$$
For every $R\ge1$, summing over dyadic height intervals
therefore gives two row estimates with one constant $D\ge1$,
$$
  \sum_{g:H(h/g)\le R} C_{hg}\le D R,\qquad
  \sum_{g:H(h/g)>R} C_{hg}^4\le D/R^2.                       \tag{10}
$$
Each interval $Y\le H<2Y$ contributes $O(Y)$ to the first
sum or $O(Y^{-2})$ to the second. There is no logarithmic
loss in either estimate.

### 3.1 A strong fourth moment

Let $a_h\ge0$ with $\sum_h a_h^4=1$. Fix $h$ with $x=a_h>0$
and sum only over $g$ with $a_g\le x$. For $H(h/g)\le x^{-2}$
the sum of $a_g^3 C_{hg}$ is at most $x^3D x^{-2}=Dx$.
For larger heights, Hölder gives the bound
$$
           \left(\sum_g a_g^4\right)^{3/4}
            \left(\sum_{H(h/g)>x^{-2}} C_{hg}^4\right)^{1/4}
                          \le D^{1/4} x .
$$
Thus the restricted row sum is at most $2Dx$. Multiply by
$a_h^3$, sum in $h$ and use symmetry, assigning each pair
to the larger coefficient. It follows that
$$
   \sum_z\left(\sum_h a_h^3 W_{hz}\right)^2
            =s\sum_{h,g}a_h^3 a_g^3 C_{hg}\le4Ds .
$$
Take $a_h=A_h/\|A\|_4$ unless $A$ vanishes. By (8) and Cauchy,
$$
          \|A\|_4^2=\left(\sum_h a_h^3 A_h\right)^2
                \le4Ds\sum_z V_z^2\ll K^{-2}.
$$
This proves (2). The [Lean proof of the finite inequality](BitstringSieve/MixedGapAverages.lean)
uses $4u^3v\le3u^4+v^4$ in place of Hölder in the second
part of the row.

The fourth power is natural if the only information about
the input is (5). The constant test function $F=K^{-2}$
satisfies (5) and gives $\sum_h(K A_h)^4\asymp1$.
Conversely take $F=K^{-1}$ on the support of a **single**
chosen sample and zero elsewhere. Its squared sum is at
most $N/K^2\ll K^4$, but $K A_h=1$ at the chosen gap.
These are examples for the sampling inequality only. They
explain why the fixed-gap question needs more information
about the signed rectangle function.

## 4. Fewer exceptions in small sets

For $\mathcal H\subset\mathbb F_p^\times$ of size $L$,
Cauchy and (8) give
$$
 \left(\frac1L\sum_{h\in\mathcal H} A_h\right)^2
       \ll \frac{1}{K^2 L^2}\sum_{h,g\in\mathcal H} C_{hg}.    \tag{11}
$$
To exploit small $L$, put $R=L^{1-1/r}$, so $R^r\le\sqrt p$
under the hypothesis of (3). Heights greater than $R$
contribute $O(L^2/R)$ to the sum. For $1\le Y\le R$ let
$$
 E(Y)=\#\{h,g\in\mathcal H,\ 1\le a,b\le Y : hb=ga\bmod p\}.
$$
This bounds the number of pairs of height at most $Y$.
Write $\mathbb E_\chi$ for the uniform mean over all
multiplicative characters, and put
$U_\chi=\sum_{h\in\mathcal H}\chi(h)$,
$V_\chi=\sum_{a\le Y}\chi(a)$. Orthogonality and Hölder give
$$
 \begin{aligned}
 E(Y)&=\mathbb E_\chi |U_\chi|^2 |V_\chi|^2\\
     &\le L^{1-1/r}
            \left(L^2\mathbb E_\chi |V_\chi|^{2r}\right)^{1/r}.
 \end{aligned}
$$
Since $Y^r<p$ the congruence of two products of $r$ small
integers is an integer equality. Writing $\tau_r$ for the
ordered $r$-fold divisor function gives
$$
   \mathbb E_\chi|V_\chi|^{2r}
        \le \sum_{n\le Y^r}\tau_r(n)^2
        \le \sum_{n\le Y^r}\tau_{r^2}(n)
        \ll_r Y^r(\log(2Y))^{r^2-1}.
$$
For the middle inequality, at each prime every pair of
ordered decompositions of its exponent forms the row and
column sums of some nonnegative integer $r\times r$ matrix.
For the last bound sum the first $r^2-1$ factors harmonically
and count choices of the last one.

Sum $O(E(Y)/Y)$ for $Y=R,R/2,\ldots$ down to one,
using (9) on $Y/2<H\le Y$. With the larger heights this
gives
$$
             \sum_{h,g\in\mathcal H} C_{hg}
                       \ll_r L^{1+1/r}(\log(2L))^{r+1}.
$$
Equation (11) proves (3). For subpolynomial $L$ take each
fixed $r$ in turn and let $r$ grow after taking the limit.

If $\mathcal H=\{1,\ldots,H\}$ and $HJ<p$, every overlap
$hj=gk\bmod p$ is an equality in positive integers. Thus
$C_{hg}\le (h,g)/\max(h,g)$. For reduced fractions of
height $m$ there are $O(m)$ choices and at most $H/m$
multiples of each, giving a total $O(H\log(2H))$.
This proves the interval estimate.

## 5. A fixed gap and the repeated coordinates

The row variable supplies an additional average that was
unused in [the earlier repeated-row estimate](COLUMN_RATIOS.md#81-repeated-rows-and-columns).
The key is a bound with no logarithmic loss for the number
of equal images of the map
$$
     (d,e,j,x)\longmapsto (ux,v),\qquad x\in I.
$$
Write $m(a,b)$ for the multiplicities with $h$ fixed. We have
$$
                       \sum_{a,b}m(a,b)^2\ll J^3K.             \tag{12}
$$
This has the order of the diagonal alone.

### 5.1 Four ratios

Consider two quadruples with the same image, using primes
on the second set of variables. In $\mathbb F_p^\times$ put
$$
     A=d'/d,\qquad B=e'/e,\qquad r=x'/x,\qquad t=j'/j.
$$
By (1), equality of the second coordinates gives $t=AB^2$.
Equality of the first gives $tr=A^2B$. Thus
$$
                          A=rB,\qquad t=AB^2.                 \tag{13}
$$
Any two ratios determine all four up to at most three
choices. For example $r,t$ determine $B$ by $rB^3=t$.
The common nonzero factor involving $h$ cancels completely.

Drop coprimality for an upper bound. For fixed ratios the
rational count of Section 3 bounds the number of quadruple
pairs by a constant times
$$
                 \frac{J^3K}{H(A)H(B)H(r)H(t)} .
$$
Here $H(A),H(B)\le2J$, $H(t)\le J$ and $H(r)\le2K$.
We claim that the sum of the reciprocal height products
under (13) and these cutoffs is bounded.

Put the four heights in dyadic intervals with lower ends
$D_1\le D_2\le D_3\le D_4$, allowing any ordering. By the
two smallest ratios the contribution of the box is
$$
                  \ll\frac{D_1^2 D_2^2}{D_1D_2D_3D_4}
                  \le D_1/D_4 .
$$
If $D_1\le D_4^{9/10}$ this is summable even after counting
the $O(\log^3(2D_4))$ boxes at fixed $D_4$.

Otherwise $D_4\le(2K)^{10/9}$ since $D_1\le H(r)\le2K$.
Now $(2D_4)^3<p$ for large $K$. Choose minimizing reduced
lifts of $A,B,r$. The relation $A=rB$ holds over the
rationals, because both cross products of three integers
are positive and less than $p$. There are at most
$$
                \sum_{n\le (2D_4)^3}\tau_3(n)^2
                          \ll D_4^3\log^8(2D_4)
$$
possibilities for those three lifts, by Section 4. The
remaining ratio $t$ is determined modulo $p$. Dividing by
the height product, at least $D_4^{36/10}$, gives another
summable bound. This proves (12).

### 5.2 From collisions to the error

In the following averages draw the triple and $x$ independently.
For $l=2,4$ let $B_{2l}=\sum_{a,b}^* |Z(a,b)|^{2l}$.
By Cauchy and (12),
$$
       \mathbb E_{h,x}|Z(ux,v)|^l
          \le\frac{(\sum m^2)^{1/2} B_{2l}^{1/2}}{NK}
          \ll K^{-7/2} B_{2l}^{1/2}.                         \tag{14}
$$
With $l=2$, (6) gives $B_4\ll K^6$ and a mean square
$O(K^{-1/2})$. With $l=4$ the earlier
[eighth-moment bound (20)](COLUMN_RATIOS.md#81-repeated-rows-and-columns)
gives $B_8\ll K^4$ and a fourth moment $O(K^{-3/2})$.
That result centers differently at the zero argument, but
there is at most one such $y$ for a given $(a,b)$ with
$b\ne0$. The change $O(1/K)$ in $Z$ is harmless for the
eighth moment.

Taking the respective roots bounds the mean absolute value
of $Z$ by $O(K^{-1/4})$ or $O(K^{-3/8})$. Transposition
gives the same for columns since the argument is uniform
in $h$. As $0\le 1+Z\le4$ we have
$|(1+Z)^2-1|\le5|Z|$. The repeated-row contribution is
$K^{-1}\mathbb E_x(1+Z(ux,v))^2$, and the intersection with
repeated columns costs $O(K^{-2})$. This proves both
versions of (4). In particular
$$
               \mathbb E_h T_p=2/K+S_h+O(K^{-11/8}).          \tag{15}
$$

## 6. Which frequencies could sustain a bias at gap two?

We now return to the **signed** mean $S_h$ at a prescribed
$h$. This section uses only the distinct part of (5).
Extend functions of the scalar by zero at $t=0$. Define
$$
 \begin{aligned}
  G_a(t)&=J^{-2}\sum_{\substack{(d,e)\in\mathcal P\\a\mid de}}
                       T_{\rm dist}(t c_{de})\quad(t\ne0),\\
  \widehat G_a(n)&=p^{-1}\sum_{t\bmod p}G_a(t)e_p(-nt),\\
  D_a(n)&=J^{-1}\sum_{1\le k\le J/a} e_p(nk).
 \end{aligned}
$$
In particular $G_a(0)=0$ regardless of the actual value at
the zero pair. The functions $G_a$ are independent of the
gap. Möbius inversion of $(j,de)=1$ with $j=ak$ and Fourier
inversion give exactly
$$
 S_h=\frac{J^3}{N}\sum_{a\le J}\mu(a)
       \sum_{n\bmod p} D_a(n)\widehat G_a(n/(ha)).             \tag{16}
$$
Here $n/(ha)$ is a field quotient. The size restriction
below is on the integer representative of $n$, **before**
division.

For fixed $R\ge1$ and $0<\delta<1<L$, (16) can be restricted
to
$$
               a\le R,\qquad
             \delta\,p/J\le |n|\le L\,p/J                     \tag{17}
$$
with error
$$
  \ll_\epsilon K^{-1}\left(
   R^{-1/2+\epsilon}+R\sqrt\delta+R/\sqrt L+R/K\right).        \tag{18}
$$
Use the representative in $[-(p-1)/2,(p-1)/2]$. Here is
the proof.

* For the divisor tail, work on the larger box with no
  coprimality test on $j$. For any fixed nonzero $h$ the
  map to $(u,v)$ still has bounded multiplicity by Section 3.
  Thus the sum of $T_{\rm dist}^2$ there is $O(K^4)$.
  The absolute weight of the tail at a triple is bounded by
  $w=\sum_{a>R,\ a\mid(de,j)}1$. Expanding $w^2$ and grouping
  by the least common multiple $b\le J$ of the two divisors
  gives
  $$
           \sum_{d,e,j} w^2
             \ll J^3\sum_{b>R}\frac{\tau(b)^3}{b^2}
             \ll_\epsilon J^3 R^{-1+\epsilon}.
  $$
  Indeed $b\mid de$ can be covered by $\tau(b)$ choices of
  factors $b_1 b_2=b$ dividing $d,e$ respectively. Each
  counts $O(J^2/b)$ pairs, and $b\mid j$ costs another
  factor $1/b$. There are at most $\tau(b)^2$ divisor pairs.
  Cauchy and division by $N$ give the first error in (18).
* By Cauchy in $\mathcal P$, the bounded directional
  multiplicity and (5),
  $$
       \sum_t |G_a(t)|^2\ll J^{-2}K^4\ll1,\qquad
       \sum_n|\widehat G_a(n)|^2\ll p^{-1}.                    \tag{19}
  $$
  Since $|D_a|\le1$, the frequencies below (17), including
  zero, cost $O(\sqrt{\delta/J}+p^{-1/2})$ per divisor.
  Above (17) use $|D_a(n)|\ll p/(J|n|)$ from the geometric
  sum, so the sum of its squares there is $O(p/(JL))$.
  Cauchy and (19) give $O((JL)^{-1/2})$ per divisor.

**Necessary alignment.** Suppose $|S_h|\ge c/K$ for some
fixed $c>0$ along a sequence. Choose $R$ large first, then
$\delta$ small and $L$ large in terms of $c$. For large $K$
there is some squarefree $a\le R$ for which
$$
       \left|\sum_{n\ \mathrm{in}\ (17)}
         \operatorname{Re}\big(D_a(n)\widehat G_a(n/(ha))\big)
       \right|\gg_c K^{-1}.
$$
Along a subsequence one can keep $a$ and the sign fixed.
The interval has $O_c(K^2)$ frequencies. In fact at least
$\gg_c K^2$ of them must have that common sign in the real
part, with
$$
 \left|\operatorname{Re}\big(D_a(n)\widehat G_a(n/(ha))\big)\right|
                       \asymp_c K^{-3}.                       \tag{20}
$$
To see this, values of magnitude below $\eta K^{-3}$ cost
$O_c(\eta/K)$ in total, and those above $B K^{-3}$ cost
$O(1/(BK))$ by (19). Remove both tails and retain the sign
of the sum. This proves the claim. In particular a bounded
number of outlying Fourier coefficients cannot account for
such a bias.

At $h=2$ a sufficient next estimate is $o(K^{-1})$ for each
fixed $a,\delta,L$ in the restricted inner sum of (16).
The signed cancellation between those frequencies is
unproved. Even that estimate would settle only this sample
asymptotic. The long signed tail in the prime-tuple problem
would remain.

The [quartic-fibre study](QUARTIC_FIBRES.md) transforms these
coefficients into inverse phases against level counts, separates
the zero and singular levels and bounds the contribution from
small sets of the remaining levels.

## 7. Checks

The [calculation](checks/gap_averages.py) evaluates every gap
by first computing a whole line of scalar multiples for each
ordered denominator pair. The [archive](checks/gap_averages.csv)
includes the following data. The middle two columns involve
the distinct part only. The last column is the collision
count in (12) divided by the exact diagonal $NK$.

| $K$ | $p$ | $S_2$ | $\max_h\mathbb E_h\lvert T_{\rm dist}\rvert$ | Row collision ratio |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 83 | 0.010772 | 0.125345 | 1.000000 |
| 4 | 257 | −0.004256 | 0.072687 | 1.012500 |
| 6 | 1297 | −0.000642 | 0.035293 | 1.007090 |
| 8 | 4099 | −0.000002 | 0.021095 | 1.007636 |

The [tests](checks/test_gap_averages.py) compare with direct
triple sums, check the sign symmetry, (13), the overlap
matrix, and Fourier reconstruction including a nontrivial
Möbius term. They do not establish an exponent for $S_2$.

[MixedGapAverages.lean](BitstringSieve/MixedGapAverages.lean)
checks the centering and determinant algebra, lifting of
small ratios and the finite fourth-moment inequality from
the two overlap estimates, including the duality step.
The arithmetic counts, trace estimates and fixed-gap
reduction are outside Lean. From this directory run

```text
python -B checks/gap_averages.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```
