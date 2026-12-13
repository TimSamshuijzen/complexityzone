# Cancellation between the three Kloosterman components

The [selected inverse calculation](SELECTED_FREQUENCIES.md#7-the-next-transition)
reached the following scales at a fixed gap $h=2$ or $-2$,
$$
            X=K^{11},\quad H=R=K^6,\quad A=K^2,\quad B=K^4.
$$
After completion in $m$ the two denominators $d,d'\sim A$
supply separate oscillating factors in $k,k'\asymp K$.
The remaining large factor, from $y\sim B$, couples the two
numerators. We obtain a power saving here **after summing over
$y$**. It is enough to improve the two uniform step exponents
and the prescribed three-prime count.

Two ideas make the estimate work.

* Use Cauchy–Schwarz twice in the numerators. This removes
  both separate factors and leaves a product at the four
  corners of a rectangle. Its average is nonnegative.
* The two coefficients in the remaining Kloosterman sum
  determine the ratio $d'/d$ modulo a large part of $y$.
  This bounds the number of times we sample any coefficient
  pair. A fourth moment of the rectangle average then pays for
  enlarging to **all** pairs of unit coefficients.

The finite-field input to the fourth moment includes
[Theorem 2.4 of Fouvry, Kowalski, Michel and Sawin, version 4](https://arxiv.org/pdf/2511.09459v4#page=14),
a stratification theorem in a preprint. Section 3 states the
moment needed over every extension field and verifies its
hypotheses. The results here use that theorem. The
[previous bounds](SELECTED_FREQUENCIES.md#1-consequences)
remain available independently of this input.

## 1. Results

Retain $M=1080$, $m=p\ell$, $r=ce$, $D=mr$, $rt-ms=h$
and the [original weights and centered tests](SHORT_LINES.md#1-statement).
Use $m\sim H$, $r\sim R$ with $v\sim V$ meaning $V<v\le2V$.
Put
$$
     \delta_1=\frac1{11}+\frac1{2000},\qquad
     \delta_2=\frac3{47}+\frac1{2000}.
$$

1. For some $\sigma>0$ the original row sum satisfies
$$
             \boxed{\quad
       \sum_p |S_p(D\le X^{1+\delta_1},g)|\ll X^{1-\sigma}.
                       \quad}                                  \tag{1}
$$
   Any smaller upper cutoff is allowed. The sum over $c$ with
   its original Möbius weight stays inside the absolute value.
2. In [the count with interval suprema](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors),
   for some sufficiently small $\xi>0$, take
   $\min(H,R)\ge X^{1/2-\xi}$, $X\ll HR\ll X^{1+\delta}$.
   With separate absolute errors for all $m,c$ the count holds
   through $\delta=\delta_2$. With **one fixed positive integer
   $c$** it holds through $\delta=\delta_1$. This applies both
   to primes and to von Mangoldt weights with their respective
   comparison terms.
3. In particular with $c=1$ the
   [three-prime representation asymptotic (3)](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
   holds for
$$
                    1/2<\beta\le 6/11+1/4000 .                \tag{2}
$$
   The leading constant is unchanged. For comparable sizes
   and separate absolute values for all $c$ we still have
   [the earlier $\beta<7/13$ result](LOCAL_DENSITIES.md#62-comparable-sizes).

The small additions above are chosen to give explicit margins.
They include the displayed endpoints. The full signed tail
and the prime tuple conjecture remain open.

## 2. A rectangle estimate on a squarefree modulus

Write $e_q(t)=\exp(2\pi i t/q)$,
$$
 S_q(m,n)=\sum_{x\bmod q}^{*} e_q(mx+n\bar x),\qquad
                 f_q(t)=q^{-1/2}S_q(1,t).
$$
A star requires a unit and a bar inside a phase denotes the
modular inverse. These functions are real by $x\mapsto-x$.
For squarefree $q$ coprime to $M$, let $I$ be an interval of
$P$ consecutive integers and let $\mathbb E$ denote the
uniform average, including repetitions in independent draws.
Define
$$
 T_q(u,v)=
 \mathbb E_{x_1,x_2,y_1,y_2\in I}
      \prod_{i,j=1}^2 f_q(ux_i+vy_j)
 =\mathbb E_{y_1,y_2\in I}
      \left(\mathbb E_{x\in I}
          f_q(ux+vy_1)f_q(ux+vy_2)\right)^2 .
$$
For any separated weights $|a_x|,|b_y|\le1$,
$$
 \left|\mathbb E_{x,y\in I}
             a_x b_y f_q(ux+vy)\right|^4\le T_q(u,v).          \tag{3}
$$
Indeed apply Cauchy first in $x$, expand the square in $y_1,y_2$
and use Cauchy in the pair. Complex conjugations on the weights
disappear since their absolute values are at most one.

**Fourth moment of the rectangle average.** Uniformly in the
location and length of $I$, for every $\epsilon>0$,
$$
 \boxed{\qquad
     \sum_{u,v\bmod q}^{*} T_q(u,v)^4
             \ll_\epsilon q^{1+\epsilon}(1+q/P^4).
 \qquad}                                                       \tag{4}
$$
The sum is unnormalized. For $P\asymp q^{1/4}$, it costs
essentially $q$, while there are about $q^2$ coefficient pairs
up to divisor losses. We prove (4) in Sections 3 and 4.

## 3. Complete moments and their exceptional sets

### 3.1 An estimate over every finite extension

Fix a prime $p\nmid M$, let $F=\mathbb F_{p^n}$, $Q=|F|$
and use a nontrivial additive character $\psi$ on $\mathbb F_p$
lifted to $F$ by the trace. Write
$$
        f(t)=Q^{-1/2}\sum_{s\in F^\times}\psi(s+t/s).
$$
This is real, bounded by two, and $f(0)=-Q^{-1/2}$. We use
the following one-variable estimate for eight affine functions
$g_i(x)=u_i x+w_i$ with $u_i\ne0$. If some affine function
occurs an odd number of times, then
$$
        \left|\mathbb E_{x\in F}\prod_{i=1}^{8} f(g_i(x))\right|
                              \ll Q^{-1/2}.                    \tag{5}
$$
For the input see [Fouvry, Kowalski and Michel, Theorem 1.5(1)](https://arxiv.org/pdf/1405.2293#page=5)
and [their Section 3.2 on even Kloosterman sheaves](https://arxiv.org/pdf/1405.2293#page=17).
The odd multiplicity is their normality condition. We use
the geometric vanishing in Theorem 1.5, which allows the affine
maps over the algebraic closure. With maps defined over $F$,
apply the trace formula over $F$ and the weight bound to the
remaining compactly supported cohomology. The dimensions are
uniformly bounded since there are eight affine pullbacks of
bounded conductor. The sign convention for the rank-two sheaf
does not affect the product. One may omit the at most eight
zeros of the arguments and reinsert them at cost $O(1/Q)$.
This explains the extension-field version of (5), which is
needed for stratification.

For a rectangle $w=(x_1,x_2,y_1,y_2)\in F^4$ and
$s=(u,v)\in(F^\times)^2$, put
$$
       B_s(w)=\prod_{i,j=1}^2 f(ux_i+vy_j).
$$
On the space of four rectangles $\mathbf w\in F^{16}$ set
$$
      C_F(\mathbf w)=\sum_{s\in(F^\times)^2}
                         \prod_{b=1}^4 B_s(w_b).
$$
Then
$$
             \sum_{\mathbf w\in F^{16}} |C_F(\mathbf w)|^4
                                    \ll Q^{20}.                \tag{6}
$$
To prove it expand and use the independence of the four
rectangles. The left side divided by $Q^{16}$ is
$$
       \sum_{s_1,\ldots,s_4}
                \left(\mathbb E_{w\in F^4}
                         \prod_{i=1}^4 B_{s_i}(w)\right)^4 .    \tag{7}
$$
If each pair $s_i$ occurs evenly, there are $O(Q^4)$ choices
and the expectation is bounded. Otherwise, write
$s_i=(u_i,v_i)$ and fix $y_1,y_2$. Exclude the two coordinate
axes and the at most sixteen lines
$v_i y_1=v_{i'} y_2$ with $u_i=u_{i'}$. On the complement
the eight affine maps $x\mapsto u_i x+v_i y_j$ have an odd
multiplicity. Indeed within one column coincidence means
equal pairs, and between columns no coincidence remains.
By (5) the average over each of $x_1,x_2$ is $O(Q^{-1/2})$.
The excluded lines have proportion $O(1/Q)$ and bounded
integrand. Thus the expectation in (7) is $O(1/Q)$.
The $O(Q^8)$ remaining choices cost $O(Q^4)$ together,
proving (6).

### 3.2 From (6) to strata of codimension two and four

We specify the trace complex to ensure that the same object
works for every extension field, even when a linear form vanishes.
Use the space with coordinates $\mathbf w\in\mathbb A^{16}$,
$u,v\in\mathbb G_m$ and sixteen additional nonzero coordinates
$t_{bij}$ indexed by the four rectangles and their corners.
Write $x_{bi},y_{bj}$ for the coordinates of $w_b$ and put
$$
       G=\sum_{b,i,j}\left(t_{bij}
                 +\frac{u x_{bi}+v y_{bj}}{t_{bij}}\right).
$$
For the projection $\pi$ onto $\mathbf w$ take
$\mathcal M=R\pi_!\mathcal L_{\psi(G)}(8)$, with the
Tate twist giving $Q^{-8}$. The trace formula gives exactly
$C_F$. Equivalently extend the integrand by zero from the
specified open set before projecting. The complex is mixed
of integral weights by the weight theorem for compactly
supported direct images. Its complexity is uniformly bounded.
The rational phase and the open set have fixed degrees and the
projection is fixed. Here we use [Sawin et al., Quantitative
sheaf theory, Corollary 7.7](https://arxiv.org/pdf/2101.00635#page=54),
[Theorem 6.8](https://arxiv.org/pdf/2101.00635#page=30) and
[Proposition 6.19](https://arxiv.org/pdf/2101.00635#page=38).
One can include $uv$ in the denominator and numerator of the
rational presentation to enforce both unit tests by extension
by zero.

Apply [Fouvry, Kowalski, Michel and Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with their $m=2$, $A=20$ using (6). The strata $X(3),X(4)$
have dimensions at most $20-2\cdot3=14$ and
$20-2\cdot4=12$, with uniformly bounded total degree.
Denote them by $V_{2,p},V_{4,p}$ respectively, indexed by
the lower bounds on their codimensions. Off the first set
we have $O(p)$ and off the second $O(p^{3/2})$. The trivial
bound everywhere is $O(p^2)$. In particular
$$
 |C_{\mathbb F_p}(\mathbf w)|\ll
 p+p^{3/2}\mathbf1_{V_{2,p}}(\mathbf w)
                 +p^2\mathbf1_{V_{4,p}}(\mathbf w).            \tag{8}
$$
This step is why a fourth moment over **four independent**
rectangles was used.

## 4. Short intervals simultaneously at all prime divisors

Here is the counting detail for squarefree $q>1$. For each
$p\mid q$ choose an algebraic subset of $\mathbb A^n$ of
codimension at least $c_p$ and total degree at most a fixed
$D_*$, allowing the full space for $c_p=0$. If the coordinates
are sampled independently from $I$, the probability of meeting
all the conditions is
$$
      \ll_{n,D_*,\epsilon} q^\epsilon
                 \prod_{p\mid q} p^{-s c_p},
       \qquad s=\min(1/4,\log P/\log q).                       \tag{9}
$$

To see this reveal coordinates in the same order at every
prime. At one prime, split into irreducible components over
the algebraic closure, picking one containing the point in
question. If the next coordinate is constant on the component,
that coordinate is forced modulo $p$. Otherwise slicing at
any specified value lowers its dimension by at least one.
The sum of degrees of the resulting components is bounded by
the previous degree by the hyperplane case of Bézout's theorem.
Repeat with a component of this slice. For a constant coordinate
just drop it. Thus among $n$ coordinates at least $c_p$ are
forced along each possible sequence of choices.

More explicitly, order the components at each node, with at
most $D_*$ choices, and record their indices and the positions
of forced coordinates. There are $O_{n,D_*}(1)$ records per
prime. Once the record and preceding coordinates are specified,
each forced value is determined, or that branch is empty.
For fixed records let $P_i$ be the product of primes forcing
coordinate $i$. The Chinese remainder theorem bounds its
conditional proportion by
$$
               1/P_i+1/P\le 2 P_i^{-s},
$$
using $P_i\le q$. Count sequentially and multiply the bounds,
then sum over records. The factor $O_{n,D_*}(1)^{\omega(q)}$
is $O_{n,D_*,\epsilon}(q^\epsilon)$, proving (9). In particular
we do not assume uniform distribution of an interval shorter
than $q$.

To apply this, expand $T_q^4$ using four independent rectangles.
For $p\mid q$ write $c=q/p$. The Chinese remainder theorem
gives
$$
             f_q(t)=\prod_{p\mid q} f_p(t\bar c^2).
$$
The unit factor $\bar c^2$ is absorbed in both coordinates
of the complete pair $(u,v)$ modulo $p$. Consequently the
left side of (4) is exactly
$$
       \mathbb E_{\mathbf w\in I^{16}}
                     \prod_{p\mid q} C_{\mathbb F_p}(\mathbf w\bmod p).
$$
Take absolute values **here** and use (8) and (9). The bound is
$$
 \ll_\epsilon q^\epsilon\prod_{p\mid q}
      \left(p+p^{3/2-2s}+p^{2-4s}\right)
 \ll_\epsilon q^{2-4s+\epsilon}.
$$
Indeed $s\le1/4$. This is (4), since
$q^{2-4s}=\max(q,q^2/P^4)$. Constants raised to $\omega(q)$
and finitely many divisor losses can always be absorbed by
starting with smaller $\epsilon$.

## 5. Sampling the coefficients from the arithmetic problem

We give a range of scales that covers both applications.
Use the [corrected inverse sum (4)](SELECTED_FREQUENCIES.md#2-a-second-moment-for-a-single-inverse)
with $d\sim A$, $y\sim B$, $AB\asymp R$,
$K\le k\le2K$ and $|a_{y,d,k}|\le1$ independent of $m$.
Thus for $(y,Mm)=1$,
$$
 F_{m,y}=\sum_{\substack{d\sim A\\(d,Mm)=1}}\sum_k
              \alpha_{y,d,k} e_{dy}(-hk\overline{Mm}),\qquad
 \alpha_{y,d,k}=a_{y,d,k} e_M(ku\overline{dy}) .
$$
Here $u$ is the fixed residue of the original line variable
$s$ modulo $M$, separate from the dummy coefficient in (4).
Use zero for excluded $y$. We can set any unused numerator
coefficients to zero in the full interval $I$ of length
$P\asymp K$.

**Joint second moment.** Let $J=BA^2/H$ and suppose
$$
     B,J\ge X^{0.16},\qquad
     B\le X^{0.01} A^2,\qquad B\le X^{0.01} K^4 .              \tag{10}
$$
All scales are at least one and of polynomial size in $X$.
Then for every $\epsilon>0$,
$$
 \boxed{
 \frac1{HBA^2}\sum_{y\sim B}\sum_{m\sim H}|F_{m,y}|^2
  \ll_\epsilon X^\epsilon
    \left(\frac K A+\frac{K^3}{R}
               +X^{-1/500}\frac{K^2\sqrt{AR}}H\right).
 }                                                             \tag{11}
$$
In the last term the estimate [for one fixed $y$](SELECTED_FREQUENCIES.md#2-a-second-moment-for-a-single-inverse)
had no factor $X^{-1/500}$. Our gain is on the joint sum.
The normalized first absolute moment with arbitrary outer
coefficients bounded by one is bounded by the square root
of (11) up to constants, by Cauchy–Schwarz.

### 5.1 Complete in the row modulus

As in [the smooth completion (18)](SELECTED_FREQUENCIES.md#71-localizing-the-remaining-sum),
majorize the interval in $m$ by a fixed smooth nonnegative
$W(m/H)$ and put
$$
            L=ydd',\qquad N=kd'-k'd .
$$
Restrict $y,d,d'$ to units modulo $M$. The contribution per
tuple to the expanded moment equals
$$
 \alpha_{y,d,k}\overline{\alpha_{y,d',k'}}
     \frac{H}{L}\sum_{j\in\mathbb Z}
          \widehat W(jH/L) S_L(j,-hN\bar M).                   \tag{12}
$$
The bar on a coefficient denotes conjugation. Here $L/H\asymp J$.
The term $j=0$ gives the first two bounds of (11). Indeed
there are $O_\epsilon(X^\epsilon AK)$ pairs of pairs with
$N=0$ by factoring $kd'$. For $N\ne0$ the complete Ramanujan
sum is $O((hN,L))\ll AK$, and $L\asymp AR$.

**For $j\ne0$ retain every pair $k,k'$**, even $N=0$. This
allows the Cauchy argument (3) without any coupled exclusions.
With $Z=X^{1/500}$ we may impose just
$$
      0<|j|\le ZJ,\qquad (j,L)\le Z,\qquad
      b(L)=\prod_{p^v\parallel L}p^{\lfloor v/2\rfloor}\le Z .  \tag{13}
$$
For clarity, the cost here and below is relative to
$$
              B A^2 K^2 \sqrt{BA^2},
$$
the unrestricted bound for the nonzero frequencies before
division by $HBA^2$. The
[Weil bound for Kloosterman sums](https://arxiv.org/pdf/1502.00769#page=1)
gives $|S_L(j,-hN\bar M)|\ll_\epsilon X^\epsilon\sqrt{L(j,L)}$.
For $0\le t\le1$,
$\sum_{1\le j\le V}(j,L)^t\le V\tau(L)$ by counting multiples.
Thus the rapidly decaying transform and $H/L\asymp1/J$ give
the unrestricted bound up to $X^\epsilon$. The upper frequency
tail saves any power of $Z$.

For the large gcd tail we can save a full $1/Z$. First take
$N\ne0$. At fixed $L$ the number of positive $j\le V$ with
$(j,L)>Z$ is at most $V\tau(L)/Z$ by summing over divisors.
We use the more precise Weil factor
$\sqrt{(j,hN,L)}\le\sqrt{(N,L)}$, since $h$ is a unit.
Thus, after the frequency sum, the relative cost per tuple
is at most $O_\epsilon(X^\epsilon\sqrt{(N,L)}/Z)$.
The mean of this square root over the nonzero tuples,
normalized by the full box size, costs only $X^\epsilon$.
Indeed
$$
 \sqrt{(N,L)}
 \le \sqrt{(N,y)}\,\frac{(N,d)+(N,d')}2 .
$$
For fixed nonzero $N$ the mean of $\sqrt{(N,y)}$ is
$O(\tau(|N|))$ by counting multiples. Next
$(N,d)=(kd',d)$ averages to $O(\tau(kd'))$ on varying $d$
with $k,d'$ fixed. The other term is symmetric. After the
$y$ average the restriction $N\ne0$ can be dropped in these
positive upper bounds. For $N=0$ use the unrestricted
nonzero-frequency bound per tuple. Their proportion is
$O_\epsilon(X^\epsilon/(AK))\ll_\epsilon X^\epsilon/Z$
by (10). This step only estimates discarded terms. The
retained frequency sums still include the diagonal.

Finally $b(L)>Z$ forces some $b^2\mid L$
with $b>Z$. Summing $O(BA^2/b^2)$ and bounding the number
of factorizations $L=ydd'$ by $O_\epsilon(X^\epsilon)$ gives
a relative cost $O_\epsilon(X^\epsilon/Z)$.

### 5.2 Keep the coupled component intact

For a fixed triple $y,d,d'$ and $j$ in (13) write
$$
                  L=L_0 q D D' .
$$
Here $D,D'$ denote local factors only in this section.
Put all prime powers with exponent at least two in $L_0$,
as well as all remaining primes of $L$ dividing $j$.
The remainder is squarefree and splits uniquely among
$y,d,d'$, giving $q,D,D'$ respectively. In particular
$$
 L_0\le b(L)^3 (j,L)\le Z^4,\qquad
      q\mid y,\quad q\gg B/Z^4,\quad (q,dd'j)=1 .
$$
All four moduli are pairwise coprime. The split is independent
of both numerators. In contrast with the [preliminary split](SELECTED_FREQUENCIES.md#72-three-large-squarefree-factors)
we allow $N$ to vanish modulo any of the factors.

For each factor $b$ put $c_b=L/b$. The corresponding local
sum in $S_L/\sqrt L$ is
$$
       b^{-1/2} S_b(j\overline{c_b},-hN\overline{M c_b}).
$$
At $D$ it depends only on $k$ since $N\equiv kd'\pmod D$.
At $D'$ it depends only on $k'$ since
$N\equiv-k'd\pmod{D'}$. Both are $O_\epsilon(X^\epsilon)$
by Weil, since $j$ is a unit. At $L_0$ expand the defining
sum over units. For each unit the phase separates in $k,k'$,
and the sum of absolute coefficients is
$\varphi(L_0)/\sqrt{L_0}\le\sqrt{L_0}\le Z^2$.
A modulus one contributes the factor one.

The remaining normalized sum at $q$ is precisely
$$
       f_q(Uk+Vk'),\qquad
       U=s d',\quad V=-s d,\qquad
              s=-hj\overline{M c_q^2}\pmod q .                 \tag{14}
$$
In fact the first Kloosterman argument is invertible, so a
change of variable multiplies the second argument by the first.
Both $U,V$ are units. All other factors, including the original
two coefficients, are now separated. By (3) the sum over
$k,k'$ of the weighted normalized Kloosterman sums has
absolute value
$$
              \ll_\epsilon X^\epsilon Z^2 K^2 T_q(U,V)^{1/4}.
                                                                  \tag{15}
$$

### 5.3 Multiplicity and the saving

Keep $y$ fixed temporarily. Group by $q\mid y$, at most a
divisor loss. For a given pair $U,V$ produced by (14), choose
one representing triple $d_0,d'_0,j_0$. Every other one satisfies
$$
                 d'd_0-dd'_0=tq,\qquad |t|\ll A^2/q .
$$
The gcd of $d_0,d'_0$ is at most $b(yd_0d'_0)\le Z$.
For each $t$ the integer solutions lie in one progression
if present, with step of size at least $A/Z$ in either
coordinate. This gives $O(Z)$ choices. For fixed $d,d'$
the first equation of (14) for $U$ determines $j\bmod q$
since $c_q=ydd'/q$ is known. Thus multiplicity is at most
$$
                 O\big(Z(1+A^2/q)(1+ZJ/q)\big).
$$
Use (4) with $P\asymp K$. We obtain
$$
 \begin{aligned}
 \frac1{A^2 J}\sum_{d,d',j\ \mathrm{giving}\ q} T_q(U,V)^4
  &\ll_\epsilon X^\epsilon Z
         (1+q/A^2)(1/J+Z/q)(1+q/K^4)\\
  &\ll_\epsilon X^{-0.128+\epsilon}.
 \end{aligned}                                                 \tag{16}
$$
Indeed $X^{0.152}\ll q\ll B$ by (10), (13), so the three
parentheses are respectively $O(X^{0.01})$, $O(X^{-0.150})$
and $O(X^{0.01})$. The weight $H/L$ is $O(1/J)$.
There are $O(ZA^2 J)$ triples per $y$. Hölder on the
sixteenth powers in (15) now gives a relative cost
$$
           \ll_\epsilon X^\epsilon
              Z^{2+15/16}X^{-0.128/16}
                 \ll_\epsilon X^{-0.002125+\epsilon}.
$$
This is stronger than the saving $Z^{-1}=X^{-1/500}$
on the discarded terms. Summing over $y$ proves (11).

At $X=K^{11}$ with the scales at the start, the nonzero
frequencies in (12) therefore contribute
$O_\epsilon(K^{14-11/500+\epsilon})$ before normalization.
The further exclusions in [the previous target (19)](SELECTED_FREQUENCIES.md#71-localizing-the-remaining-sum)
with its parameter $K^\gamma$, $0<\gamma<1/20$, cost
$O_\epsilon(K^{14-\gamma/2+\epsilon})$ by that argument.
Thus one also gets the requested saving on the restricted
sum there.

## 6. Passing the old transitions

We give the exponent details because a saving at one single
choice of scales does not by itself enlarge the step range.
Use the [previous completion and cutoff separation](SELECTED_FREQUENCIES.md#3-combining-the-estimates).
Set
$$
 \lambda=\log_X H,\quad \rho=\log_X R,\quad
 t=\lambda+\rho-1,\quad a=\log_X A,\quad k=\log_X K .
$$
First work on the limiting boxes with
$\lambda,\rho\ge1/2$, $0\le k\le t\le\delta_i$.
The $o(1)$ from fixed factors, smoothing and slight enlargement
of the range will be handled at the end. Write
$$
     E=\lambda-\rho+2t,\qquad C(k)=2\lambda-\rho-4k .
$$

For independent inner factor exponent $a\ge\rho/5$, the old
selected bound has exponents
$$
        k-a,\qquad 3k-\rho,\qquad
                  2k+(a+\rho)/2-\lambda=(a-C(k))/2.
$$
The first two are strictly negative. If $a<C(k)$ this
suffices. The new estimate (11) suffices even for $a\ge C(k)$
provided the following inequalities hold,
$$
 \begin{aligned}
 &\rho-a>0.16,\qquad a+\rho-\lambda>0.16,\\
 &\rho-a-0.01<2a,\qquad \rho-a-0.01<4k,\\
 &2k+(a+\rho)/2-\lambda<0.0018 .
 \end{aligned}                                                 \tag{17}
$$
Indeed the first two lines give (10) with room for fixed
factors. The last line leaves at least $0.0002$ in the
exponent of the last term of (11) before losses.

Other tools used below are the
[centered and uncentered fourth moments and free estimate](SELECTED_FREQUENCIES.md#32-which-factor-sizes-work).
We recall their restrictions.

* When $a\in[\rho/5,\rho/2]$ and $a>E$, the centered fourth
  moment saves a power on an independent side. In either
  orientation its list of exponents is
$$
 E-a,\quad 4t-\rho,\quad 2t+a-\rho,\quad
            2t+3a-\rho-\lambda,\quad 4t+2a-\rho-\lambda .       \tag{18}
$$
  This uses $B\ll H$ and $2K<A$. The coefficient must separate
  in $d,k$ and be independent of $m,y$.
* For shorter exponent $a$ the uncentered fourth moment allows
  dependence on $m$ on either side. It needs $a>E$ and
  $4t<\rho-a$.
* For Vaughan cutoff $X^\nu$ with $\rho/5\le\nu\le\rho/3$,
  the free factor has exponent at least $\rho-\nu$.
  One needs $t+\lambda/2<\rho-\nu$ and $2t<\lambda$.
  The latter always holds here.

Use (11) with the real correction retained in the phase and
use (18) with that correction separated into the smooth weight,
as [in the two previous arguments](SELECTED_FREQUENCIES.md#31-the-role-of-the-coefficients).
The positive majorization in (11) is applied after passing to
the separated coefficients. Arbitrary phases on $m,y$ stay
outside $F_{m,y}$.

### 6.1 Original row sum and a fixed partner factor

Take $t\le\delta_1$. For the original row sum the
[separation of the actual Möbius cutoff](SELECTED_FREQUENCIES.md#4-original-row-weights)
allows either side to be independent of $m$. In particular
$Y_p\le X^{0.285}$ is below $X^{2\rho/3}$ by a power margin.
For a fixed $c$ the arbitrary phases depend only on $m$.
The two endpoints on $e$ separate from both grouped factors
as [in the fixed-factor proof](LOCAL_DENSITIES.md#62-comparable-sizes).
Take the shorter factor as the independent one.

If $3\lambda+6t<4\rho$, take $\nu=\rho/3$. The free factor
saves, and $a\ge\rho/3>E$ gives (18).
Otherwise $\lambda\ge(4-2t)/7$. Take $\nu=\rho/5$.
The free estimate still saves since
$t+\lambda/2-4\rho/5\le3t/2-3/20<0$.
Apply (18) for $a>E$ and the earlier selected estimate for
$a<C(k)$. This leaves just
$$
             2\lambda-\rho-4k\le a\le\lambda-\rho+2t.         \tag{19}
$$
In (19) the excess over the old selected endpoint satisfies
$$
   \frac{a-C(k)}2\le\frac{6t-\lambda}2
                   \le\frac{44t-4}{14}
                   \le\frac{44}{28000}<0.0018 .
$$
Here and in the next case, $a\ge C(k)$ and
$\lambda\ge (4-2t)/7$ imply
$$
 \begin{aligned}
 a+\rho-\lambda&\ge\lambda-4t\ge(4-30t)/7>0.16,\\
 \rho-3a&\le4\rho-6\lambda+12t\le(132t-12)/7<0.01,\\
 \rho-a-4k&\le2(\rho-\lambda)\le(18t-2)/7<0.01.
 \end{aligned}
$$
In (19) we also have $\lambda\le6t$ and
$\rho-a\ge2-3\lambda\ge2-18t>0.16$.
These give (17), and (11) saves a power.

This proves the needed estimates on boxes near or above the
square root. For the other boxes in (1), use
[the earlier small-$R$ and edge argument](SELECTED_FREQUENCIES.md#41-completing-the-step-range)
unchanged since $\delta_1<1/10$.

### 6.2 Absolute errors separately for each $m,c$

Take $t\le\delta_2$. A phase can now depend jointly on $m,c$.
Use [the comparison separation for the individual intervals](SELECTED_FREQUENCIES.md#5-separate-absolute-errors)
and keep the phase on the side carrying $c$. The factor free
of $c$ is the independent side. The [same Vaughan grouping](SELECTED_FREQUENCIES.md#33-the-cutoff-in-vaughans-identity)
applies for $c\le X^{\rho-\nu}$. For larger $c\le R^{3/4}$
simply take $d=e$, so $a$ lies in $[\rho/4,\nu]$.

First let $3\lambda+6t<4\rho$ and choose $\nu=\rho/3$.
Then $E<\rho/3$ and the free factor saves.
For independent $a\le\rho/2$ use (18) if $a>E$. If $a\le E$
then $a<C(k)$ since $\lambda\ge1/2>6t$, so the old selected
bound works. For $\rho/2\le a\le2\rho/3$, use the uncentered
fourth moment on the other side if $a>4t$, since
$\rho-a\ge\rho/3>E$. If $a\le4t$, use (18) directly on
the longer independent side. All five exponents are negative.
In particular $2t+3a\le14t<1+t$ and $4t+2a\le12t<1+t$.
Here $B\ll H$ and $2K<A$ still hold.

Now let $3\lambda+6t\ge4\rho$. Choose
$$
                  \rho-\nu=t+\lambda/2+1/100000 .
$$
This lies strictly between $2\rho/3$ and $3\rho/4$, since
$t+\lambda/2\le1/4+3t/2$ and $t\le\delta_2$.
The free estimate saves and the independent side satisfies
$\rho/4\le a\le t+\lambda/2+1/100000$.
Use the old selected bound for $a<C(k)$. Otherwise we are in
$$
           2\lambda-\rho-4k\le a\le t+\lambda/2+1/100000 .     \tag{20}
$$
In particular
$$
 \frac{a-C(k)}2\le\frac{1+6t-5\lambda/2+1/100000}2
          \le\frac{47t-3}{14}+\frac1{200000}<0.0018 .
$$
Again (17) holds. Use the three common inequalities of
Section 6.1 and note that (20) forces
$\lambda\le (2/5)(1+6t+1/100000)<0.555$, so
$\rho-a\ge1-3\lambda/2-1/100000>0.16$.
This time the improved estimate is used with the longer factor
inside the moment. The proof of (11) does not order $A,B$.

### 6.3 Margins and transfer

All choices above work on open neighborhoods in exponent space.
In particular, at equality in the test $3\lambda+6t=4\rho$
the second choice of cutoff in each proof works with strict
margins. At equality in the old moment tests we used (17) or
another estimate with strict margins. By a finite cover of
the compact sets of limiting exponents one may choose the
successful estimate with margins bounded away from zero.
For clarity, the cutoff can be chosen before the inner scale
is known. At a fixed outer point each chosen cutoff allows a
compact interval of factor sizes. Cover all those sizes and
$0\le k\le t$ by the open successful tests. The same choice
of cutoff rule covers the allowed sizes for nearby outer points
by continuity of the interval endpoints. Now cover the outer
points by finitely many such neighborhoods.

Choose $\xi>0$ small enough for $\min(H,R)\ge X^{1/2-\xi}$
and the small-$R$ argument in (1), then take the smoothing
parameter and finally the divisor losses sufficiently small.
This absorbs the $o(1)$ from fixed factors as well as the
small increase in the upper frequency cutoff.
The [removal of higher powers and partial summation](DISTINGUISHED_PRIMES.md#62-unequal-sizes)
are unaffected since $e>R^{1/4}$. The usual comparison term
vanishes on the original centered test. These steps yield (1)
and the two counts stated above. For (2) take $c=1$,
$\lambda=\rho=\beta$ and use $2\beta-1\le\delta_1$ in the
[original deduction of the asymptotic](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors).
The transfer from (1) to the retained prime rows still has
an arbitrarily large fixed logarithmic saving. The remaining
signed sum has $st<X^{1-\delta_1}$.

## 7. Checks and the next question

The [calculation](checks/kloosterman_boxes.py) uses a discrete
Fourier transform to tabulate $f_q$, then evaluates the
rectangle average by its sum of squares. It takes $I=[K,2K)$
and samples (14) with $y=q$, $d,d'\sim K^2$ pairwise coprime
to each other and to $Mq$, and $1\le j\le K^2$ coprime to
$qdd'$. Here $M=1080$, $h=2$. Examples from the
[archive](checks/kloosterman_boxes.csv) are

| $K$ | $q$ | $\sum^* T_q^4/q$ | Triples | Distinct pairs | Largest multiplicity |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 83 | 84.4743 | 54 | 54 | 1 |
| 4 | 259 | 28.4471 | 280 | 278 | 2 |
| 5 | 629 | 69.5603 | 690 | 690 | 1 |
| 6 | 1297 | 30.8461 | 3150 | 3150 | 1 |
| 6 | 1309 | 51.4963 | 1872 | 1872 | 1 |

The complete moment column uses every unit pair, independently
of the sampled triples. These small cases illustrate the counts
and do not resolve the asymptotic exponents.

The [tests](checks/test_kloosterman_boxes.py) independently
expand the four corners, test (7) over $\mathbb F_3$, check the
exceptional lines and verify the character factorization with
repeated factors and nonunit completion frequencies.
[MixedKloostermanBoxes.lean](BitstringSieve/MixedKloostermanBoxes.lean)
checks the finite rectangle inequality for real weights, the
determinant and local arithmetic, and the dimension and exponent
calculations. The trace-function inputs, the analytic estimates
and the transfer to prime counts are outside Lean.

From the Lean directory run

```text
python -B checks/kloosterman_boxes.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The proof of (11) balances two losses. Allowing a larger
$Z$ reduces the discarded terms, but the cost $\sqrt{L_0}$
in (15) grows. The next question is whether one can include
the repeated prime powers of $y$ in the rectangle estimate
itself. For example, the first case to examine is
$q=p^2$ with unit coefficients. The squarefree proof used
independent finite fields to count exceptional rectangles.
At $p^2$ one needs to account for which lifts of the same
residues preserve an exceptional configuration.

The [prime-square study](PRIME_SQUARES.md) answers this question
for $p^2$, combining the signed lift test with the prime estimates
above for cubefree moduli. It also removes the cutoff (13) in
the joint estimate by grouping columns by residue class and
averaging the remaining arithmetic weights.
