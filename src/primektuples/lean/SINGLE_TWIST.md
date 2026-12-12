# One primitive character of conductor 1080

Take $\chi=\chi_{0,2,2}$ from [the list of 18 twists](BINARY_TERNARY.md#21-reduction-to-18-primitive-twists).
Its factors at $8,27,5$ have orders $2,9,2$. The quadratic
factor at 5 makes the change from the cofactor to its shifted
partner particularly simple.

* On the allowed pairs the twist is an exact combination of **six**
  primitive partner twists. All six coefficients have magnitude
  $1/\sqrt6$. The six characters are the same in both orientations.
* For **each** row prime $p$, the original twist equals the negative
  of a signed sum on composite partners, up to arbitrary logarithmic
  saving relative to $X/p$. Every contributing partner splits into
  two factors above a cutoff just below $\sqrt{X/p}$. The cutoff
  is in the cofactor variable even though the partner has size
  about $X$.
* Away from the upper edge the two primality tests can both be
  replaced. This leaves an explicit sum on $de-puv=h$ with lower
  bounds on all four factors. Its absolute error summed over row
  primes is smaller than any prescribed logarithmic scale.
* In the local model for the second moment the effect of this
  particular character at 5 can be evaluated through the first
  order in $1/\log X$.

The signed estimate on the remaining large factors is open.
All statements about the actual primes keep the original gap.

## 1. The test

Use the [same rows](BINARY_TERNARY.md#1-six-cells-and-one-frequency-pair).
Let $P=p_N$, $X=P^2$, $L=\log X$, $L^{-A}\le1-\alpha\le1/10$
with $A$ fixed, and $h=2\eta$ with $\eta=1$ for CP and $-1$ for
PC. For a prime $p$ take the interval $I_p$ of $n\ge p$ with
$pn\ge X/L^F$ and
$$
 p_i^2\le pn+\max(h,0)<p_{i+1}^2,\qquad
 3\le i<N,\qquad p>p_i^\alpha .
$$
Keep $H_p=|I_p|\ge X^{1/3}$ and the same large fixed $F>24$.
Then $X^{0.43}<p\le n<X^{0.57}$ and $p<P$ for large $X$.
Throughout $x=pn$, $b=x+h$, $M=1080$ and
$$
 Z\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2,\qquad
 W_p=\sum_{n\in I_p}\frac{\mathfrak S(p-1)}
                      {(p-2)\log n\log b},\qquad \sum_p W_p\sim Z
$$
with $\mathfrak S$ the twin-prime series. Write $N_p$ for the
number of hits, those $n\in I_p$ for which $n,b$ are both prime.
We have $N_p\ll W_p$ by the row sieve.

Use $e(t)=\exp(2\pi i t)$. For a unit $y\bmod M$ write
$$
 y\equiv(-1)^u5^v\bmod8,\qquad
 y\equiv 2^w\bmod27,\qquad
 y\equiv2^q\bmod5,
$$
where $u,v$ are binary and $w,q$ are taken modulo 18 and 4.
Let $\tau_s(y)=(-1)^{su+v}$, $\rho(y)=e(w/18)$ and
$\lambda(y)=i^q$. Put
$$
 \chi_{s,r,j}(y)=\tau_s(y)\rho(y)^r\lambda(y)^j,\qquad
 \chi=\tau_0\rho^2\lambda^2 .
$$
Extend each character modulo $M$ by zero on nonunits. The
specific target in this study is
$$
 T_p=\sum_{\substack{n\in I_p\\ n,\ b\ \mathrm{prime}}}\chi(n),
 \qquad \boxed{\quad\sum_p|T_p|=o(Z).\quad}                      \tag{1}
$$
This is equivalent to $\sum_p |T_p|^2/W_p=o(Z)$ by weighted
Cauchy–Schwarz in one direction and $|T_p|\le N_p\ll W_p$ in
the other. It is one component of the binary and ternary test.
A bound for $|\sum_p T_p|$ would allow cancellation across rows
that (1) excludes.

## 2. Moving the phase to the partner

For $a=0,1,2$ and $j=\pm1$ set
$$
 \begin{aligned}
 \psi_{a,j}&=\chi_{1,6a-2,j},&
 \omega&=e(1/3),\\
 \alpha_0&=(1+2\omega)/3,&
 \alpha_1=\alpha_2&=(1-\omega)/3,\\
 \beta_j&=(-1+ji)/2,&
 \gamma_{a,j}(h)&=\eta\alpha_a\beta_j\lambda(h)^{-j}.
 \end{aligned}
$$
Here $\lambda(h)$ uses only the unit $h\bmod5$. All six characters
are primitive modulo 1080 because the factor at 8 is primitive,
$3\nmid(6a-2)$ and the factor at 5 is quartic. We have
$|\gamma_{a,j}|=1/\sqrt6$. For every $x$ with $(xb,M)=1$,
$$
 \boxed{\quad \chi(x)=
        \sum_{a=0}^2\sum_{j=\pm1}\gamma_{a,j}(h)\psi_{a,j}(b).\quad}
                                                                    \tag{2}
$$

**At 8.** On the four odd residues $\tau_0(b-2\eta)=\eta\tau_1(b)$.
Thus the factor at 8 switches to the other primitive character.

**At 27.** The conditions on $x,b$ force $b\equiv\eta\bmod3$.
Write $b=6m+\eta$, so $xb=36m^2-1$. Since $\rho^2(-1)=1$ and
$2^6\equiv1+9\bmod27$,
$$
 \rho^2(x)\rho^2(b)=\rho^2(1-36m^2)=\omega^{m^2}.
$$
We have $3\mid m$ exactly when $b\equiv\eta\bmod9$, or
equivalently $3\mid w(b)$. Indeed $2^3\equiv-1\bmod9$ and
the residue modulo 3 fixes the sign. Thus the product on the
left equals $1$ when $3\mid w(b)$ and $\omega$ otherwise.
This is the three-term expansion
$\sum_{a=0}^2\alpha_a\rho(b)^{6a}$.

**At 5.** The ratio $z=b/h$ can be $2,3,4$ modulo 5.
The quadratic factor $\lambda^2(x)$ is $-1,1,1$ respectively,
since $x=h(z-1)$ and $h$ is a nonsquare. These are precisely
the values of $\beta_1\lambda(z)+\beta_{-1}\lambda(z)^{-1}$.
Multiplying the three local identities proves (2).

The identity is pointwise. It applies to the signed composite
weights below whenever the two arguments remain units. In
particular, writing $T_p^{a,j}$ for the hit sum of $\psi_{a,j}(b)$,
$$
 T_p=\overline{\chi(p)}\sum_{a,j}\gamma_{a,j}(h)T_p^{a,j}.
                                                                    \tag{3}
$$
If the left side has size at least $\delta W_p$, at least one of
the six partner sums has size at least $\delta W_p/\sqrt6$.
The converse need not hold. In particular the six sums need
not be orthogonal on the restricted input.

### 2.1 A common exact cancellation

Let $\mathcal U_p=\{n\in I_p:(nb,M)=1\}$. For any $p>5$ define
$g_p(n)=\mathbf1_{(nb,M)=1}\chi(n)$ on all integers.
Translation by $540=M/2$ preserves the two unit conditions and
reverses the phase. It adds 4 modulo 8 and zero modulo 27 and 5.
Thus
$$
       g_p(n+540)=-g_p(n),\qquad \sum_{n\bmod M}g_p(n)=0.      \tag{4}
$$
The same holds for any of the six partner phases restricted to
the same units since $p$ is odd. This cancellation still holds
when counting in a progression of step coprime to $M$. The
following reductions exploit the zero main term, with separate
control of the errors from the two prime tests.

## 3. Removing the small divisors at the actual gap

For integers $t>Y\ge1$ put
$$
 A_Y(t)=\sum_{\substack{d\mid t\\d\le Y}}\mu(d),\qquad
 D_Y(t)=A_Y(t)-\mathbf1_{t\ \mathrm{prime}} .
$$
For a prime $D_Y$ vanishes. On composites its value is simply
the truncated divisor sum. The weights can be negative, for
example $D_{11}(7\cdot11\cdot101)=-1$.

**Support lemma.** If $t>Y^3$ and $D_Y(t)\ne0$, then
$t=de$ with $d,e>Y$.

Indeed let $s$ be the largest divisor of $t$ at most $Y$.
If $t/s$ is a prime $q$, then $q>Y$ and $s>1$ since $t$ is
composite. The small divisors are exactly the divisors of $s$,
so their Möbius sum vanishes. Otherwise write $t/s=ab$ with
$a,b>1$. Both $sa$ and $sb$ exceed $Y$ by maximality, and one
of $a,b$ exceeds $Y$ since $t>Y^3$. Pair it with the other
one times $s$. This is an existence assertion, not a choice
of multiplicity for the weight.

### 3.1 A transfer in each row

Given any fixed $J>0$ choose $B=B(J)$ sufficiently large. Put
$$
 Y_p=\left\lfloor\frac{\sqrt{X/p}}{L^B}\right\rfloor,\qquad
 U_p=\left\lfloor\frac{P}{pL^B}\right\rfloor .
$$
Use $Y_p$ on all rows, and $U_p$ only when $p\le P/L^{2B}$
(the interior). There $U_p\to\infty$ uniformly. We have
$Y_p<p$, $Y_p^3<b$ and, in the interior, $U_p^3<n$. Indeed
$Y_p\le X^{0.285}$ and $U_p\le X^{0.07}$, while
$b\gg X/L^F$ and $n>X^{0.43}$.

The first assertion is **rowwise**, even on the edge,
$$
 \boxed{\quad T_p=
 -\sum_{\substack{n\in\mathcal U_p\\ n\ \mathrm{prime}}}
       \chi(n) D_{Y_p}(pn+h)
       +O_J\big((X/p)L^{-J}\big).\quad}                        \tag{5}
$$
In fact the small-divisor error satisfies
$$
 \sum_{d\le Y_p}
   \left|\sum_{\substack{n\in\mathcal U_p,\ n\ \mathrm{prime}\\d\mid pn+h}}
                 \chi(n)\right|\ll_J (X/p)L^{-J}.              \tag{6}
$$
Thus even the signs of the small-divisor coefficients can be
chosen separately in every row.

For (6) use [Bombieri–Vinogradov, Kedlaya, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html)
in the [maximal interval form (9)](ALIGNMENT.md#21-a-common-truncation-argument).
Set the prime range to $2X/p$, whose logarithm is comparable to
$L$. A divisor sharing a prime with $M$ contributes nothing.
For $(d,M)=1$ the condition on $n$ gives one reduced class
$-h/p\bmod d$. In each allowed class modulo $M$ the Chinese
remainder theorem therefore gives one reduced class modulo $Md$.
The prime-counting main term is identical for all these classes.
Their sum with the indicated phases vanishes by (4). The remaining
absolute errors over $d$ satisfy (6) since $Md$ is in range for
$B$ large enough and $M$ is fixed. Expanding $A_{Y_p}$ gives (5).
Summing these errors costs $O_J(XL^{1-J})$ even using
$\sum_{p\le P}1/p\ll L$.

### 3.2 A second transfer in the interior

On the interior one can also replace $n$ by two large factors,
$$
 \boxed{\quad
 \sum_{p\le P/L^{2B}}
 \left|T_p-
   \sum_{n\in\mathcal U_p}\chi(n)D_{U_p}(n)D_{Y_p}(pn+h)
 \right|\ll_J XL^{-J}.\quad}                                   \tag{7}
$$
Choose $B$ at the outset with a few extra powers of saving for
(6). To prove (7) denote the two primality indicators by $x_1,x_2$
and the two truncated Möbius sums by $a_1,a_2$ in the same order.
The exact identity is
$$
 x_1x_2=(a_1-x_1)(a_2-x_2)+x_1a_2+a_1x_2-a_1a_2 .
$$
The $x_1a_2$ sum is covered by (6). For $a_1x_2$, a divisor
$u\mid n$ with $u\le U_p$ and $(u,M)=1$ prescribes
$b\equiv h\bmod pu$. In the lift $n\equiv r\bmod M$ one also
has $b\equiv pr+h\bmod M$. These give a reduced class modulo
$p u M$ for every allowed $r$. Again the common main term
cancels by (4). Apply the same progression estimate at $2X$,
this time summed over both $p$ and $u$. The moduli satisfy
$p u M\le MP/L^B$ and each identifies $p$ as its largest prime
factor. Thus there is no growing multiplicity.

For $a_1a_2$, divisors $u\mid n,d\mid b$ are coprime since
$(n,b)=1$ on $\mathcal U_p$. Both are prime to $M$, and $d<p$.
Their simultaneous conditions single out one progression of step
$ud$. Complete periods of length $M$ along it cancel by (4).
The total endpoint cost is at most
$$
 O\left(M\sum_p U_p Y_p\right)
          \ll M X^{1/2+0.07+0.285},
$$
which has a power saving. This proves (7).

If $(1-\alpha)L/\log L\to\infty$ the
[edge estimate](ALIGNMENT.md#41-size-of-a-row-and-the-edge)
and $|T_p|\le N_p\ll W_p$ permit discarding the edge **before**
applying (7). Otherwise use (5) there. No estimate for an omitted
composite sum on the edge is assumed. The signs in (5) and (7)
differ because the replacement was made once or twice.

### 3.3 An explicit sum over the factorizations

The support lemma alone does not provide coefficients for summing
over all representations. The following identity does. For $t>Y^3$
define
$$
 \begin{aligned}
 C_Y(d)&=\sum_{\substack{rs=d\\r,s\le Y}}\mu(r)\Lambda(s),\\
 H_Y(d,e)&=C_Y(d)+A_Y(d)\Lambda(e),\\
 R_Y(t)&=\frac1{\log t}\sum_{\substack{de=t\\d,e>Y}}H_Y(d,e).
 \end{aligned}
$$
Here $\Lambda$ is the von Mangoldt function. Then
$$
       R_Y(t)=A_Y(t)-\frac{\Lambda(t)}{\log t}.                  \tag{8}
$$
In particular $R_Y=D_Y$ except on higher prime powers.

To verify (8), write $*$ for Dirichlet convolution, $\mathbf1$
for the constant function one and subscripts for truncations.
The identity $\mu*\mathbf1$ equal to the identity for convolution,
and $\mathbf1*\Lambda=\log$, give
$$
 \Lambda=\mu_{\le Y}*\log
 -\mu_{\le Y}*\Lambda_{\le Y}*\mathbf1
 +\Lambda_{\le Y}+(\mu_{>Y}*\mathbf1)*\Lambda_{>Y}.
$$
For $d\le Y$, $C_Y(d)=(\mu*\Lambda)(d)=-\mu(d)\log d$.
This last equality follows by applying $f(n)\mapsto f(n)\log n$
to $\mu*\mathbf1$, using the product rule and convolving with
$\mu$. Those terms combine with the first sum to give
$A_Y(t)\log t$. The remaining $C_Y(d)$ have $Y<d\le Y^2$, hence
$t/d>Y$. In the final convolution $(\mu_{>Y}*\mathbf1)(d)$
vanishes on $d\le Y$ and equals $-A_Y(d)$ on $d>Y$. This proves
(8) including the signs.

The substitution of $R$ for $D$ costs a power saving. In a row
there are $O(\sqrt{X/p}\,L)$ higher prime powers in the cofactor
range. Squares $b$ with $b\equiv h\bmod p$ have at most two
possible square-root classes modulo $p$, hence $O(P/p+1)$
candidates. Powers with exponent at least three cost
$O(X^{1/3}L)$ even without the congruence. These bounds save a
fixed power relative to $X/p$ also after multiplication by the
other divisor weight, bounded by $\tau(t)+1\ll_\epsilon X^\epsilon$
for every fixed $\epsilon>0$. Use a small enough $\epsilon$.

For example, (5) now equals, up to its stated error,
$$
 -\overline{\chi(p)}\sum_{a,j}\gamma_{a,j}(h)
 \sum_{\substack{d,e>Y_p,\ de=pn+h\\n\in\mathcal U_p,\ n\ \mathrm{prime}}}
         \frac{H_{Y_p}(d,e)\psi_{a,j}(d)\psi_{a,j}(e)}{\log(de)} .
                                                                    \tag{9}
$$
In the interior the comparison sum in (7) can be written
$$
 \sum_{\substack{u,v>U_p,\ d,e>Y_p\\
                  de-puv=h,\ uv\in\mathcal U_p}}
 \frac{H_{U_p}(u,v)H_{Y_p}(d,e)}{\log(uv)\log(de)}
                                      \chi(u)\chi(v).            \tag{10}
$$
One may use (2) to put the twists on $d,e$ here too. Each $H$
is the sum of two products of single-variable coefficients. All
four factors in (10) grow on the interior, and the equation is
still at gap $h$. Neither upper bounds on the number of such
factorizations nor cancellation of individual character sums
without that equation proves (1).

A useful freedom is that the cutoffs in (5)–(7) can be lowered
to any positive integers within the displayed bounds, independently
in each row. Subtracting two versions gives cancellation for the
**change** of the signed sum as the cutoffs move. It leaves the
common value in (1) undetermined.

## 4. The local second moment of this specific twist

We next compute a model for the distinct part
$(|T_p|^2-N_p)/W_p$. This calculation concerns local divisibility,
and does not replace a prime-pair correlation by its prediction.
Use $w(n)=\mathfrak S(p-1)/((p-2)\log n\log b)$ and the
[four-form ratio](SHARED_PRIME.md#11-four-local-forms) $K_p(d)$.
Write
$$
 B_p(d)= W_p^{-1}\sum_{n,n+d\in I_p}w(n)w(n+d).
$$
For each $d>0$ take the mean of
$\operatorname{Re}(\chi(n+d)\overline{\chi(n)})$ over residues
$n\bmod M$ where both endpoints and their two partners are units.
Set the mean to zero if there is no such residue. Denote it by
$R_p(d)$ and define the predicted distinct part
$$
 M_\chi(p)=2\sum_{d>0} B_p(d)K_p(d)R_p(d).
$$
There is **no diagonal** in this definition.

### 4.1 Legal starting residues

The exact finite formula is
$$
 R_p(d)=0\ \ (36\nmid d),\qquad
 R_p(36r)=\frac{c_6(r)}{2}\,s_5(36pr/h),                       \tag{11}
$$
where $c_6$ is the Ramanujan sum and
$s_5(0)=1$, $s_5(\pm1)=0$, $s_5(\pm2)=-1$ on residues modulo 5.
The quotient by $h$ is taken in that field.

To see this use $x=pn$, which cancels the factor $\chi(p)$ in
the product. The complex average factors by the Chinese remainder
theorem before taking real parts. We already need $6\mid d$.
On the four odd classes modulo 8 the autocorrelation of $\tau_0$
is zero for $d\equiv2\bmod4$, and otherwise $(-1)^{d/4}$.
At 27 average $\rho^2(1+pd\bar x)$ over the inverses of
$x\equiv h\bmod3$. They fill a single unit class modulo 3.
If $3\parallel d$, translating the inverse by 3 multiplies the
argument by $1+3pd\bmod27$, whose character value is a nontrivial
cube root. The average is zero. For $9\mid d$ the argument is
constant on the class and its character has real part 1 when
$27\mid d$ and $-1/2$ otherwise. Combining with the sign at 8
gives $c_6(r)/2$ for $d=36r$.

At 5 the three possible values of $x/h$ are $1,2,3$ and the
quadratic signs of $x$ are $-1,+1,+1$. Displacement zero preserves
them. A displacement of $\pm1$ gives two pairs of opposite product
sign and $\pm2$ gives one pair with negative product. This proves
(11). In particular the zero at $\pm1$ is an average over legal
starts, not a zero weight on each individual prime pair.

### 4.2 Prediction after averaging the row prime

Let $M_6(k,p)$ denote the joint distinct prediction in
[the preceding calculation (10)](BINARY_TERNARY.md#4-a-finer-question-after-the-diagonal-is-removed)
at parent $k$. It uses the weights $c_6(d/(6k))/2$ on $6k\mid d$.
In particular $M_6(6,p)$ is the prediction for the same twist
with its quadratic factor at 5 removed, still testing the same
four forms. Write $\langle\cdot\rangle$ for the sum on retained
rows divided by $\pi(P)$. Then
$$
 \begin{aligned}
 \langle M_\chi\rangle
 &=\tfrac43\langle M_6(30)\rangle-\tfrac13\langle M_6(6)\rangle
       +O_A(L^{-5}),\\
 \boxed{\displaystyle
 \langle M_\chi-M_6(6)\rangle
        =\frac{2\log5}{3L}+O_A\left(\frac{\log L}{L^2}\right).}
 \end{aligned}                                                    \tag{12}
$$
In particular $\langle M_\chi\rangle=-1/4+O_A(\log L/L)$.
The sharper difference in (12) needs cancellation of the
parent-independent part of that larger error.

Here is the arithmetic of the first line. At 5 the four-form
ratio is $5/9$ times the number of legal starts. For $5\mid d$
the factor is unchanged. For $5\nmid d$, as $p$ runs uniformly
over the units at 5 the numbers of legal starts are $2,2,1,1$.
After insertion of the signs in (11) they become $0,0,-1,-1$.
Thus the signed local mean is $-1/3$ times the ordinary one.
The weight after taking this local mean is
$-1/3+(4/3)\mathbf1_{5\mid d}$. On $d=36r$ with $5\mid r$,
$c_6(r)=c_6(r/5)$, giving exactly the two parent projections.

To justify this averaging for actual row primes use the
[prefix comparison and variation argument](BINARY_TERNARY.md#44-averaging-the-actual-local-ratio)
with one modification. Remove the factor at 5 before expanding
the other primes. Insert instead
$$
 \frac59\left(3\mathbf1_{5\mid d}
        -\mathbf1_{pd\equiv 2h\bmod5}
        -\mathbf1_{pd\equiv-2h\bmod5}\right).
$$
For the first term include 5 in the divisibility restriction.
For the other terms include 5 in the cross-congruence modulus
and use the indicated nonzero unit there. The modulus of the
remaining cross conditions is coprime to 5. Thus the
[prime inverse estimate](SHARED_PRIME.md#4-averaging-the-inverse-of-the-row-prime)
applies with a modulus enlarged by at most five. The positive
tail bounds for the other primes are unchanged up to a constant
by the triangle inequality. Expand $c_6$ by the four divisibility
conditions in (10) of the linked study. Summation by parts with
the same $B_p(d)$ now gives arbitrary logarithmic saving in the
signed sum on the central primes. On noncentral retained rows
the elementary prefix error is $O(L^4)$ after the same expansion
with the fixed congruences at 5. The bulk cancels because the
factor at 5 is independent of the divisibility conditions at
2 and 3 in the complete residue average. Thus each projected
term costs $O(L^2)$ and the $O(P/L^8)$ noncentral primes cost
$O(L^{-5})$ after normalization. This proves the first line
without assuming uniformity for a single row.

### 4.3 The scale change at five

For the second line of (12) use the
[unit kernel $K_0$](SHARED_PRIME.md#3-the-missing-zero-separation)
and first take a triangle of length $H$. Let $G(v)$ denote
the joint triangle at parent 30 with $H=180\exp(v)$, using
$2(1-d/H)_+$ in place of $2B_p(d)$. By the
[common quadratic expansion](BINARY_TERNARY.md#41-the-triangular-sum-to-constant-precision)
and the joint projection its bulk vanishes and
$$
 G(v)=-\frac{v^2}{2\mathfrak S}+b_0v+c_0+O(e^{-\delta v})
$$
for some $\delta>0$ as $v\to\infty$. The quadratic coefficient
survives since the sum of the joint coefficients is one.

Put $x=H/36$ and $v=\log x$. The joint triangle at parent 30
for this same $H$ is $G(v-\log5)$, whereas the one at parent
6 is exactly
$$
               \tfrac12\big(G(v)+G(v-\log5)\big).
$$
Indeed $K_0(36r)=\tfrac12(1+\mathbf1_{5\mid r})K_0(180r)$
since $1+2/(5-3)=2$. In the second term write $r=5s$,
use $K_0(900s)=K_0(180s)$ and $c_6(5s)=c_6(s)$.
The desired difference after multiplying by $4/3$ is therefore
$$
     \frac23\big(G(v-\log5)-G(v)\big)
             =\frac{2\log5}{3\mathfrak S}\,v+O(1).
$$
On central rows $v=L/2+O_A(\log L)$. In the
[exact triangle decomposition of the true weights](BINARY_TERNARY.md#43-the-true-row-weights)
the final coefficient is $(2\mathfrak S/L^2)(1+O_A(\log L/L))$
and all shorter coefficients have total absolute value
$O_A(\log L/L^3)$. The triangle difference is $O(L)$ at
all shorter lengths by the expansion and a bounded-length
estimate. This gives the second line in (12), with the preceding
signed comparison and noncentral error. The result says nothing
about the sign of the individual difference at a specified $p$.

## 5. Numerical check at gap two

The [archive](checks/single_twist.csv) uses the original
prime-square windows at $\alpha=0.99$ and $p>43$, without the
asymptotic lower product and row length cutoffs, as in
[the preceding experiment](BINARY_TERNARY.md#5-numerical-separation-of-the-two-effects).
It keeps the three constant products through five million.
All varying local factors are included.

The first two columns of results below use $\sum_p W_p$ as their
common denominator. The last two are means **per row** of
$|T_p|^2/W_p$. The samples at different endpoints overlap.

| $P$ | CP absolute row sum | PC absolute row sum | CP energy | PC energy |
| ---: | ---: | ---: | ---: | ---: |
| 1009 | 0.713071 | 0.825842 | 1.056173 | 1.231155 |
| 3163 | 0.497136 | 0.519058 | 1.066905 | 1.068410 |
| 9973 | 0.310349 | 0.309089 | 1.020140 | 1.016287 |
| 31607 | 0.180802 | 0.182156 | 0.966387 | 0.972852 |
| 100003 | 0.105949 | 0.106104 | 0.939006 | 0.938861 |

At $P=100003$ there are 9578 rows per orientation. The normalized
magnitudes **after** summing $T_p$ are $0.002805$ for CP and
$0.004098$ for PC. Those small numbers hide much larger
contributions before summing the phases across $p$.

The distinct parts after subtracting the measured $N_p/W_p$
are $-0.056766$ for CP and $-0.064589$ for PC, per row.
The local model gives approximately $-0.052146$ for each.
For CP the first line of (12) gives $-0.052205$ using the two
earlier projections, while the mean absolute error of this linear
combination within rows is $0.011033$. The observed model change
from $M_6(6)$ is $0.031018$ compared with the asymptotic leading
term $0.046598$. These computations do not imply (1).

### 5.1 What the divisor experiment checks

At these lengths the large logarithmic losses required by the
proof make the asymptotic cutoffs impractical. To test the
identities with nonempty sums use the **finite** choices
$$
 Y=\min\left(\lfloor\sqrt{X/p}\rfloor,
               \lfloor(p^2-3)^{1/3}\rfloor\right),\qquad
 U=\min\left(\lfloor P/p\rfloor,\lfloor(p-1)^{1/3}\rfloor\right).
$$
They ensure $Y^3<b$ and $U^3<n$ without the logarithmic margin
of (5)–(7). The archive includes the full rows and a separate
subset with $U\ge7$ when nonempty. Below 7 there is no nontrivial
small divisor of a unit modulo 1080.

For CP at the largest endpoint the signed weights $D_Y(b)$ on
prime $n$ have positive mass 593699 and negative mass 923598 in
absolute value. Compared with 547242 prime hits, neither side of
the weighted sum can be dropped. The sum of absolute row errors in
(5), divided by $\sum W_p$, is
$0.232356$. For the two replacements on all rows at the finite
cutoffs the normalized error is $0.300088$. This includes the edge
where (7) is not asserted. The corresponding PC errors are
$0.234624$ and $0.297778$. The exact identities with the removed
divisor terms restored are checked in every row. The finite
errors exceed the target statistic itself.

### Reproduction and scope

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/single_twist.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/single_twist.py) computes the direct twist,
all six partner sums, both truncated divisor weights and the local
prediction. [Tests](checks/test_single_twist.py) enumerate all 108
legal residues for each sign, check the conductors, compare
segmented counts to direct factorization, test (8) including
prime powers, and compare (11) with direct averages for all
multiples of six in a period. The earlier hit totals, diagonal
and two model projections are checked against the prior archive.

[MixedSingleTwist.lean](BitstringSieve/MixedSingleTwist.lean)
checks the finite tables at 8 and 27, the cubic and quartic
identities, the six-term expansion and norm bound, half-period
cancellation, the factor split in the support lemma, the
replacement and convolution algebra, and the local comparison
and quadratic scale change. The assembly of the character
formula and the analytic bounds are outside Lean.

The remaining question for this one character is cancellation
in (9), or in (10) with the edge handled separately. It concerns
the signed sum with the multiplicative phases **on the exact
equation**. Establishing (1) would still leave the other twists
and the other components of the original variance problem.

The [next study](SHORT_LINES.md) groups the divisors in these
sums and proves cancellation up to a line step of $X^{1+\theta}$
for each fixed $\theta<1/38$ with $\theta>0$. It also treats
the edge. What remains is a signed sum on lines with at most
one solution each.
