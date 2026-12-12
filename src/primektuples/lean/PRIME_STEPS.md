# Prime separations inside a cofactor row

Can a sparse set of separations detect the discrepancy of an entire
row? Yes, with weights. Take
$$
                  d=6kr,\qquad r\ \text{prime},\quad 1\le k\le K .
$$
Weight each representation by $k\log r/K$. Here $k$ is a multiplier.
The original gap $h=2$ or $-2$ stays fixed throughout. Only the
distance between two cofactors varies.

For **each** long row the weighted centered count recovers the
squared error of that row, up to $o(W_p)$, as soon as $K$ tends to
infinity, however slowly, below a fixed power of $\log X$. The
error can therefore be summed in absolute value over rows. Restricting
the multipliers to multiples of $D$ recovers a finer variance across
residues modulo $D$. This also explains a persistent oscillation at 5.

There is a second, one-sided reduction. It suffices to control a
geometrically weighted sequence of **powers of one primorial**.
Both reductions concern the actual prime indicators. The upper
estimate needed for cancellation remains open.

## 1. Statement

Use the [original intervals and weights](SHARED_PRIME.md#1-the-count-and-its-local-model).
Let $P=p_N$, $X=P^2$, $L=\log X$, $L^{-A}\le 1-\alpha\le 1/10$
with $A$ fixed, and $h=2$ for CP or $h=-2$ for PC. For a prime
$p$ the row $I_p$ consists of $n\ge p$ with $pn\ge X/L^F$ and
$$
 p_j^2\le pn+\max(h,0)<p_{j+1}^2,\quad
 3\le j<N,\qquad p>p_j^\alpha .
$$
Use the same sufficiently large fixed $F$ as in the linked study.
Within a row write $H=|I_p|$ and suppress $p$ on the right in
$$
 \begin{aligned}
 f(n)&=\mathbf1_{n,\ pn+h\ \mathrm{both\ prime}},&
 w(n)&=\frac{\mathfrak S(p-1)}{(p-2)\log n\log(pn+h)},\\
 N_p&=\sum_{n\in I_p} f(n),&
 W_p&=\sum_{n\in I_p} w(n).
 \end{aligned}
$$
Set $V_p=(N_p-W_p)^2/W_p$.
Here $\mathfrak S=2\prod_{\ell>2}(1-(\ell-1)^{-2})$ and $\ell$
denotes a prime. We have $W_p\asymp H/L^2$ and
$\sum_p W_p\sim Z\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2$.
Keep only rows with $H\ge X^{1/3}$ in the new tests. The others
cost $O(P X^{1/3}L^2)=o(Z)$ in the variance, even by $N_p\le H$.
Write $\mathcal V=\sum_p V_p$ on the retained rows.

Every hit is odd and has $n\equiv ph\bmod 3$. Indeed $p$ is a
unit modulo 3 and the two forbidden residues are $0,-ph$.
Let $n_0$ be the first integer in the row in this unique class
modulo 6. Put
$$
 u(t)=f(n_0+6t),\qquad 0\le t<M=H/6+O(1),
$$
extending by zero off the interval. Use the
[four-form ratio](SHARED_PRIME.md#11-four-local-forms)
$K_p(d)=\prod_\ell \ell b_\ell(d)/a_\ell^2$, where $a_\ell$
counts the allowed residues for the two forms and $b_\ell(d)$
counts those allowed also after translation by $d$. It vanishes
unless $6\mid d$. The centered count at separation $d>0$ is
$$
 C_p^*(d)=\frac{2}{W_p}\sum_{n,n+d\in I_p}
 \left[f(n)f(n+d)-K_p(d)
       \big(f(n)w(n+d)+w(n)f(n+d)-w(n)w(n+d)\big)\right].
$$
The centering retains the measured first moment. Define two finite
counts, with $r$ running over primes,
$$
 \begin{aligned}
 T_p(k)&=2k\sum_r (\log r)\sum_t u(t)u(t+kr),\\
 B_p(k)&=k\sum_r (\log r)\,C_p^*(6kr).
 \end{aligned}                                                    \tag{1}
$$
The factor two counts both orders. The weight $k$ compensates for
the shorter range of $r$.

For a positive integer $D\le L^C$ let $\mathcal A_{p,D}$ consist
of classes of $t\bmod D$ avoiding both forbidden residues at each
$\ell\ge5$ dividing $D$. Since $p,n,pn+h$ all exceed $X^{0.43}$
on these rows for large $X$, every hit belongs to this set. Put
$$
 a=|\mathcal A_{p,D}|=D\prod_{\ell\mid D,\ \ell\ge5}(1-2/\ell),
 \qquad \Gamma(D)=D/a,\qquad
 N_b=\sum_{t\equiv b\bmod D} u(t).
$$
Higher powers of a prime only lift classes. The primes 2 and 3
impose no further constraint in the $t$ coordinate.

**Theorem.** Fix $C,J>0$ and $0<\epsilon<1$. Uniformly for
positive integers $D,K$ with $DK\le L^C$, let
$$
 \eta(D,K)=K^{-1+\epsilon}\log^2(2DK)+L^{-J}.
$$
Then in every retained row,
$$
 \begin{aligned}
 \frac1K\sum_{j=1}^K T_p(Dj)
    &=D\sum_{b\in\mathcal A_{p,D}} N_b^2+O(W_p^2\eta(D,K)),\\
 \frac1K\sum_{j=1}^K B_p(Dj)
    &=\frac D{W_p}\sum_{b\in\mathcal A_{p,D}}(N_b-W_p/a)^2
                  +O(W_p\eta(D,K)).
 \end{aligned}                                                    \tag{2}
$$
The second main term splits exactly as
$$
      \Gamma(D)V_p+
      \frac D{W_p}\sum_{b\in\mathcal A_{p,D}}(N_b-N_p/a)^2.       \tag{3}
$$

### 1.1 What cancels

At $D=1$ the second square in (3) vanishes. Consequently
$$
 \boxed{\quad\sum_p\left|\frac1K\sum_{k\le K}B_p(k)-V_p\right|
                 \ll Z\eta(1,K).\quad}                           \tag{4}
$$
The same result holds on $K<k\le2K$ by subtraction, for
$2K\le L^C$. In particular the difference between the two block
means is $O(W_p\eta(1,K))$ in **each row**, irrespective of the
size of its variance. Also
$\sum_{d>0} C_p^*(d)=V_p+O(L^4)$ there. Indeed the unweighted
local estimate [(6)](SHARED_PRIME.md#21-uniform-local-sums)
and partial summation replace the sum of $K_p(|m-n|)w(m)$ over
$m\ne n$ by $W_p+O(L^2)$, and the missing diagonal costs
$N_p/W_p\ll L^2$. Thus (4) recovers the full centered sum as well,
to within an additional $O(PL^4)=o(Z)$ over rows.

For $K\to\infty$ in this range, the
[absolute first-harmonic condition](ALIGNMENT.md#6-the-remaining-question)
is therefore equivalent to
$$
 \limsup_{X\to\infty}\frac1{KZ}\sum_p\sum_{k\le K} B_p(k)\le0.     \tag{5}
$$
One may also take the upper limit in $X$ first and then let $K$
grow. This condition suffices for the signed mixed-pair limit.
The reverse implication from the signed limit is unknown.

Only $O(H\log(2K)/L)$ distinct separations occur in a row by the
prime counting upper bound applied at $H/(6k)$. Their unweighted
contribution is negligible by the
[sparse-set estimate](SHARED_PRIME.md#2-a-restriction-on-actual-prime-pairs).
The weights in (1) are essential to (4).

## 2. What the prime sum measures

Use $e(x)=\exp(2\pi i x)$,
$\widehat u(\theta)=\sum_t u(t)e(t\theta)$ and define
$$
 E_{p,q}=\sum_{a\bmod q}^*|\widehat u(a/q)|^2,\qquad
 \lambda_q(k)=\frac{c_q(k)}{\varphi(q)}
 =\frac{\mu(m)}{\varphi(m)},\qquad m=q/(q,k).
$$
The star means reduced residues and $c_q(k)=\sum_a^*e(ak/q)$.
Indeed reduction of units from $q$ to $m$ has equal fibers,
$k/(q,k)$ is a unit modulo $m$, and inclusion-exclusion gives
$c_m(1)=\mu(m)$. In particular $E_{p,1}=N_p^2$.

### 2.1 A uniform expansion

For any fixed $C,J>0$ there is $B>C$ such that with $Q=L^B$,
uniformly for $1\le k\le L^C$,
$$
 T_p(k)=\sum_{q\le Q}\lambda_q(k)E_{p,q}+O(W_p^2 L^{-J}).        \tag{6}
$$
This step needs no distribution result for pairs of primes.
The free prime in the Fourier multiplier is $r$.

Put $Y=(M-1)/k$, $D_M(\beta)=\sum_{|d|<M}e(d\beta)$ and
$$
 G_k(\theta)=k\sum_{r\le Y}(\log r)
            \big(e(kr\theta)+e(-kr\theta)\big).
$$
On the circle we claim the uniform approximation
$$
 G_k(\theta)=\sum_{q\le Q}\lambda_q(k)\sum_{a\bmod q}^*
                  D_M(\theta-a/q)+O(M L^{-J-5}).                 \tag{7}
$$

Take $U>2(J+12)$, $B>C+U+1$, $R>2B+2J+C+30$.
Use arcs of radius $2L^R/M$ about the reduced fractions with
denominators at most $Q$. They are disjoint for large $X$.
Off these arcs, approximate $k\theta$ by a reduced $b/s$ by
Dirichlet's theorem with parameter $\lfloor M/L^R\rfloor$.
Then $s\le M/L^R$ and $|k\theta-b/s|\le\min(s^{-2},2L^R/(sM))$
using representatives on the line. If $s\le L^U$, dividing by
$k$ gives a fraction of denominator at most $ks\le Q$ in range,
a contradiction. Apply
[Vaughan's exponential sum bound, as stated in Srivastav (1.1)](https://arxiv.org/pdf/2505.07803#page=2)
to get
$$
 \left|\sum_{n\le Y}\Lambda(n)e(nk\theta)\right|
 \ll (Y/\sqrt s + Y^{4/5}+\sqrt{Ys})L^3 .
$$
Removing higher prime powers costs $O(\sqrt Y L^2)$. After
multiplication by $k$ these bounds suffice because $Y\gg X^{1/3}/L^C$.
The sum of kernels off the arcs costs $O(Q^2 M/L^R)$ by the
geometric series bound.

On the arc $\theta=a/q+\beta$, split $r$ into reduced classes
modulo $m=q/(q,k)$, treating the prime divisors of $m$ separately.
We use the following small-modulus consequence of
[Bombieri–Vinogradov, Kedlaya, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html).
For any fixed $B_0,A_0>0$, $T$ of polynomial size in $X$
with $\log T\asymp L$, $m\le L^{B_0}$ and $(b,m)=1$,
$$
 \sum_{\substack{r\le y\\r\equiv b\bmod m}}\log r
       =\frac{y}{\varphi(m)}+O(T L^{-A_0})\qquad(0\le y\le T).
                                                                    \tag{8}
$$
The maximal error for a single modulus is bounded by the sum of
maximal errors. Partial summation absorbs the logarithm by increasing
the requested saving. Here take $T=Y$. The phase $e(kr\beta)$ costs
$O(1+M|\beta|)$ in partial summation, and summing the errors over
classes costs at most $Q$. Choose $A_0$ accordingly. The mean of
the rational phase is $\lambda_q(k)$ for either sign. Changing
variables in the two integrals gives
$\lambda_q(k)\int_{-(M-1)}^{M-1}e(x\beta)\,dx$. Replacing this
integral by the discrete kernel costs $O(1+M|\beta|)$ including
the zero term. The other rational points contribute at most the
off-arc bound. This proves (7).

Integrate (7) against $|\widehat u|^2$. The left side gives
$T_p(k)$. Each kernel reproduces $|\widehat u(a/q)|^2$ exactly,
since every difference of two indices has magnitude below $M$.
The integrated error is $O(M N_p L^{-J-5})$ by Parseval. This
proves (6), even using just $N_p\le M$.

### 2.2 Keeping small denominators under control

A bound growing like $\log^2 L$ for all the energies together
would lose the freedom to let $K$ grow arbitrarily slowly. The
useful parameter is the largest **prime factor** allowed in the
denominators. For $2\le y\le Q$ we have
$$
 \sum_{\substack{q\le Q\\\ell\mid q\ \Rightarrow\ \ell\le y}}
       E_{p,q}\ll W_p^2\log^2(2y).                              \tag{9}
$$

Here is a sieve proof. On $0\le t<M$ majorize $u(t)$ by a
nonnegative weight $\nu(t)$ sieving the two forms at
$\max(3,y)<\ell\le z_0=X^{1/(6(4s_0+4))}$ with $s_0\ge2$ fixed.
Each such prime forbids two classes in $t$. Use the product of
the [upper inclusion-exclusion sums](ALIGNMENT.md#21-a-common-truncation-argument)
of degrees $2(s_0+i)$ on the successive blocks
$(z_0^{2^{-i-1}},z_0^{2^{-i}}]$, $i\ge0$. Every factor is
nonnegative and equals one on survivors. In the expansion,
each squarefree modulus $d$ occurs at most once, with coefficient
of magnitude one, on $2^{\omega(d)}$ classes. We have
$d\le z_0^{4s_0+4}=X^{1/6}$.

In the independent residue model each block has bounded sum of
forbidden proportions and survival bounded below. The error of its
upper sum is at most $c^{2(s_0+i)}/(2(s_0+i))!$ for an absolute
$c$. Hence the product of upper expectations is at most a constant
times the survival product. Counting each residue class to within
one and using Mertens' product estimate gives
$$
 \sum_t\nu(t)\ll M\prod_{\max(3,y)<\ell\le z_0}(1-2/\ell)
              +X^{1/6}L^{O(1)}
       \ll W_p\log^2(2y).
$$
In particular $N_p\ll W_p$ by taking $y=2$.

For two distinct reduced fractions in (9) their difference has
denominator $b$ with $1<b\le Q^2$ and all prime factors at most
$y$. Thus $(b,d)=1$ for each sieve modulus. On one progression
modulo $d$, complete periods of the exponential cancel and the
remainder costs at most $b$. It follows that
$$
 |\widehat\nu(\theta-\theta')|\ll Q^2 X^{1/6}L^{O(1)}
 \qquad(\theta\ne\theta').
$$
There are $O(Q^2)$ frequencies, so even the sum of these bounds in
a matrix row is $o(W_p)$. For any complex coefficients $v_\theta$,
Cauchy–Schwarz and $0\le u\le\nu$ now give
$$
 \left|\sum_\theta v_\theta\widehat u(\theta)\right|^2
 \le N_p\sum_t\nu(t)\left|\sum_\theta v_\theta e(t\theta)\right|^2
 \ll W_p^2\log^2(2y)\sum_\theta|v_\theta|^2 .
$$
For the off-diagonal terms use
$2|v_\theta v_{\theta'}|\le |v_\theta|^2+|v_{\theta'}|^2$.
Taking $v_\theta$ to be the conjugate transform proves (9).

### 2.3 Averaging over the multipliers

With $m=q/(q,D)$ we have $\lambda_q(Dj)=c_m(j)/\varphi(m)$.
The average is one if $q\mid D$. Otherwise
$$
 \left|\frac1K\sum_{j\le K}\lambda_q(Dj)\right|
        \ll_\epsilon m^\epsilon\min(K^{-1},m^{-1}).             \tag{10}
$$
Indeed the unnormalized numerator is
$\sum_{e\mid m}e\mu(m/e)\lfloor K/e\rfloor$. Removing the
floors gives zero. The error is bounded by $\sigma(m)$, and
direct estimation gives $K\tau(m)$. The usual divisor bounds
give (10).

For $1<m\le K$ every prime dividing $q$ is at most $DK$ since
$q\mid Dm$. Use (9) with this cutoff, and (10). For
$2^i K<m\le2^{i+1}K$ use the cutoff $2^{i+1}DK$ capped at $Q$.
The losses in (9) grow at most quadratically in $i+\log(2DK)$,
while (10) contributes $(2^i K)^{-1+\epsilon}$. Summing gives
the error in (2). The remaining energy is exactly
$$
 \sum_{q\mid D}E_{p,q}
 =\sum_{a\bmod D}|\widehat u(a/D)|^2
 =D\sum_{b\in\mathcal A_{p,D}}N_b^2.
$$
This proves the first assertion of (2).

## 3. Centering on the same sparse set

The relevant local mean is
$$
 \kappa(k)=\frac{K_0(6k)}6
   =\prod_{\ell\ge5}\left(1-\frac2{(\ell-1)(\ell-2)}\right)
       \prod_{\ell\mid k,\ \ell\ge5}\left(1+\frac2{\ell-3}\right).
$$
Here $K_0$ is the [unit average](SHARED_PRIME.md#3-the-missing-zero-separation)
from the earlier calculation. This time $p$ stays fixed and the
units being averaged are the prime steps $r$. We claim
$$
 B_p(k)=T_p(k)/W_p-\kappa(k)(2N_p-W_p)+O(W_p L^{-J})             \tag{11}
$$
uniformly for $k\le L^C$ and every fixed $J>0$.

### 3.1 Prime shifts of the local factors

Put $T=H/(6k)$. We first prove for $0\le y\le T$ that
$$
 \sum_{r\le y}(\log r)K_p(6kr)=6\kappa(k)y+O(T L^{-J}).         \tag{12}
$$
At 2 and 3 the combined factor is 6. At $\ell\ge5$ dividing $k$
the factor is $\ell/(\ell-2)$. At the row prime $p$ it is
$1+O(1/p)$, which can be replaced by 1. At $\ell=r\ge5$ with
$r\nmid kp$ ignore the divisibility of $6kr$ by $r$ at relative
cost $O(1/r)$. These changes are harmless in (12). The products
are $O(L^{O(1)})$ by the local formula and Mertens' estimate,
and $\sum_{r\le T}(\log r)/r\ll L^2$ even summing over integers.

For each remaining $\ell\ge5$ coprime to $kp$, the factor after
these replacements is
$$
 \left(1-\frac4{(\ell-2)^2}\right)
 \left(1+\frac{\mathbf1_{6kpr\equiv 2\bmod\ell}
                +\mathbf1_{6kpr\equiv -2\bmod\ell}}{\ell-4}\right).
$$
Expand the second parentheses. A squarefree product $m$ of
chosen primes has coefficient $g(m)=\prod_{\ell\mid m}1/(\ell-4)$
on $2^{\omega(m)}$ reduced classes. For an actual term $m$ divides
$(6kpr-2)(6kpr+2)$ so $m\le X^4$ for large $X$. For a cutoff
$L^{B_1}$ the terms above it cost, before the common factors,
$$
 \ll L\sum_{L^{B_1}<m\le X^4}2^{\omega(m)}g(m)(T/m+1)
 \ll L(T L^{-B_1/2}+L^2).
$$
Indeed $\sum 2^{\omega(m)}g(m)m^{-1/2}$ converges and the sum
without the power through $X^4$ is $O(L^2)$ by the Euler product.
The tail of the mean series with $1/\varphi(m)$ is likewise
$O(L^{-B_1/2})$, by inserting $m^{1/2}$ in the convergent product.
Take $B_1$ sufficiently large. On the smaller moduli apply (8)
with an arbitrarily large saving to absorb the coefficients and
common factors. The resulting local mean for $\ell\nmid kp$ is
$$
 \left(1-\frac4{(\ell-2)^2}\right)
 \left(1+\frac2{(\ell-1)(\ell-4)}\right)
       =1-\frac2{(\ell-1)(\ell-2)} .
$$
Restoring this generic mean at $p$ costs $O(p^{-2})$ relatively.
The factors at $\ell\mid k$ give exactly the additional product
in $\kappa(k)$. This proves (12).

For fixed $n\in I_p$ sum in both directions to the edges of the
interval. Partial summation in (12) with the monotone weights
gives
$$
 S(n)=k\sum_{\pm}\sum_{r:\ n\pm6kr\in I_p}
   (\log r)K_p(6kr)w(n\pm6kr)
   =\kappa(k)W_p+O(W_p L^{-J}).
$$
Indeed $6k$ is the change of variable in the integrals, and
replacing their union by the sum of $w$ costs $O(L^{-2})$
before multiplying by $\kappa(k)$. The uniform error in (12)
costs $O(kT L^{-J-2})$. The exact subtraction in (1) is
$W_p^{-1}\sum_{n}(2f(n)-w(n))S(n)$. Since $N_p\ll W_p$, this
gives (11).

### 3.2 Average of the local mean

For $k=Dj$ expand only the extra factors at primes coprime to $D$.
This gives
$$
 \frac1K\sum_{j\le K}\kappa(Dj)=
 \kappa(D)\sum_{\substack{m\le K\\(m,6D)=1}}
 \mu^2(m)\prod_{\ell\mid m}\frac2{\ell-3}\,
                       \frac{\lfloor K/m\rfloor}{K}
 =\Gamma(D)+O_\epsilon(\Gamma(D)K^{-1+\epsilon}).                \tag{13}
$$
The coefficient before the floor ratio is $O_\epsilon(m^{-1+\epsilon})$
apart from $\kappa(D)$, by treating the finitely many small primes
separately. This controls both rounding and the tail. For
$\ell\nmid 6D$ the extra mean factor $1+2/(\ell(\ell-3))$
cancels the generic factor exactly. At $\ell\ge5$ dividing $D$
the factor is $\ell/(\ell-2)$, proving the asserted main term.
Since $\Gamma(D)\ll\log^2(2D)$, averaging (11) and using the first
line of (2) gives the second line by completion of the square.
This finishes the theorem.

## 4. A forced oscillation at 5

For $5\mid K$ consider the difference between the mean on
multiples of 5 and the overall mean. Its coefficient is
$c_5(k)=5\mathbf1_{5\mid k}-1$. By (2),
$$
 \frac1K\sum_{k\le K} c_5(k)T_p(k)
    =E_{p,5}+O(W_p^2\eta(1,K)),\qquad
 E_{p,5}=5\sum_{b\bmod5}N_b^2-N_p^2\ge\tfrac23 N_p^2.           \tag{14}
$$
Only three classes are allowed. With counts $x,y,z$ the excess
over the lower bound is
$5((x-y)^2+(y-z)^2+(z-x)^2)/3$. Even perfectly balanced allowed
classes give the $2/3$ term. The error in (14) is additive and
can dominate the lower bound in a row with few hits.

Write $I_{p,5}=\sum_{b\in\mathcal A_{p,5}}(N_b-N_p/3)^2$.
The corresponding two **centered** averages of $B_p(k)$ for
$k\le K$, each with its own denominator, are
$$
 \begin{aligned}
 \operatorname{mean}_{5\mid k} B_p(k)
     &=\tfrac53 V_p+\frac5{W_p} I_{p,5}+O(W_p\eta(1,K)),\\
 \operatorname{mean}_{5\nmid k} B_p(k)
     &=\tfrac56 V_p-\frac5{4W_p} I_{p,5}+O(W_p\eta(1,K)).
 \end{aligned}                                                    \tag{15}
$$
The second follows by subtracting the first from the total with
weights $1/5$ and $4/5$. Imbalance can give a negative contribution
on the nonmultiples even when the row variance is positive.

## 5. A one-sided test using only primorial powers

A smaller family suffices if we only seek an upper bound for
$\mathcal V$. Let $z\ge5$, $R=\prod_{\ell\le z}\ell$ and take
$J_0\ge1$ with $R^{J_0+1}\le L^C$. Then
$$
 \boxed{\quad
 \mathcal V\le
 \frac1{\Gamma(R)}\sum_{j=1}^{J_0}2^{-j}\sum_p B_p(R^j)
 +O\!\left(Z(2^{-J_0}+z^{-1/2}+L^{-J})\right).\quad}             \tag{16}
$$
In particular one can take $z=\lfloor\sqrt{\log L}\rfloor$ and
$J_0=\lfloor\log z\rfloor$ for sufficiently large $X$, even by
$R\le z^z$. At these parameters it suffices to show that the
upper limit of the weighted term divided by $Z$ is nonpositive.

To prove this fix a row and let
$$
 U_j=\sum_{q\mid R^j} E_{p,q}
    =R^j\sum_{b\bmod R^j}N_b^2 .
$$
Here $N_b$ refers to modulus $R^j$. The support restriction,
Cauchy–Schwarz and (9) give, for $1\le j\le J_0+1$,
$$
 \Gamma(R)N_p^2\le U_j\ll W_p^2\log^2(2z)\ll\Gamma(R)W_p^2 .
$$
The last comparison follows from Mertens' product estimate.

In (6) at $k=R^j$ all frequencies with $q\mid R^j$ have
coefficient one. Those with $q\mid R^{j+1}$ but $q\nmid R^j$
have coefficient at least $-1$. Their total loss is at most
$U_{j+1}-U_j$. If $q\nmid R^{j+1}$ and the coefficient is
nonzero, $m=q/(q,R^j)$ must be squarefree and have a prime
factor greater than $z$. Otherwise each exponent in $q$ is at
most $j+1$ and all its primes divide $R$. On $T<m\le2T$,
$T\ge z$, the remaining coefficients have size
$\ll T^{-3/4}$, and all prime factors of $q$ are at most $2T$.
Apply (9) with $y=\min(2T,Q)$ and sum over dyadic $T$ starting
at $z$. The total error is $O(W_p^2 z^{-1/2})$. This is where
using the prime factors in (9) instead of the size of $R^j$
matters. We have proved
$$
 T_p(R^j)\ge 2U_j-U_{j+1}-O(W_p^2(z^{-1/2}+L^{-J})).
$$
The geometric weights make the losses telescope,
$$
 \sum_{j=1}^{J_0}2^{-j}(2U_j-U_{j+1})=U_1-2^{-J_0}U_{J_0+1}.
$$
Finally $\kappa(R^j)=\Gamma(R)(1+O(1/z))$ by the tail of the
generic product, and $\sum_{j=1}^{J_0}2^{-j}=1-2^{-J_0}$.
Use (11), the two bounds for $U_j$, and $N_p\ll W_p$. After
division by $\Gamma(R)$ the lower main term in the weighted
centered count is $N_p^2/W_p-2N_p+W_p=V_p$. Summing proves (16).

This argument also gives a version with **fixed multipliers**.
For each fixed $z$ and $J_0$ take the upper limit in $X$ first.
If the normalized sum $\sum_p B_p(R^j)/Z$ has nonpositive upper
limit for each fixed power $j\ge1$ of each of an unbounded
sequence of primorials $R$, we can let $J_0$ and then $z$ tend
to infinity in (16). No uniform rate in the fixed multipliers
is required. The projection in (16) can retain extra energy
within the allowed classes, so this is a sufficient condition.
Equation (5) gives the equivalence.

## 6. What the finite rows show

The [data](checks/prime_steps.csv) use the original prime-square
windows at $\alpha=0.99$ and $p>43$, without the asymptotic
lower product or row length cutoffs. The three constant products
are truncated at five million, as in the
[shared-prime experiment](SHARED_PRIME.md). All varying factors are
included. Each entry below is a sum over rows divided by $\sum_p W_p$.
The last column takes the absolute difference **inside** that sum.
Here $A_p=K^{-1}\sum_{k\le K}B_p(k)$ and $F_p=\sum_{d>0}C_p^*(d)$.

| $P$ | side | $K$ | $V_p$ | $A_p$ | $F_p$ | absolute difference of $A_p,F_p$ |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 100003 | CP | 1 | 0.012443 | 0.000469 | 0.000163 | 0.030438 |
| 100003 | CP | 40 | 0.012443 | 0.000155 | 0.000163 | 0.014823 |
| 100003 | CP | 80 | 0.012443 | 0.000241 | 0.000163 | 0.013608 |
| 100003 | PC | 1 | 0.012469 | -0.000335 | -0.000681 | 0.031025 |
| 100003 | PC | 40 | 0.012469 | -0.000440 | -0.000681 | 0.015352 |
| 100003 | PC | 80 | 0.012469 | -0.000462 | -0.000681 | 0.013916 |

At this endpoint there are 9578 rows per orientation and 547242
CP hits and 548329 PC hits. For CP at $K=40$ the raw averages of
$T_p(k)/W_p$ on multiples and nonmultiples of 5 are respectively
$1.357721$ and $0.754681$ in the same normalization. The observed
contrast (14) divided by $W_p$ before aggregation is $0.482432$,
while the energy gives $0.717154$. The centered mean on multiples
is $-0.000029$ against the main term $0.065251$ in (15).

We can account for the difference between $V_p$ and $F_p$ exactly.
Put $S_n=\sum_{m\in I_p,\ m\ne n}K_p(|m-n|)w(m)$ and
$Q_p=\sum_n w(n)S_n$. On expanding the definition of $C_p^*$,
$$
 F_p= V_p-\frac{N_p}{W_p}-
 \left(\frac{Q_p}{W_p}-W_p\right)
 -\frac{2}{W_p}\sum_{n\in I_p}(f(n)-w(n))(S_n-W_p).
$$
For CP at $P=100003$ the [preceding data](checks/shared_prime.csv)
give the diagonal and local terms after conversion from per-row
to per-unit-weight averages. The last term follows by subtraction.
To six decimal places the decomposition is
$$
 0.000163 = 0.012443 - 0.017398 + 0.005048 + 0.000070.
$$
Thus the missing self-pairs alone cost more than the variance
at this endpoint.

The aggregate full count is already close to the sparse aggregate,
while their absolute differences across rows are much larger.
If one substitutes
the leading expression in (11) in the CP average at $K=40$, the
result becomes $-0.080973$. Short ranges of the prime $r$ occur
frequently in these data. The numbers neither estimate the
asymptotic error constants nor establish (5).

### Reproduction and scope

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/prime_steps.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/prime_steps.py) sieves the compressed hit
positions and uses zero-padded autocorrelations on the original
interval. At a positive lag let $FF$ denote the autocorrelation
of $f$ and $ZZ$ that of $f-w$. The numerator before the factor
two is $FF-K_p(d)(FF-ZZ)$. Keeping the original interval here
retains the weights at every index. [Tests](checks/test_prime_steps.py)
compare with direct enumeration, check finite Fourier averages
and local multipliers, and compare the ten row totals and weights
with the preceding experiment.

[MixedPrimeSteps.lean](BitstringSieve/MixedPrimeSteps.lean) checks
the common residue modulo six, finite centering, orthogonality of
sets of roots, summation of a uniform approximation, the variance
split, the lower bound at five, the energy increment inequality,
the geometric telescope and a conditional limit implication.
The analytic estimates and their application to primes in (2)
and (16) are mathematical arguments in this note, outside Lean.
The outstanding problem is an upper bound for the **signed**
centered counts in (5) or (16). The estimates above remove the
nonconstant oscillation under averaging. They leave the constant
term, the very variance we want to bound.

The [single-power study](FIXED_POWER.md) shows how the split
modulo $2k$ can cancel the contribution modulo $k$. It also
identifies the exact outer limit of the normalized signed tests
as the primorial and its exponent grow after the sample limit.
