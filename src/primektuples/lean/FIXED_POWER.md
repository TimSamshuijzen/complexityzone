# Signed correlation at one fixed primorial power

Fix $k=R_z^j$, where $R_z=\prod_{\ell\le z}\ell$ is a primorial,
$z\ge5$ and $j\ge1$. The prime separation is $6kr$ with $r$ prime.
Keep $k$ fixed while the sample grows. No average over multipliers
is used in this note.

There are three conclusions.

* **At a single power** the main positive term is the variance
  across allowed classes modulo $k$. The split of each such class
  into two modulo $2k$ subtracts its entire additional variance.
  Every other new component has coefficient of magnitude at most
  $1/2$. This gives a precise obstruction to deducing small
  variance from a small signed correlation.
* **For increasingly divisible fixed powers** the upper limits
  of the signed correlations converge to the supremum of all
  fixed-modulus variances, with the normalization below. Even
  taking absolute values row by row gives the same outer limit.
  In particular one sequence of individual powers suffices.
  No geometric averaging or uniform rate in the multiplier is
  required.
* A correction using only successive residue counts gives a
  [sufficient test at one fixed power](#42-a-sufficient-test-at-just-one-fixed-power).
  Its weights are the smallest that work for all allowed profiles
  when one uses these successive variance increments.

The common limiting value is unknown. Its vanishing would imply
the mixed-pair target. The argument does not establish that it
vanishes.

## 1. Quantities being compared

Use [the prime-step setup](PRIME_STEPS.md#1-statement) separately
for $h=2$ (CP) and $h=-2$ (PC). Thus $P=p_N$, $X=P^2$, $L=\log X$,
$L^{-A}\le 1-\alpha\le1/10$ with fixed $A$, and $I_p$ is the
original cofactor interval for the smaller trial prime $p$, with
the lower product cutoff and $|I_p|\ge X^{1/3}$ as there. Write
$$
 f(n)=\mathbf1_{n,\ pn+h\ \mathrm{both\ prime}},\qquad
 w(n)=\frac{\mathfrak S(p-1)}{(p-2)\log n\log(pn+h)},\qquad
 N_p=\sum_{I_p}f(n),\quad W_p=\sum_{I_p}w(n).
$$
Here $\mathfrak S$ is the twin-prime singular series and
$\sum_p W_p\sim Z\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2$.
All hits lie in one class modulo six. Use the same compressed
coordinate $n=n_0+6t$ as in the linked study, and let $\mathcal H_p$
be the set of hit indices $t$. Write $N=N_p,W=W_p$ within one row.

For clarity the measured centered correlation is
$$
 \begin{aligned}
 C_p^*(d)&=\frac2W\sum_{n,n+d\in I_p}\big[
 f(n)f(n+d)-K_p(d)
 (f(n)w(n+d)+w(n)f(n+d)-w(n)w(n+d))\big],\\
 B_p(k)&=k\sum_{r\ \mathrm{prime}}(\log r)C_p^*(6kr),\\
 \kappa(k)&=\Gamma(k)
   \prod_{\ell>z}\left(1-\frac2{(\ell-1)(\ell-2)}\right),\qquad
 C_p[k]=B_p(k)/\kappa(k).
 \end{aligned}                                                    \tag{1}
$$
$K_p$ is the [four-form ratio](SHARED_PRIME.md#11-four-local-forms).
All $\ell$ in products or digit sets are prime.

For a modulus $D$ write $N_b(D)$ for the number of hits in class
$b$ modulo $D$ in the $t$ coordinate. For every fixed $D$ and all
sufficiently large $X$ the allowed classes $\mathcal A_{p,D}$ exclude
the two roots of $n(pn+h)$ at each $\ell\ge5$ dividing $D$. This
also holds uniformly for $D$ bounded by any fixed power of $L$.
There are
$$
 a_D=D\prod_{\ell\mid D,\ \ell\ge5}(1-2/\ell),\qquad
 \Gamma(D)=D/a_D
$$
such classes. The variance in this note is normalized by **the
number of allowed classes**,
$$
 V_p(D)=\frac{a_D}{W}\sum_{b\in\mathcal A_{p,D}}
             (N_b(D)-W/a_D)^2
       =\frac{a_D}{W}\sum_b N_b(D)^2-2N+W.                     \tag{2}
$$
Thus $V_p(1)=(N-W)^2/W$. If $D\mid D'$ each allowed class has
exactly $a_{D'}/a_D$ allowed lifts. Cauchy–Schwarz on the fibers
shows $V_p(D)\le V_p(D')$. This normalization removes the factor
$\Gamma(D)$ in [the earlier projection](PRIME_STEPS.md#1-statement).

## 2. Formula for the fixed power

For $\ell\le z$ the next digit over a class modulo $k$ has
$m_\ell=\ell$ possible values. It specifies the lift from modulus
$\ell^j$ to $\ell^{j+1}$. For $\ell>z$ it specifies a new allowed
residue modulo $\ell$, so $m_\ell=\ell-2$. In either case write
$\beta_\ell=m_\ell-1$, and $\beta(d)=\prod_{\ell\mid d}\beta_\ell$.

For squarefree $d$ define
$$
 I_{p,d}(k)=\sum_{e\mid d}\mu(d/e)V_p(ke),\qquad
 I_{p,1}(k)=V_p(k).
$$
The individual differences are **nonnegative**, even when $d$
has several prime factors. The exact finite identity is
$$
 \sum_{d\mid R_y} I_{p,d}(k)= V_p(kR_y),\qquad y\ge z .          \tag{3}
$$
Below, $I_d$ suppresses $p,k$.

**Fixed-power formula.** For $z\le y\le\sqrt{\log L}$, uniformly
in retained rows for sufficiently large $X$,
$$
 \boxed{\quad C_p[k]=
     \sum_{d\mid R_y}\frac{\mu(d)}{\beta(d)} I_d
                    +O(W/y).\quad}                             \tag{4}
$$
The implicit constant can be taken independent of the fixed
power. In fact the proof allows $k\le L^C$ for any fixed $C$
with constants depending on $C$. Use $X\to\infty$ before
$y\to\infty$ when comparing fixed moduli. The numerator and the
centering in (1) use actual primes throughout.

### 2.1 The binary contribution

For each $b$ modulo $k$ write $x_b,y_b$ for the hit counts on its
two lifts modulo $2k$. By (2),
$$
 \begin{aligned}
 I_2&=V_p(2k)-V_p(k)=\frac{a_k}{W}\sum_b(x_b-y_b)^2,\\
 V_p(k)-I_2&=\frac{a_k}{W}\sum_b
       (2x_b-W/a_k)(2y_b-W/a_k).
 \end{aligned}                                                   \tag{5}
$$
Here and below sums over parents use only allowed classes.
An odd prime step $kr$ switches the binary digit. This accounts
for the minus sign. The isolated prime $r=2$ is included in (1)
and absorbed by the approximation in (4).

Every coefficient after $1,-1$ has magnitude at most $1/2$.
In particular
$$
 \left|C_p[k]-(2V_p(k)-V_p(2k))\right|
 \le\tfrac12\big(V_p(kR_y)-V_p(2k)\big)+O(W/y).                 \tag{6}
$$
Separating the next digit gives a sharper version,
$$
 C_p[k]= V_p(k)-I_2-\tfrac12 I_3+\tfrac12 I_6+E,\qquad
 |E|\le\tfrac14\big(V_p(kR_y)-V_p(6k)\big)+O(W/y).
                                                                    \tag{7}
$$
Indeed at 5 the next digit has five choices, and beyond $z$
the first possible new prime is at least 7 with at least five
allowed choices. The mixed component $I_6$ contributes positively.
This shows the cost of ignoring the interaction between 2 and 3.

### 2.2 A limitation of a single signed estimate

In the finite residue model give the two lifts of every parent
relative densities $1+c,1$ with $0<c\le1$. Give all further
digits uniform conditional density. The mean is $1+c/2$,
so $V_p(1)=V_p(k)=Wc^2/4$, while $I_2=Wc^2/4$. All other new
components vanish. The signed projection is exactly zero and
the parent variance is positive. Both densities are at least
one, so even a one-sided pointwise bias can be invisible.

There is a simultaneous example for any **finite** list of
powers. Let $J$ be the largest exponent. Give relative density
$1+c$ to $t\equiv0\bmod 2^{J+1}$ and density 1 elsewhere on
the allowed space. At each listed $k$ with $v_2(k)\le J$,
two endpoints differing by $k$ times an odd unit cannot both
lie in the exceptional class. The product of their excesses
over one is zero. The mean excess is $c/2^{J+1}$.

These are bounded profiles on the allowed residue classes. They
are not examples of prime indicators. They show exactly why the
finite local constraints and a single upper estimate alone do
not force the variance to vanish.

## 3. Proof of the fixed-power formula

### 3.1 The finite projection

Fix a parent $b$ and label the possible digit values at $\ell$
by a set of size $m_\ell$. Conditional on $b$ these choices are
independent in the uniform allowed residue space by the Chinese
remainder theorem. There is no independence assumption on the
observed hits. Let $u_\ell(t)$ be the digit of a hit. For two
hits in the same parent write
$$
 D_\ell(t,t')=m_\ell\mathbf1_{u_\ell(t)=u_\ell(t')}-1.
$$
Since $a_{ke}=a_k\prod_{\ell\mid e}m_\ell$ for squarefree $e$,
expanding the equalities of digits gives, for $d>1$,
$$
 I_d=\frac{a_k}{W}\sum_b
       \sum_{t,t'\in\mathcal H_p(b)}
                     \prod_{\ell\mid d}D_\ell(t,t'),             \tag{8}
$$
where $\mathcal H_p(b)$ is the set of hits above $b$. The
$-2N+W$ terms in (2) cancel for $d>1$. For $d=1$ the same
expression with the empty product needs that centering added.
Möbius inversion gives (3).

For a single digit of size $m$ the identity
$$
 m\mathbf1_{x=y}-1=\frac1m\sum_{v=1}^m
   (m\mathbf1_{x=v}-1)(m\mathbf1_{y=v}-1)
$$
expresses the contrast as an inner product. Insert these identities
in (8) and sum over ordered pairs. For each choice of the $v$'s
one gets the square of a sum over hits above $b$, proving $I_d\ge0$.

Write $P_p(k,y)=\sum_{d\mid R_y}\mu(d)I_d/\beta(d)$. Expanding
a product now gives
$$
 \begin{aligned}
 P_p(k,y)
 &=\frac{a_k}{W}\sum_b\sum_{t,t'\in\mathcal H_p(b)}
   \prod_{\ell\le y}\left(1-\frac{D_\ell(t,t')}{m_\ell-1}\right)-2N+W\\
 &=\frac{a_k}{W}\prod_{\ell\le y}\frac{m_\ell}{m_\ell-1}\,
   \#\{t,t'\in\mathcal H_p:\gcd(t-t',kR_y)=k\}-2N+W .
 \end{aligned}                                                    \tag{9}
$$
The local factor is zero for equal digits and $m_\ell/(m_\ell-1)$
otherwise. The gcd condition says the two hits have the same parent
and unequal next digits at every prime under consideration. It
also excludes self-pairs. The centered expression in (9) is the
average product of the excess densities over one, multiplied by
$W$, when the parent is uniform and each digit is followed by a
uniformly chosen different digit. This justifies the profile
interpretation in Section 2.2.

### 3.2 Matching the prime multiplier to the finite projection

For a separate cutoff $Y\ge z$ put $D=kR_Y$ and define
$$
 \kappa_Y(k)=\Gamma(k)\prod_{z<\ell\le Y}
             \left(1-\frac2{(\ell-1)(\ell-2)}\right).
$$
Use the energies of [the prime-step expansion](PRIME_STEPS.md#2-what-the-prime-sum-measures),
$$
 E_{p,q}=\sum_{a\bmod q}^*\left|\sum_{t\in\mathcal H_p} e(at/q)\right|^2,
 \qquad
 \lambda_q(k)=\frac{c_q(k)}{\varphi(q)}
             =\frac{\mu(q/(q,k))}{\varphi(q/(q,k))}.
$$
Here $e(x)=\exp(2\pi i x)$, the star indicates units and $c_q$
is the Ramanujan sum. We have the **exact** identity
$$
 \sum_{q\mid D}\lambda_q(k)E_{p,q}
       =\kappa_Y(k) W\big(P_p(k,Y)+2N-W\big).                    \tag{10}
$$
Indeed, for each reduced frequency $a/q$ with $q\mid D$ the
mean of $e(akv/q)$ over units $v\bmod D$ is $\lambda_q(k)$.
Reassemble the complete Fourier sum modulo $D$ and apply
orthogonality. An ordered pair contributes $D$ times the
probability of $kv\equiv t'-t\bmod D$. This probability is
$1/\varphi(R_Y)$ for the pairs counted in (9) and zero otherwise.
It remains to check
$$
 \frac{D}{\varphi(R_Y)}
  =\kappa_Y(k)\,a_k\prod_{\ell\le Y}\frac{m_\ell}{m_\ell-1}.
$$
At $\ell\le z$ use $\Gamma(k)a_k=k$. At $\ell>z$ use
$\ell(\ell-3)/((\ell-1)(\ell-2))=1-2/((\ell-1)(\ell-2))$.
This also explains why the eigenvalue at a new prime is
$-1/(\ell-3)$ after restriction to the allowed classes.

### 3.3 Uniform bound and tail

We detail the passage to actual primes. The only analytic inputs
are [(6), (9) and (11) in the preceding study](PRIME_STEPS.md#21-a-uniform-expansion).
With $k\le L^C$ use their saving $L^{-2}$ and a common $Q=L^B$
with $B>C+1$, increasing the exponent in the input bound on $k$
if needed. They give
$$
 \begin{aligned}
 C_p[k]&=\frac1{\kappa(k)W}\sum_{q\le Q}\lambda_q(k)E_{p,q}
                          -2N+W+O(W L^{-2}),\\
 N&\ll W,\qquad
 \sum_{\substack{q\le Q\\P^+(q)\le u}} E_{p,q}
                       \ll W^2\log^2(2u) \qquad(2\le u\le Q),
 \end{aligned}                                                    \tag{11}
$$
where $P^+(q)$ is the largest prime factor with $P^+(1)=1$.
Here $\kappa(k)$ is bounded below by the convergent positive
generic product. In particular these bounds retain the measured
first moment in (1).

Choose $Y=\lfloor\log L/(2\log\log L)\rfloor$. For large $X$,
$Y\ge\sqrt{\log L}$ and $R_Y\le Y^Y\le L$, so $D\le Q$.
All prime factors of $D$ are at most $Y$. By orthogonality and
(11),
$$
 V_p(D)+2N-W
   =\frac{\sum_{q\mid D}E_{p,q}}{\Gamma(D)W}
   \ll W\frac{\log^2(2Y)}{\Gamma(D)}\ll W.                     \tag{12}
$$
In the last step Mertens' product estimate gives
$\Gamma(D)=\prod_{5\le\ell\le Y}(1-2/\ell)^{-1}\asymp\log^2(2Y)$.
Consequently
$V_p(D)\ll W$ with an absolute constant for fixed powers, and
$|P_p(k,Y)|\le V_p(D)$ by (3). Every **fixed** modulus $D_0$
divides some fixed primorial power, so the same upper bound for
$V_p(D_0)$ holds for sufficiently large $X$ independently of
$D_0$ in the constant. The threshold may depend on $D_0$.

If $q\nmid D$ and $\lambda_q(k)\ne0$, then $q/(q,k)$ is
squarefree. Thus $P^+(q)>Y$ and
$|\lambda_q(k)|\le 1/(P^+(q)-1)$. Split $P^+(q)>Y$ into
dyadic intervals $(T,2T]$. By (11) their contributions to the
discarded absolute sum are $\ll W^2\log^2(2T)/T$. Summing gives
$$
 \sum_{\substack{q\le Q\\ q\nmid D}}
         |\lambda_q(k)|E_{p,q}\ll W^2\log^2(2Y)/Y .
$$
Use (10), (12) and $\kappa_Y(k)/\kappa(k)=1+O(1/Y)$ to get
$$
 C_p[k]=P_p(k,Y)+O\big(W\log^2(2Y)/Y+W L^{-2}\big).
$$
Finally pass from $Y$ back to any $z\le y\le\sqrt{\log L}$.
Each dropped $d$ contains a prime $\ell>y$ and has coefficient
of magnitude at most $1/(\ell-3)\ll 1/y$. The sum of **all**
$I_d$ for $d\mid R_Y$ is at most a constant times $W$ by
(3) and (12). This gives $O(W/y)$ for the last change. Since
$\log^2(2Y)/Y=o(1/\sqrt{\log L})$, it proves (4).

## 4. What a signed upper bound would imply

For each **fixed** $D$ and each **fixed** primorial power $k$
define upper limits, with the same samples throughout,
$$
 \begin{aligned}
 A(D)&=\limsup_{X\to\infty}\frac1Z\sum_p V_p(D),&
 M_*&=\sup_{D\ge1} A(D),\\
 S(k)&=\limsup_{X\to\infty}\frac1Z\sum_p C_p[k],&
 U(k)&=\limsup_{X\to\infty}\frac1Z\sum_p |C_p[k]|.
 \end{aligned}
$$
The quantity $M_*$ is finite by (12), and $A$ is increasing
under divisibility. Our original sufficient target is $A(1)=0$.

**Theorem.** For every single fixed power,
$$
 2A(k)-M_*\ \le\ S(k)\ \le\ U(k)\ \le\ M_* .                    \tag{13}
$$
More precisely the two largest nonconstant coefficients give
$$
 2A(k)-\tfrac12 A(2k)-\tfrac12 M_*
      \ \le\ S(k)\ \le\ \tfrac12 A(k)+\tfrac12 M_* .            \tag{14}
$$

To see this retain any fixed $y\ge z$. The parent coefficient in
(4) is one and all others have absolute value at most one. Thus
$$
 2V_p(k)-V_p(kR_y)\le P_p(k,y),\qquad
 |P_p(k,y)|\le V_p(kR_y).
$$
For the refined lower bound use (6), and for the upper bound
use that every positive nonparent coefficient is at most $1/2$.
Sum, divide by $Z$, then take upper limits in $X$. For lower
bounds one can take a subsequence realizing $A(k)$ and bound
the subtracted terms by their upper limits. Since $A(kR_y)\le M_*$
and the summed error is $O(1/y)$ after normalization, sending
$y$ to infinity gives (13) and (14).

In particular, if $S(k)\le0$ but $A(k)>0$, then
$$
             M_*\ge 2A(k),\qquad A(2k)\ge4A(k)-M_* .
$$
Cancellation requires additional variation on finer classes.
At the extreme $M_*=2A(k)$ it forces $A(2k)=M_*$. The two-density
example in Section 2.2 attains this extreme in the residue model.
If the imbalance on the binary split is negligible so that
$A(2k)=A(k)$, a nonpositive upper limit requires $M_*\ge3A(k)$.

### 4.1 The exact outer limit

The fixed-power bounds imply
$$
 \boxed{\quad
 \lim_{\min(z,j)\to\infty} S(R_z^j)
    =\lim_{\min(z,j)\to\infty} U(R_z^j)
    =M_*=\sup_{D\ge1}A(D).\quad}                               \tag{15}
$$
Given $\epsilon>0$, choose a fixed $D$ with $A(D)>M_*-\epsilon$.
For sufficiently large $z$ and $j$ every prime power dividing
$D$ divides $R_z^j$, so $D\mid R_z^j$. Then $A(R_z^j)>M_*-\epsilon$
by monotonicity. Equation (13) places both upper limits in
$[M_*-2\epsilon,M_*]$. This proves (15) without interchanging
the limits or assuming that the row distributions converge.

Thus it is enough to find **one** sequence $z_i,j_i\to\infty$
for which the sequence $S(R_{z_i}^{j_i})$ tends to zero, or even has
nonpositive lower limit in $i$.
For example one could study just $k_i=R_i^i$, one fixed multiplier
at a time. This condition is equivalent to $A(D)=0$ for every
fixed $D$, and then $U(k)=0$ for every fixed primorial power by
(13). It implies $A(1)=0$ and hence
[absolute cancellation of the first harmonic](ALIGNMENT.md#6-the-remaining-question)
and the signed mixed-pair target. The converse from $A(1)=0$ to
the vanishing of every fixed-modulus variance is not established.

The order of limits is important. Taking $k$ so large at a given
sample that no prime steps fit makes the measured correlation
zero regardless of the row variance. Equation (15) first takes
the upper limit in $X$ for **each** $k$. It supplies no bound
on the common value beyond finiteness.

### 4.2 A sufficient test at just one fixed power

There is another way to use (4) if one wants to keep **one**
$k$ throughout, for example $k=30$. It requires an explicit
correction, computable from hit counts in residue classes alone.
Use no other prime-step correlations.

Reveal the new digits in increasing prime order and let
$R_{\ell^-}=\prod_{r<\ell,\ r\ \mathrm{prime}}r$. Define
$$
 \begin{aligned}
 \Delta_{p,\ell}
    &=V_p(kR_\ell)-V_p(kR_{\ell^-}),\\
 H_p(k,y)&=\sum_{\ell\le y}\frac{\Delta_{p,\ell}}{\beta_\ell}.
 \end{aligned}
$$
This correction involves only imbalance **within** the previous
classes. In fact for $D=kR_{\ell^-}$ it uses
$$
 \Delta_{p,\ell}
   =\frac{a_D m_\ell}{W}
      \sum_{b\in\mathcal A_{p,D}}\sum_{c\ \mathrm{above}\ b}
        \left(N_c(D\ell)-\frac{N_b(D)}{m_\ell}\right)^2 .
$$
No model for the total number of hits in the parent enters this
difference. By (3) it equals the sum of $I_d$ with largest prime
factor $\ell$ and $d\mid R_\ell$.

Adding $H_p(k,y)$ to the finite projection in (9) gives
$$
 P_p(k,y)+H_p(k,y)=V_p(k)+
   \sum_{\substack{d\mid R_y\\\omega(d)\ge2}}
       \frac{1-\mu(e)/\beta(e)}{\beta_\ell}\,I_d,\qquad
       \ell=P^+(d),\quad e=d/\ell .                           \tag{16}
$$
Here $\omega$ counts distinct prime factors. For a single new
digit $e=1$ the coefficient cancels exactly. For every remaining
$d$ we have $-1\le\mu(e)/\beta(e)\le1/2$, so its coefficient
lies between $1/(2\beta_\ell)$ and $2/\beta_\ell$. The correction
is minimal among linear combinations of the increments that
guarantee the parent lower bound for all allowed profiles. Indeed
a mean-zero perturbation depending on the new digit at $\ell$
alone, small enough to preserve positive densities, has only
$I_\ell$ nonzero. Its loss is exactly $I_\ell/\beta_\ell$.

With $y=\lfloor\sqrt{\log L}\rfloor$, (4) and (16) imply
$$
 \boxed{\quad A(1)\le A(k)\le
   \limsup_{X\to\infty}\frac1Z\sum_p
               \big(C_p[k]+H_p(k,y)\big).\quad}                \tag{17}
$$
Thus a nonpositive upper limit for the corrected signed sum at
**one fixed multiplier** suffices. It is an open, stronger test.
It allows arbitrary discrepancies depending on one new digit
alone. It detects the parent error and all fixed interactions
between two or more new digits.

More precisely, vanishing of the right side is equivalent to
$A(k)=0$ together with $\sum_p I_{p,d}(k)=o(Z)$ for every fixed
squarefree $d$ with $\omega(d)\ge2$. Necessity follows from the
strict positivity in (16) and the $o(Z)$ total error in (4).
For sufficiency first keep only $d$ with $P^+(d)\le T$, a
finite set for fixed $T$. The remaining terms cost $O(Z/T)$ by
(3), (12) and the upper coefficient bound. Send $T$ to infinity.
This argument gives no reason for the required interaction
energies to vanish for the actual primes.

## 5. Numerical check

The [archive](checks/fixed_power.csv) uses the same ten samples
as the [prime-step study](PRIME_STEPS.md#6-what-the-finite-rows-show),
with $\alpha=0.99$, $p>43$, the exact square windows, no lower
product or short-row deletions, and the same three constant products
through five million. We evaluate individual $k$, with no smoothing
over multipliers. Each entry below is a sum over rows divided by
$\sum_p W_p$ at $P=100003$. In the final column the absolute value
of the difference is taken **inside** that sum.

| side | $k$ | $y$ | $V_p(k)$ | $I_2$ | $P_p(k,y)$ | measured $C_p[k]$ | absolute difference |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CP | 30 | 5 | 0.259948 | 0.278340 | -0.002686 | -0.002315 | 0.086136 |
| PC | 30 | 5 | 0.261693 | 0.280904 | -0.003501 | -0.004785 | 0.088846 |
| CP | 210 | 7 | 1.389049 | 1.462660 | -0.111091 | 0.000904 | 0.421834 |
| PC | 210 | 7 | 1.397582 | 1.476042 | -0.119628 | -0.001016 | 0.429073 |
| CP | 900 | 5 | 8.896641 | 9.160651 | 0.241024 | 0.002442 | 0.846577 |
| PC | 900 | 5 | 8.972041 | 9.227337 | 0.256858 | 0.002965 | 0.854090 |

### 5.1 How much of the cancellation is automatic?

For CP at $k=30$, $y=5$, the contributions from $d=1,2,3,6$
in (7) are
$$
          0.259948 - 0.278340 - 0.281284 + 0.293793 .
$$
Terms containing 5 add about $0.003197$. Including them, the
positive terms sum to $1.151594$ and the negative terms to
$-1.154280$. The residual is small, but there is an exact reason
for a large part of that cancellation.

For a self-pair $t=t'$ in (8) every factor is $\beta_\ell$.
After weighting in (4) the diagonal contribution to **each**
term is therefore
$$
                  \mu(d)\,a_k N_p/W_p .
$$
This includes the uncentered square inside $I_1$. The sum of
these contributions is exactly zero for any nonempty digit set.
Here $a_{30}=18$, giving a normalized magnitude of $0.313163$
per term using the [diagonal counts](checks/shared_prime.csv).
After removing self-pairs, the first four signed terms are about
$-0.053215,+0.034823,+0.031879,-0.019370$. The nonnegativity
of the individual energies applied **before** this removal.
At any fixed $k,y$ the diagonal contribution to each term is
$o(Z)$ before normalization as $X$ grows, since $N_p/W_p\ll1$
on the retained rows and $P=o(Z)$.

For the corrected test in (17), at these same CP parameters
the increments for $2,3,5$ add $2.655467$ after weighting.
This gives a corrected **finite projection** of $2.652781$
and a corrected **measured correlation** of $2.653152$.
Unlike the signed projection, the correction retains large
self-pair terms. Its value at this sample size is well above the
parent lower bound $0.259948$.

### 5.2 Finite lengths

At $k=30$ the signed aggregates in the table are close, but
the rowwise absolute difference is much larger. The CP projection
changes from $-0.002686$ to $0.012699$ when $y$ goes from 5 to 7.
Even the replacement of the measured centering by its asymptotic
value shifts the CP measurement from $-0.002315$ to $-0.124728$.
The latter is the normalized sum of
$T_p(k)/(\kappa(k)W_p)-2N_p+W_p$ using the
[raw prime count](PRIME_STEPS.md#1-statement).

At $k=900$ only $72.03\%$ of the CP model mass is in rows
with enough compressed positions for a step of size $2k$.
The measured sum on every shorter row is identically zero.
These finite computations test the identities and exhibit their
corrections. They do not measure the limiting value in (15).

### Reproduction and scope

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/fixed_power.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/fixed_power.py) computes $B_p(k)$ with the
original local centering. Independently, it records which primes
divide $(t-t')/k$ for each hit pair in the same parent and recovers
all energies by subset summation and differencing. The archive
includes $k=6$ as a comparison, for which the coefficient at the
new prime 5 has magnitude $1/2$ and the $1/4$ bound in (7) is
inapplicable. [Tests](checks/test_fixed_power.py) compare with
direct residue counts, the gcd kernel, finite Fourier summation,
the self-pair formula, the binary obstruction and the prior archive.

[MixedFixedPower.lean](BitstringSieve/MixedFixedPower.lean) checks
the single-digit identities, a sum-of-squares identity, the product
expansion and diagonal cancellation, finite signed inequalities,
the binary split, the numerical squeeze and the coefficient bounds
for the correction. The prime estimates, their assembly into (4)
and the limiting arguments are outside Lean. The missing arithmetic
estimate is a nonpositive upper bound on a sequence as in Section
4.1 or for the corrected sum at one fixed power in (17).

The [next study](BINARY_TERNARY.md) isolates $I_{p,6}(k)$ in
(16), identifies its character sums, bounds its average over
binary and ternary depths, and evaluates the first differences
between the three normalized local predictions in (7).
