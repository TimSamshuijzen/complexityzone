# Local densities in the complementary divisor sum

We can keep every prime power shared with the denominators in
the [lift variance argument](LIFT_VARIANCE.md). The loss
$Z^{50}$ and the exceptional set $G>Z$ both disappear.
The useful local observation is that if a prime meets just one
denominator, it must also meet the corresponding numerator.
This turns a cost of order $p^{-1/2}$ into one of order $p^{-1}$
before summing the auxiliary moduli.

## 1. Results

Use $M=1080$, $h=2$ or $-2$ separately, $m=p\ell\sim H$,
$r=ce\sim R$ and $rt-ms=h$. Here $d\sim A$ means $A<d\le 2A$.
The saving in each error estimate below is a power of $X$
for fixed exponents in the indicated ranges.

* For $H\asymp R\asymp X^\beta$, $1/2\le\beta<7/13$, the
  [prime count (1)](DISTINGUISHED_PRIMES.md#1-a-prime-count-with-absolute-errors)
  holds with its full interval suprema and a separate absolute
  error for each $m,c$. This includes the extension of the
  [two-prime correlation (2)](DISTINGUISHED_PRIMES.md#11-how-this-controls-the-correlation)
  under the same row restrictions.
* For **one fixed $c$**, in particular $c=1$, the count holds
  for $1/2\le\beta<6/11$. Thus the
  [prescribed-class asymptotic (3)](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors)
  holds for $1/2<\beta<6/11$, with the same leading constant.
  The original centered correlation also reaches this range
  when keeping the actual Möbius sum over $c$ inside the
  absolute value, with the original cutoffs described below.
* With [the original divisor weights and tests](SHORT_LINES.md#1-statement),
  for every fixed $0<\delta<1/14$ there is $\sigma>0$ with
$$
 \boxed{\qquad
   \sum_p |S_p(D\le X^{1+\delta},g)|\ll X^{1-\sigma},
                     \qquad D=p\ell r .\qquad}                 \tag{1}
$$
  There is no comparability requirement on $p\ell,r$ here.
  The complementary signed sum on $st<X^{1-\delta}$ remains open.

The last result uses a fourth moment **after** the divisor
switch in a sixth moment. Section 5 gives the extra estimate
that makes this possible.

### 1.1 The general moment estimate

Use the [separated coefficients](LIFT_VARIANCE.md#1-the-variance-and-a-positive-majorant)
$$
 F_q(z)=\sum_{\substack{d\sim A\\(d,q)=1}}a_d
              \sum_k b_k e_q(zk\bar d),\qquad
 \mathcal V_j=\sum_{q\sim Q}\frac1q
                  \sum_{0\ne z\bmod q}|F_q(z)|^{2j}.
$$
Here $e(x)=\exp(2\pi i x)$, $e_q(x)=e(x/q)$, and bars in
modular phases denote inverses. The coefficients are independent
of $q$, $|a_d|\le1$, and $b_k$ has supremum plus total variation
at most one on an integer interval in $[K,2K]$.
Take $Q,K\ge1$, $2K<A$ and $Q,A,K\ll X^C$ for fixed $C$.
For $j=2,3$ and every $\epsilon>0$ we obtain
$$
 \boxed{
 \frac{\mathcal V_j}{(AK)^{2j}}\ll_\epsilon X^\epsilon
 \left[
   \frac{Q}{(AK)^j}+\frac1A+\frac1Q+
   \left(\frac1K+\frac1{\sqrt A}\right)^{2j-2}
                      \left(1+\frac{A^{2j-2}}Q\right)
 \right].}                                                     \tag{2}
$$
The implied constants may depend on $C$. When $j=3$ and
$K^2\le A$ we can alternatively use
$$
 \boxed{
 \frac{\mathcal V_3}{(AK)^6}\ll_\epsilon X^\epsilon
 \left[
   \frac{Q}{(AK)^3}+\frac1A+\frac1Q+
   \frac1{K^2}\left(1+\frac{A^3}{KQ}\right)
              \left(1+\frac{K^3}{A}\right)
 \right].}                                                     \tag{3}
$$

For example take $Q\asymp R$, $A\asymp R^{1/2}$,
$K\asymp R^{1/8}$ and $R=X^{8/15}$. In (2) with $j=2$ the
rational equality term and the last term are both of order
$R^{-1/4}$. The [variance on lifts (1)](LIFT_VARIANCE.md#1-the-variance-and-a-positive-majorant)
therefore has mean upper bound $O_\epsilon(R^{5/4+\epsilon})$,
previously $O(R^{3/2}X^{-1/100000})$. We divide the sum by the
ambient modulus scale $Q$. For a subset of moduli, an average
divided by its own size costs the reciprocal density.
At $A\asymp R^{1/4}$ with the same $K,Q$, (2) for $j=3$
gives $O_\epsilon(R^{-1/8+\epsilon})$ after normalization by
$(AK)^6$.

## 2. Switching without an exceptional set

Put $n=2j$, $\epsilon_i=1$ for $i\le j$ and $-1$ otherwise, and
$$
 D_0=\prod_i d_i,\qquad
 N=\sum_i\epsilon_i k_i D_0/d_i,\qquad
 T=KA^{n-1},\qquad S=T/Q.
$$
The product $D_0$ is distinct from the original step $D$.
Majorize the modulus interval by a nonnegative smooth function
$W(q/Q)$ supported in $[1/2,4]$ in its argument. As in the
[centered expansion](LIFT_VARIANCE.md#2-what-the-zero-frequency-subtracts),
the tuple weight is the product of the $a_{d_i}b_{k_i}$,
conjugated on the second half, times
$$
  \mathcal C(N,D_0)=\sum_{(q,D_0)=1}W(q/Q)
                       \left(\mathbf1_{q\mid N}-\frac1q\right).
$$
Exact equalities $N=0$ cost $O_\epsilon(X^\epsilon Q(AK)^j)$
by [Bloom and Maynard, Theorem 2](https://arxiv.org/pdf/2011.13266#page=2)
with the [gcd grouping for repetitions](DISTINGUISHED_PRIMES.md#41-exact-rational-equalities-including-repetitions).

For $N\ne0$, let $G$ be the entire part of $|N|$ supported on
primes dividing $D_0$, and $u=|N|/G$. Switch $q=u/w$.
Comparing the reciprocal sums with their common integral gives
$$
 \mathcal C(N,D_0)=
 \sum_{(w,D_0)=1} W\left(\frac{|N|}{GwQ}\right)
              \left(\mathbf1_{w\mid N}-\frac1w\right)
 +O_\epsilon\left(X^\epsilon
           \left(\frac1Q+\min(1,Q/u)\right)\right).            \tag{4}
$$
Indeed use [the two estimates by bounded variation](LIFT_VARIANCE.md#22-the-complementary-divisor)
at scales $Q$ and $u/Q$ when $u\ge Q$. For $u<Q$ the second
reciprocal sum and its integral are both bounded.

### 2.1 A mean bound for the stripped numerator

Average over the **full** integer boxes of $r$ pairs with
arbitrary fixed signs, including all $K\le k_i\le2K$.
An upper bound on this positive sum also suffices on subintervals
after division by $(AK)^r$. Let $u_r$ denote the quantity $u$
for the $r$-term sum, and $U_r$ the absolute numerator of that
sum in lowest terms. Set both to zero at exact zero and put
$f_Y(v)=\min(1,Y/v)$ for $v>0$, $f_Y(0)=1$.
For $2\le r\le n$ and $Y>0$ we have
$$
   \mathbb E f_Y(u_r)\ll_\epsilon
                X^\epsilon\left(\frac1A+\frac{Y}{KA^{r-1}}\right).
                                                                  \tag{5}
$$
The induction uses $U_r$ as well as $u_r$. In particular the
one-term starting point is
$\mathbb E(1/U_1)=\mathbb E((k,d)/k)\ll_\epsilon X^\epsilon/K$
by counting multiples of divisors of $k$.

Fix a prefix of $r-1$ pairs with denominator product $D'$ and
reduced signed sum $a/b$, $b>0$. Thus $b\mid D'$. The event
$a=0$ has probability $O(1/A)$ since varying any one denominator
with everything else fixed gives at most one solution. Otherwise
adjoining the last pair gives numerator
$$
          (D'/b)(ad\pm kb)
$$
over $D'd$. The factor $D'/b$ is stripped entirely. Hold the
last $k$ fixed. Away from the one possible zero, let $g'$ be
the part of $|ad\pm kb|$ supported on primes dividing $D'd$.
Every prime of $g'$ divides the **fixed** integer $D'k$.
Indeed a prime dividing $d$ and $ad\pm kb$ divides $kb$.

Only $O_\epsilon(X^\epsilon)$ values of $g'$ are possible.
For $B_0,V$ positive integers of polynomial size, and $\eta>0$,
$$
 \#\{g\le V:\operatorname{rad}(g)\mid B_0\}
 \le V^\eta\prod_{p\mid B_0}(1-p^{-\eta})^{-1}.
$$
Take $\eta$ sufficiently small and use
$(1-2^{-\eta})^{-\omega(B_0)}\ll_{\eta,\epsilon} X^\epsilon$,
with $\omega$ counting distinct prime divisors.

For each $g'$ the signed quotients $t=(ad\pm kb)/g'$ are
distinct and lie in a progression of spacing $|a|/(|a|,g')$.
Moreover $(|a|,g')\mid k$ by $(a,b)=1$. Summing $f_Y(|t|)$
over this progression costs
$O_\epsilon(X^\epsilon(1+Y(|a|,k)/|a|))$ by the harmonic sum
on either side of zero. Average over $d,k$, using
$\mathbb E_k (|a|,k)\ll\tau(|a|)$ and capping the conditional
mean at one. Thus
$$
 \mathbb E f_Y(u_r)\ll_\epsilon X^\epsilon
          \left(1/A+\mathbb E f_{Y/A}(U_{r-1})\right).
$$
Since $u_r\le U_r$, the same upper bound holds for
$\mathbb E f_Y(U_r)$. This proves (5) by induction with
arbitrarily small losses at the finitely many stages.

In (4) take $Y=Q$. The term $Q/T$ is at most $Q/(AK)^j$
since $K\le A$. This accounts for the first three terms of
(2) and (3), without either a lower cutoff on $|N|$ or an upper
cutoff on $G$.

## 3. What each shared prime imposes

It helps to distinguish the actual local probability in a full
box from the weight that survives the moment inequalities.

### 3.1 Exact probabilities in the residue model

Let $\rho_n(p^\nu)$ be the probability of $p\mid D_0$ and
$p^\nu\mid N$ for independent uniform residues $d_i,k_i\bmod p^\nu$.
Set $t_i=\min(\nu,v_p(d_i))$, $m_0=\max_i t_i$ and
$J=\sum_i t_i-m_0$. Conditional on the denominators the answer is
$$
                \mathbf1_{m_0>0}\ p^{-(\nu-J)_+}.              \tag{6}
$$
The image of the linear form in the $k_i$ is the ideal generated
by all $D_0/d_i$ interpreted as products omitting $d_i$.
The least coefficient valuation truncated at $\nu$ is
$\min(\nu,J)$, giving (6). In particular
$$
 \rho_n(p)=1-(1-1/p)^n(1+n/p)
             =\binom{n+1}{2}p^{-2}+O_n(p^{-3}).
$$
Indeed $p$ fails to be shared if it divides no denominator or
if it divides exactly one $d_i$ and does not divide $k_i$.

As $A,K\to\infty$ in the full boxes, the proportion with
$(D_0,N)=1$ therefore tends to
$$
                 \prod_p (1-1/p)^n(1+n/p).
$$
For any fixed finite set of primes use the Chinese remainder
theorem. The tail beyond $P_0$ in the boxes is $O_n(1/P_0)$,
since a shared prime divides two denominators or a denominator
and its own numerator. Count multiples in the positive dyadic
boxes and use independence. In the limiting product the omitted
factors together lie between $1-\binom{n+1}2/P_0$ and $1$ by
the same union bound. The [calculation](checks/local_densities.py)
with outward rounding and $P_0=10^6$ gives

| Number of fractions $n$ | Lower bound | Upper bound |
| ---: | ---: | ---: |
| 4 | 0.040929909 | 0.040930320 |
| 6 | 0.004034498 | 0.004034584 |

Thus shared primes are typical. These probabilities concern full
integer boxes. We will use the actual divisibilities in the
weighted sums, where uniform sampling need not hold.

### 3.2 Möbius inversion with no truncation

For $N\ne0$, replace $W(|N|/(GwQ))$ in (4) by
$$
 \sum_{\substack{\operatorname{rad}(g)\mid D_0,\ b\mid D_0\\gb\mid N}}
                   \mu(b) W\left(\frac{|N|}{gwQ}\right).        \tag{7}
$$
For each $g\mid G$ the sum over $b$ tests $(N/g,D_0)=1$.
Only $g=G$ survives. We can impose $l=gb\le C_n T$ and
$w\le C_n S$ for a sufficiently large constant $C_n$ since
$|N|\ll_n T$ and $W$ has compact support away from zero.
With these finite outer bounds we may restore tuples with
$N=0$ in this sum because $W(0)=0$.

Discard $b$ with $\mu(b)=0$. Then the two support conditions
in (7) are exactly $\operatorname{rad}(l)\mid D_0$. In particular
$(w,l)=1$. For fixed $l$ decompose each denominator uniquely as
$$
 d_i=D_i x_i,\qquad \operatorname{rad}(D_i)\mid l,\quad
 (x_i,l)=1,\qquad P_*=\prod_i D_i .
$$
Require $\operatorname{rad}(l)\mid P_*$. For each $i$ let
$r_i$ be the product of those **distinct** primes dividing $l$
that divide $D_i$ alone among the $D_j$. Reduction of $N$
modulo such a prime leaves only the $i$-th term, so $l\mid N$
forces $r_i\mid k_i$. Write $k_i=r_i t_i$, reusing $t_i$ now
for the new integer variable. We have
$$
 r_i\mid D_i,\qquad D_i\le 2A,\qquad r_i\le 2K,\qquad
 A_i=A/D_i,\qquad K_i=K/r_i .
$$
Empty intervals may be discarded, so $A_i,K_i\ge1/2$.
Dividing by the unit $\prod_i x_i$ modulo $l$ gives the remaining
exact condition
$$
                \sum_i\epsilon_i r_i t_i (P_*/D_i)\bar x_i
                           \equiv0\pmod l .                    \tag{8}
$$

Insert the additive average over $v\bmod l$ to enforce (8).
It has total absolute coefficient mass one. For the other
divisibility test use
$$
  \mathbf1_{w\mid N}-\frac1w
    =\frac1w\sum_{0\ne z\bmod w}
          e_w\left(z\sum_i\epsilon_i k_i\bar d_i\right),
       \qquad (w,D_0)=1 .
$$
The product of the two characters in the $i$-th position is
$$
 e_{wl}(\epsilon_i B_i t_i\bar x_i),\qquad
 B_i=r_i\left(lz\overline{D_i}+wv(P_*/D_i)\right)\pmod{wl},   \tag{9}
$$
where $\overline{D_i}$ is taken modulo $w$. Crucially,
$B_i\ne0\bmod w$ for every $z\ne0\bmod w$ because $r_i,l,D_i$
are units modulo $w$. This also works for imprimitive
frequencies $z$. The case $l=1$ has no local restriction and
$w=1$ gives an empty frequency sum.

## 4. A real shift in the geometric sum

### 4.1 Continuous separation

Put
$$
 V=\frac{A^n}{gwQ}\sum_i\epsilon_i k_i/d_i,\qquad
 y=\log(D_0/A^n).
$$
Choose a fixed smooth compactly supported $\psi$ equal to one
on $[0,n\log 2]$. Then $\Phi(V,y)=W(|V|e^y)\psi(y)$ is smooth
of compact support in both variables, and equals the weight
in (7). Its Fourier transform decays faster than any power,
independently of $g,w$. With frequencies $\theta,\tau$,
Fourier inversion separates the weight into factors
$$
 e\big(\tau\log(d_i/A)\big)\,
 e\big(\epsilon_i\gamma_i t_i/x_i\big),\qquad
 \gamma_i=\frac{\theta A^n r_i}{gwQ D_i}.
$$
The first factor has modulus one and joins the denominator
coefficient. The second may oscillate rapidly.

Write $U_i(w,z)$ for the resulting sum over $x_i\sim A_i$,
$(x_i,wl)=1$, and $t_i$ in the rescaled numerator interval,
including (9), the real phase and the original coefficients.
Conjugations and signs are understood. We need the following
pointwise bound for every $z\ne0\bmod w$,
$$
 |U_i(w,z)|\ll_\epsilon X^\epsilon(1+|\theta|)^\epsilon
        (A_i+K_i)
 \ll_\epsilon X^\epsilon(1+|\theta|)^\epsilon
                 \frac{A+K\sqrt A}{\sqrt{D_i r_i}} .            \tag{10}
$$
The second inequality uses $r_i\le D_i\le2A$ and $r_i\ge1$.

For the first put $m_*=wl$. For each $x_i$ choose an integer
$s\equiv B_i\bar x_i\bmod m_*$ minimizing
$\Delta=|s+\gamma_i m_*/x_i|$. The geometric series and partial
summation in $t_i$ give $O(\min(K_i,m_*/\Delta))$, taking
the first bound if $\Delta=0$. Restricting $b_k$ to a progression
does not increase its variation. If $\Delta\le Y$ then
$$
             |x_i s+\gamma_i m_*|\le2A_iY,\qquad
             x_i s\equiv B_i\pmod {m_*}.
$$
The possible products lie in a **translated interval** and one
residue class. None is zero by (9). With $Y\le m_*$ their
absolute size is polynomial in $X$ times $1+|\theta|$.
Counting products and then their divisors gives at most
$$
      O_\epsilon\left(X^\epsilon(1+|\theta|)^\epsilon
                               (1+A_iY/m_*)\right)
$$
choices of $x_i$. Start at $Y=m_*/K_i$ and double to cover
the nearest representatives. This yields (10), including exact
resonance. For $K_i\le 2$ use the trivial bound directly.

### 4.2 Summing two factors in mean square

Write $\|\,\cdot\,\|_b$ here for the $L^b$ norm on $w\le C_n S$,
$(w,l)=1$, $0\ne z\bmod w$ with measure $1/w$ per pair.
For fixed $v,\theta,\tau$,
$$
 \|U_i\|_2^2\ll_\epsilon X^\epsilon
                  (S A_i K_i+(A_i K_i)^2).                     \tag{11}
$$
To see this include $z=0$, keeping the two characters separate
before summing. The real shift and the local character can
depend on $w$ but are independent of $z$. Orthogonality in
$z$ gives $w\mid t x'-t'x$ since $r_i,D_i$ are units.
Exact equality costs $O_\epsilon(X^\epsilon A_iK_i)$ tuples
by factoring the product $t x'$. For every other tuple
only a divisor-function number of $w$ can occur. We have
taken absolute values after orthogonality.

Apply (10) to $n-2$ factors and (11) by Cauchy–Schwarz to
the last two. Up to the losses in (10), the result is at most
$$
       (A+K\sqrt A)^{n-2}\big(SAK+(AK)^2\big)
                          \prod_i(D_i r_i)^{-1/2}.              \tag{12}
$$
The integral of the absolute Fourier transform against the
fixed powers of $1+|\theta|$ is finite, and the average in
$v$ costs one.

### 4.3 The sum over all local choices

For fixed $l$, extend the sum of the product in (12) to all
allowed prime valuations of $D_i$ even beyond the box. At a
prime $p\mid l$ put $t=p^{-1/2}$. The all-zero vector is
excluded. Each valuation vector with exactly one positive
coordinate gets an additional factor $t$ from $r_i$.
Thus the local sum is
$$
 \begin{aligned}
 B_n(p)&=(1-t)^{-n}-1-\frac{nt}{1-t}+\frac{nt^2}{1-t}\\
       &=(1-t)^{-n}-1-nt
         =\binom{n+1}{2}p^{-1}+O_n(p^{-3/2}).
 \end{aligned}                                                 \tag{13}
$$
The extra factor cancels the entire term of order $p^{-1/2}$.
For any $\eta>0$ the sum over $l=gb$ is bounded by
$$
 \sum_{l\le C_n T}\tau(l)\prod_{p\mid l} B_n(p)
 \le (C_n T)^\eta\prod_p\left(1+B_n(p)
                       \sum_{\nu\ge1}(\nu+1)p^{-\eta\nu}\right).
$$
The product converges since its local excess is
$O_{n,\eta}(p^{-1-\eta})$. Choose $\eta$ sufficiently small
to obtain $O_\epsilon(X^\epsilon)$. Divide (12) by $(AK)^n$
and use $S/(AK)=A^{n-2}/Q$. Together with (4) and (5) this
proves (2).

## 5. A fourth moment inside the sixth moment

Take $n=6$, $K^2\le A$. We keep the identical local weights
in (12) but apply Hölder to four factors. Write $L_i=A_i K_i$.
Below, $\lesssim$ suppresses factors
$X^\epsilon(1+|\theta|)^\epsilon$ with arbitrarily small
positive $\epsilon$.

If $A_i>2K$, then $2K_i<A_i$, so the earlier rational energy
argument gives
$$
      \|U_i\|_4^4\lesssim S L_i^2+L_i^4 .                      \tag{14}
$$
In detail, include $z=0$ and use orthogonality before taking
absolute values. This imposes equality modulo $w$ between
two sums of two fractions $t/x$, multiplied by a common unit
$r_i\overline{D_i}$. For a nonzero rational difference count
divisors of its cleared numerator. For equality in the rationals
use [the fourth energy bound](DISTINGUISHED_PRIMES.md#41-exact-rational-equalities-including-repetitions)
on the rescaled box. When $1/2\le K_i<1$ there is at most one
positive numerator and the same proof applies with $K_i$
replaced by one up to constants. The phase depending on $w$
causes no loss in this argument.

For $A_i\le2K$ use instead (10) and (11), with the pointwise
bound only over $z\ne0$. Since $1/2\le A_i,K_i\le2K$,
$$
 \|U_i\|_4^4
 \le \|U_i\|_\infty^2\|U_i\|_2^2
 \lesssim (A_i+K_i)^2(S+L_i)L_i
 \ll K(S+AK)L_i^2.
$$
Hence in either case
$$
 \|U_i\|_4\lesssim
 \frac{ S^{1/4}(AK)^{1/2}+AK}{\sqrt{D_i r_i}}\,
 \begin{cases}
     1 & A_i>2K,\\
     K^{1/4} & A_i\le2K .
 \end{cases}                                                   \tag{15}
$$
Here $AK\ge1$ absorbs the term with $(AK)^{3/4}$.

Order the six indices by increasing $A_i$. Apply (10) to the
first two and (15) to the other four. If all four have $A_i>2K$
there is no loss. Otherwise **both** of the first two have
$A_i\le2K$. In that case their pointwise estimates improve to
$$
   \sqrt{D_i r_i}\,(A_i+K_i)\ll K\sqrt A ,
$$
since $D_i r_i A_i^2=A r_i A_i\le4AK^2$ and
$D_i r_i K_i^2=K^2 D_i/r_i\le2AK^2$.
Relative to the general bound $O(A)$ after multiplying by
$\sqrt{D_i r_i}$, the two together cost $O(K^2/A)$.
The four losses in (15) cost at most $K$ together.

Hölder, integration and the same local sum (13) therefore
bound the switched part by
$$
 \ll_\epsilon X^\epsilon A^2
                \big(S(AK)^2+(AK)^4\big)(1+K^3/A).
$$
Use $S/(AK)^2=A^3/(KQ)$ and divide by $(AK)^6$. This proves
(3). At $A=K^3$ the short intervals cost only a constant.

## 6. Transfer to prime factors

We detail the coefficient restrictions because the placement
of one absolute value changes the usable range.

### 6.1 Completion and the free variable

Use [the completion with the full phase](LIFT_VARIANCE.md#41-keeping-the-smooth-numerator).
For each $s\equiv u\bmod M$ the phase is
$e_q(k(mu+h)\overline{ce})$, $q=Mm$. In the count the zero
term is exactly the prescribed mean. In the original correlation
it vanishes on summing against $g_p(\ell s)$ because $\ell$ is
a unit modulo $M$ on contributing terms. Smooth the $x$ interval
at width $X^{1-\rho}$ and retain
$1\le K\ll X^{2\rho} HR/X$ after splitting the nonzero
frequencies by sign and size. The endpoint error
$O_\epsilon(X^\epsilon(X^{1-\rho}+H R^{3/4}))$ saves a power
in the ranges below. Fourier inversion of the smooth weight in
the logarithm costs $O(X^{6\rho}/(1+|\tau|^3))$ in each
integral after removing the scale $X/(HR)$. The weight
$(k/K)^{i\tau}$ has variation norm $O(1+|\tau|)$ and we
take moment roots before integration.

For a bilinear piece $ce=dy$, $d\sim A$, $y\sim B$,
$AB\asymp R$, take the coefficient of $d$ independent of $m$
apart from the unit test. The other coefficient may depend
on $m$. Let $T_m$ denote the separated sum over $k,d,y$
with coefficients normalized as in
[the Hölder bound (14)](LIFT_VARIANCE.md#41-keeping-the-smooth-numerator).
For fixed $m,u$ the arguments $(mu+h)\bar y\bmod q$ are
nonzero with bounded multiplicity because $(mu+h,Mm)\le2M$
and $B\ll H$. Therefore with $Q\asymp H$,
$$
 \left(\frac{\sum_{m\sim H}|T_m|}{HR}\right)^{2j}
 \ll_M \frac{K^{2j}}B\frac{\mathcal V_j}{(AK)^{2j}} .          \tag{16}
$$
A bounded number of dyadic intervals for $q$ is harmless.
For either orientation with both coefficients allowed to depend
on $m$, the [older uncentered bound (7)](DISTINGUISHED_PRIMES.md#4-a-moment-estimate-averaged-over-the-moduli)
on the shorter side gives instead
$$
        \ll_\epsilon X^\epsilon
        \left(\frac H B(K/A)^j+\frac{K^{2j}}B\right).           \tag{17}
$$

There is a useful improvement for a free or log-weighted factor
of length $\asymp Y$. In the
[completion in this factor](DISTINGUISHED_PRIMES.md#52-the-free-factor)
the full periods still cost $O_\epsilon(X^\epsilon YK/H)$
per $k$ by the Ramanujan sum, allowing a fixed class modulo $M$.
For the remaining interval the
[Weil bound for Kloosterman sums](https://arxiv.org/pdf/1502.00769#page=1)
gives $O_\epsilon(X^\epsilon\sqrt{H(k,q)})$, since the gcd of
the inverse coefficient with $q$ is at most $2M(k,q)$.
Summing before estimating this gcd by its largest value gives
$$
 \sum_{K\le k\le 2K}\sqrt{(k,q)}
 \le\sum_{\substack{d\mid q\\d\le2K}}\sqrt d\,
                     \lfloor2K/d\rfloor\le 2K\tau(q).
$$
The normalized bound after summing all the other variables is
therefore, up to $X^{O(\rho)+\epsilon}$,
$$
                       \frac{K^2}H+\frac{K\sqrt H}Y .           \tag{18}
$$
Here $Y$ may be a common lower bound for the free scales.
Keep the interval restriction on this variable directly and
use partial summation for the logarithm and the imaginary power.
The remaining cutoff separations, divisor bounds and dyadic
sums in (16) and (17) also cost $X^{O(\rho)+\epsilon}$ in the
normalized estimate after taking roots.

### 6.2 Comparable sizes

Now $H\asymp R\asymp X^\beta$. Use $a=\log_R A$, $k_0=\log_R K$,
so $k_0\le 2-1/\beta$ before arbitrarily small losses. We first
describe the splitting for $c\le R^{3/4}$ with a separate
absolute error for every $m,c$. Put $U=\lfloor R^{1/3}\rfloor$.

* For $U\le c\le R^{2/3}$ use $c,e$ directly.
* For $c<U$ apply the [Vaughan decomposition](DISTINGUISHED_PRIMES.md#5-using-the-primality-of-the-partner-factor)
  to $\Lambda(e)$ at $U$. The isolated short term is absent.
  The last convolution gives two factors at least $U$, with
  $c$ attached to the first one.
* In the first two convolutions write $ce=c b_1 b_2 y$ with
  $b_i\le U$, allowing $b_2=1$, and $y$ free or log weighted.
  If $c b_1 b_2<U$ use (18) with $Y\gg R^{2/3}$.
  If $U\le c b_1 b_2\le R^{2/3}$ take $c b_1 b_2,y$.
  Otherwise take $c b_1,b_2 y$, since
  $R^{1/3}<c b_1\le R^{2/3}$.
* For $R^{2/3}<c\le R^{3/4}$ take $d=e$ directly.
  Its exponent lies in $[1/4,1/3]$ up to $o(1)$.

Use [integer Fourier separation of comparisons](LIFT_VARIANCE.md#42-choosing-a-factor-independent-of-the-modulus)
before grouping the products. In particular $c b_1 b_2>R^{2/3}$
is a comparison of $b_2$ against a threshold depending on
$c b_1$. For a grouping $cz,d$ with $e=zd$, the restriction
$e\in J_{m,c}$ is a comparison on $d$ given $m,c,z$.
The resulting coefficient of $d$ is independent of $m$.
The phases taking absolute values, the arbitrary window transform
and the other endpoints stay on the side carrying $c$.
Split factors into classes for the prescribed residue of $e$.
This leaves the short numerator weight untouched.

Here are all the exponent comparisons, ignoring $o(1)$ from
constant factors. The free estimate (18) saves for $k_0<1/6$.
In the last case above, apply (2) and (16) with $j=3$.
The exponents to check are
$$
 3k_0-2a,\quad 6k_0-1,\quad 2k_0+a-1,\quad 2k_0+5a-2,
 \quad 6k_0-a-1,\quad 6k_0+3a-2 .
$$
The $1/Q$ contribution is dominated by the $1/A$ term.
All six are strictly negative for $k_0<1/6$.

In the middle range $1/3\le a\le2/3$ take $j=2$.
Here $K^2\le A$ by a power margin for $k_0<1/6$. The exponents
from (2) and (16) reduce to
$$
        2k_0-a,\quad 4k_0-1,\quad 2k_0+a-1,\quad 2k_0+3a-2 .
                                                                  \tag{19}
$$
For $a\le1/2$ they are strictly negative for $k_0<1/6$.

With separate absolute errors, $a$ may exceed $1/2$ because
only the side free of $c$ has an independent coefficient.
For $1/2\le a\le4/7$ use (19) with $k_0<1/7$. For
$4/7\le a\le2/3$ use (17) with the other, shorter side of exponent $1-a$.
Its exponents are $2k_0-(1-a)$ and $4k_0-a$, both negative.
This gives the first assertion since $2-1/\beta<1/7$ exactly
when $\beta<7/13$.

For one fixed $c$, the arbitrary phase depends only on $m$.
The endpoints of $J_{m,c}$ can be separated from both factors
by the [product cutoff argument](SHORT_LINES.md#31-separation-of-the-cutoffs)
applied to $e$. Thus either side can be used as the independent
one and we take the shorter side throughout. The same applies
to the original sum with $\mu(c)\mathbf1_{c\le Y_p}$, the row
window in $x$ independent of $c$, and the original size or step
cuts on $ce,mce$. The comparison $c\le Y_p$ separates in $c,p$,
and $Y_p\le X^{0.285}\le R^{2/3}$. For these boxes $p$ is the
unique prime divisor of $m$ above $X^{0.43}$ if present.
One can retain a separate phase for each $m$. In this use
there is no arbitrary phase or window depending jointly on $m,c$.
The threshold $2-1/\beta<1/6$ is exactly $\beta<6/11$.

All inequalities have fixed margins for fixed exponents in the
claimed ranges, so take $\rho$ and then $\epsilon$ sufficiently
small. The [removal of higher powers and partial summation](DISTINGUISHED_PRIMES.md#62-unequal-sizes)
apply without change since $e>R^{1/4}$. This gives the prime
version in addition to the $\Lambda$ version. For the prescribed
three-prime asymptotic take $c=1$ and sum the estimate over the
specified $p,v$ with $m=pv$ as in
[the original deduction](DISTINGUISHED_PRIMES.md#2-a-count-for-three-primes-and-two-unrestricted-factors).
The power saving concerns the error against the reciprocal-prime
main sum. Replacing that sum by its asymptotic is a separate step.

### 6.3 Unequal sizes and the whole step range

We prove (1) with the actual coefficients, including the edge
term. The range $D\le X$ is already covered by the
[short-line theorem](SHORT_LINES.md#1-statement). It remains
to treat $X<D\le X^{1+\delta}$. We have
$H\gg X^{1/2}/(\log X)^{O(1)}$, $R\gg X^{0.24}$, so both
divisors are proper by a power margin. For $R<X^{1/2-\xi}$
use [the earlier bound (15)](SHORT_LINES.md#42-smaller-partner-moduli).
Its squared normalized estimate saves since $2\delta<0.24$.

On the other boxes use base-$X$ logarithms $h_0,r_0,a,k_0$
of $H,R,A,K$. First check strict margins at $\xi=0$ before
the smoothing and divisor losses, so
$$
 h_0,r_0\ge1/2,\qquad 1\le h_0+r_0\le 1+\delta,\qquad
                   0\le k_0\le h_0+r_0-1\le\delta<1/14 .
$$
Here $m<X^{0.58}$ for small $\xi$, so $m=p\ell$ determines
$p$. Expand the coefficient of $r$ in $c,e$, retaining
$\mu(c)\mathbf1_{c\le Y_p}\Lambda(e)$. The upper bound
$Y_p\le X^{0.285}$ gives $c\le R^{5/7}$, and $r>Y_p$ holds
throughout. Use [the original separation of the row and step cuts](LIFT_VARIANCE.md#52-the-original-unequal-step-range)
as in Section 6.2. It permits us to choose the shorter factor.
In particular the arbitrary phase for the row absolute value
is a function of $m$ alone. The fixed residue test on $s$
and the coefficients on $\ell$ also stay with $m$.
Partial summation handles the two logarithms of $x,x+h$
on the original window.

Set $U=\lfloor R^{2/7}\rfloor$. For $c\ge U$ use $c,e$
directly. For $c<U$ repeat the Vaughan split at $U$, now
with the two thresholds $R^{2/7},R^{5/7}$. In the regrouped
case $c b_1 b_2>R^{5/7}$ implies
$R^{3/7}<c b_1\le R^{4/7}$. The free factor has
$Y\gg R^{5/7}$ and (18) gives exponents
$$
                    2k_0-h_0,\qquad k_0+h_0/2-5r_0/7 .
$$
Both are strictly negative. In every bilinear piece
$$
       2r_0/7\le a\le r_0/2,\qquad B\ll R^{5/7}\ll H .
$$
In particular $2k_0<a$, which ensures $K^2\le A$ by a power
margin and $2K<A$ for large $X$.

For $a\ge3/14$ use (2) with $j=2$ in (16). The exponents are
$$
     h_0-r_0+2k_0-a,\quad 4k_0-r_0,\quad
          2k_0+a-r_0,\quad 2k_0+3a-r_0-h_0 .                   \tag{20}
$$
The first is at most $3\delta-3/14$, and the last is at most
$2\delta+r_0/2-h_0$. All are strictly negative.

For $a\le3/14$ use (3) in (16). This gives
$$
 \begin{aligned}
 & h_0-r_0+3k_0-2a,\qquad 6k_0-r_0,\\
 & 4k_0+a-r_0,\qquad 3k_0+4a-r_0-h_0,\\
 & 7k_0-r_0,\qquad 6k_0+3a-r_0-h_0 .
 \end{aligned}                                                 \tag{21}
$$
In both lists the $1/Q$ term is dominated by the $1/A$ term.
The first exponent in (21) is at most $4\delta-2/7$ by
$a\ge2r_0/7$. For the last terms of the second and third
lines use $h_0+r_0\ge1+k_0$ to bound them by
$2\delta+12/14-1$ and $5\delta+9/14-1$. The remaining
exponents are also strictly negative.

All comparisons retain a strict margin for sufficiently small
$\xi>0$, then sufficiently small $\rho>0$ and finally
$\epsilon>0$. This proves (1), also with any smaller upper
step cutoff. The [transfer including the edge](SHORT_LINES.md#21-transfer-including-the-edge)
leaves an error $O_J(X(\log X)^{-J})$ for each fixed $J$ with
the corresponding choice of the log cutoff parameter.
On the remaining steps $st=x(x+h)/D<X^{1-\delta}$. No bound
of the required strength for that whole sum follows here.

## 7. Checks and the next obstruction

[MixedLocalDensities.lean](BitstringSieve/MixedLocalDensities.lean)
verifies the finite fraction and divisibility identities, the
normalization by units and nonzero frequency, the translated
product inequality, local size estimates and the exponent
inequalities. The analytic moment bounds, prime-count estimates
and their assembly are proved in this note outside Lean.

The [archive](checks/local_densities.csv) includes exact values
of (6) averaged over denominators for $\nu=1,2,3,4$ and the
two scaled quantities $p^2\rho_n(p)$ and $p B_n(p)$.
Both approach $\binom{n+1}{2}$ for different reasons.
The [tests](checks/test_local_densities.py) compare the
valuation recursion to direct enumeration, check the product
bounds and the singleton correction, and verify the progression
spacing, full Möbius inversion, merged phases and shifted
geometric sum on small cases. They also recompute a fourth
moment with a varying real shift by counting modular collisions.

From the Lean directory run

```text
python -B checks/local_densities.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

### Where the two moments meet

The transition in (20) and (21) occurs at the limiting scales
$$
 R=X^{1/2},\quad H=X^{4/7},\quad K=X^{1/14},\quad
 A=X^{3/14},\quad B=X^{2/7}.
$$
Equivalently $A=K^3$, $B=K^4$, $Q\asymp K^8$.
The fourth moment has a rational equality term exactly at the
budget in (16). In the sixth moment the complementary scale is
$S=KA^5/Q\asymp K^8$, again the size of $Q$. The fourth
moment inside it has $S\asymp(AK)^2$, so both terms in (14)
are at the same scale.

A concrete next question is whether one can save a power on
these boxes by retaining the restriction
$z=(mu+h)\bar y$ with $y\sim K^4$ in place of completion over
all $z\bmod q$. At present the rational equality term charges
all frequencies even though each modulus uses only
$O(K^4)$ of the $O(K^8)$ frequencies. Improving this transition
alone would still leave the free-factor and shortest-factor
endpoints to address.

The [selected frequencies study](SELECTED_FREQUENCIES.md)
answers this question by fixing $y$ and completing the sum
in $m$ after squaring and applying reciprocity. It gains
$K^{-1/2+\epsilon}$ in the
normalized first absolute moment at the transition above.
Changing the cutoff in Vaughan's identity also handles the
other endpoints, extending the uniform step bound to
$\delta<1/11$.
