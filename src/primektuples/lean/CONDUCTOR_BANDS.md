# Summing frequency bands at fixed twists

In the [two-variable completion (4)](DUAL_WINDOWS.md#2-exact-completion),
the two dual integers enter a complete sum. Adding individual
band bounds costs too much. Here we retain their phases and
group terms by a **product modulo the character conductor**.
This gives two uniform parts of the
[requested bound (19)](JOINT_FACTORS.md#7-a-smooth-form-of-the-remaining-problem),
including at zero twist.

* The whole contribution with conductor $d\le q X^{-.0133}$
  satisfies the bound. Here $q=rp'a\ell$ is the modulus
  before the two completions.
* For the remaining conductors we obtain a square sum over
  product residues, after summing across the bands. At the
  upper corner one may keep **any** $X^{.3887}$ residues per
  modulus, even with arbitrary coefficients of modulus at
  most one, and still obtain the bound. One may also allocate
  the corresponding total number of residues unevenly among
  the moduli. There is a parallel result for sparse selections
  of primitive characters.

**The unrestricted sum over the remaining product residues is
open.** At the upper corner a typical full modulus has
$X^{.608+o(1)}$ units when $r=1$. The argument below cannot
sum the estimates for separate selections to obtain (19).

## 1. Statement

Use the [previous scales and separated weights](DUAL_WINDOWS.md#1-parameters-and-results).
In particular
$$
 \begin{aligned}
 P&=X^x,\quad Y=PE=X^{x+\eta},\quad Z=rPD=X^{x+\delta+\rho},
       \quad F=X^f,\quad H=4h=X^{o(1)},\\
 .205&\le x\le.206,\quad .3939\le\delta,\eta\le.402,
 \quad 0\le\rho\le.000001,\quad 0\le f\le.215 .
 \end{aligned}
$$
Consider one separated sum
$$
 S=\sum_{q\asymp Z} B_q
     \sum_{\substack{m\asymp Y\\(m,q)=1}} A_m
     \sum_{k\asymp F} C_k\,\mathrm e(Hk\bar m/q),
 \qquad \mathrm e(t)=\exp(2\pi i t).                    \tag{1}
$$
All coefficients are $X^{o(1)}$ in absolute value. They are
independent of the other indices. For the conductor estimate
we use $m=pu$ with separate coefficients on $p\asymp P$ and
$u\asymp E$, summed over representations. These hypotheses
hold termwise after the Fourier and residue separations in
the previous notes. We use $k>0$ and handle negative
frequencies by conjugation. No prime support is required and
$q$ may have repeated prime factors.

The target used below is
$$
                  \frac{|S_{\rm part}|}{YZF}
             \ll \frac{X^{-.0066+o(1)}}{\sqrt{PF}}.     \tag{2}
$$
It suffices for (19), with room in the exponent after restoring
the Fourier costs.

Let $U_q=(\mathbb Z/q\mathbb Z)^\times$. For each $q,k$,
expand the function $z\mapsto \mathrm e(Hkz/q)$ on $U_q$
in multiplicative characters and evaluate it at $z=\bar m$.
Write $c=q/d$ for the index of the conductor $d$ and put
$L=X^{.0133}$.

**Conductor estimate.** The part with $c\ge L$ satisfies
(2), even after insertion of an arbitrary weight of modulus
at most one depending on $q,d$. This applies to the whole
projection at each conductor. It does not allow choosing
individual characters with different weights in this range.

**Product estimate.** For $c<L$, Sections 2 and 4 give an
exact decomposition into terms indexed by
$$
      (q,c,b,\lambda),\qquad c\mid q,\quad b\mid c,\quad
      (b,d)=1,\quad \lambda\in U_d .
$$
Here $b$ is a divisor from inclusion-exclusion, unrelated
to the step between endpoints. Let $S_{q,c,b,\lambda}$ be
the contribution of one such term to (1), including $B_q$.
We prove
$$
       \boxed{\displaystyle
       \sum_{q,c,b,\lambda}
       \left|\frac{S_{q,c,b,\lambda}}{YZF}\right|^2
             \ll \frac{X^{o(1)}}{ZYF}.}                \tag{3}
$$
This is a norm of **sums across bands**. The square is taken
only after the summation over the two dual frequencies and
the remaining factors at fixed indices.

Consequently any combination of at most
$$
                  N\le Z X^{\eta-.0133}                 \tag{4}
$$
terms with coefficients bounded by one satisfies (2).
Indeed Cauchy–Schwarz gives $\sqrt{N/(ZYF)}$ up to subpower
losses, and $Y=P X^\eta$. At the upper corner and $r=1$
the exponent of $N$ in (4) is $.9967$. The per-modulus
allowance $X^{\eta-.0133}$ ranges from $X^{.3806}$ to
$X^{.3887}$. There are only $X^{o(1)}$ choices of $c,b$
per modulus.

## 2. Lowering the modulus exactly

For $n\mid q$ let $P_n$ average a function on $U_q$ over
units in the same class modulo $n$. This is the orthogonal
projection onto characters of conductor dividing $n$, by
orthogonality on the kernel of reduction. Reduction onto
$U_n$ is surjective by the Chinese remainder theorem. Thus
the projection onto conductor exactly $d$ is
$$
                     P_d^*=\sum_{n\mid d}\mu(d/n)P_n .
                                                               \tag{5}
$$
The star on $P_d^*$ denotes exact conductor. In particular
$P_d^*$ can be computed by applying $P_d$ and then taking
the primitive part at modulus $d$.

Write $q=cn$ temporarily. For $f_k(z)=\mathrm e(Hkz/q)$,
we have the following formula, valid also when $(c,n)>1$,
$$
 (P_n f_k)(\bar m)=
 \frac{\varphi(n)}{\varphi(q)}
 \sum_{\substack{b\mid c\\(b,n)=1}}
 \mu(b)\frac cb\,
 \mathbf1_{c/b\mid Hk}\,
 \mathrm e\left(\frac{Hk}{c/b}\frac{\overline{bm}}{n}\right).
                                                               \tag{6}
$$
The summand is evaluated only when the divisibility holds.
To prove (6), start with $z\equiv\bar m\bmod n$. Such $z$
are already units at primes dividing $n$. Exclude the other
nonunits by inclusion-exclusion. For $b\mid z$ put $z=bw$.
The $c/b$ choices are $w=\overline{bm}+jn$ modulo $q/b$.
Their geometric sum gives the displayed indicator and phase.

For later use put $l=c/b$, $g=(H,l)$, $k=(l/g)k_0$ and
$H_0=H/g$. The shortened frequency scale is
$F_0=Fg/l$, and the coefficient in (6) is
$\ll X^{o(1)}/b$. If $F_0$ is too small to contain a
positive integer the term vanishes. The condition $(m,q)=1$
is $(m,c)=1$ together with $(m,n)=1$.

## 3. The conductor estimate

In (5) for $q/d\ge L$, each $P_n$ that occurs has
$c=q/n\ge L$. The resulting coefficient depending on $q,n$
is divisor bounded. We use (6) on these terms. For fixed
$c,b$ the number of moduli is $O(Z/c)$ and the relative
frequency length is $\ll X^{o(1)}b/c$. With the coefficient
$1/b$ this already costs at most $X^{o(1)}/c^2$ relative to
$YZF$. Thus $c\ge X^{.23}$ satisfies (2) by summation.

For $L\le c<X^{.23}$, keep the index $p$ inside the
Cauchy–Schwarz square of the
[joint factor calculation](JOINT_FACTORS.md#4-averaging-over-both-level-factors).
Enlarge the **outer** inverse variable $u$ to $bu$.
For fixed $c,b$ the four scales of that calculation are now
$$
                Y'=Yb,\qquad Z'=Z/c,\qquad W=P,\qquad
                F'=F_0=X^{o(1)}Fb/c .                  \tag{7}
$$
The exact phase is $\mathrm e(H_0 k_0\overline{p(bu)}/n)$.
The original unit conditions at $c$ separate on $p,u$ and
$(b,n)=1$ is an outer restriction. Any positive integral
$H_0=X^{o(1)}$ works in the previous argument since it
uses only its size in the gcd and spectral estimates.

The outer coefficient in $bu$ is supported on multiples of
$b$. The first Cauchy–Schwarz therefore saves $b^{-1/2}$
relative to the full length. Restoring (7), the prefactor
relative to $YZF$ for fixed $c,b$ is
$$
       \frac1b\frac{Y'Z'F'}{YZF}\, b^{-1/2}
                \ll X^{o(1)}\frac{\sqrt b}{c^2}.
$$
Summing dyadically over $c$ and its divisors costs another
factor at most $c X^{o(1)}$ at this scale. The three
terms of [the bound (11)](JOINT_FACTORS.md#4-averaging-over-both-level-factors)
then give, up to subpower factors,
$$
 \begin{aligned}
  \frac{\sqrt b}{c}\frac1{\sqrt{P F'}} &\le
                         \frac1{\sqrt{cPF}},\\
  \frac{\sqrt b}{c}\frac1{\sqrt{Z'}} &\le \frac1{\sqrt Z},\\
  \frac{\sqrt b}{c}
    \left(\frac{P^3}{Y'Z'}\right)^{1/4}\frac1{\sqrt{F'}}
      &\le (bc)^{-1/4}
            \left(\frac{P^3}{YZ}\right)^{1/4}\frac1{\sqrt F}.
 \end{aligned}                                               \tag{8}
$$
The three remaining spectral factors
$(1+F'/P)^{1/2}$, $(1+Z'/(Y'P))^{1/4}$ and
$(1+Z'/P^2)^{7/64}$ are at most the original ones up to
subpower losses. The supplementary term in the spectral
estimate is still absorbed since $H_0F'/(Y'Z')\ll
X^{o(1)}F/(YZ)$. Thus the last line of (8), including
these factors, saves more than $X^{.015}$ relative to
$1/\sqrt{PF}$ by
[the square estimate (13)](DUAL_WINDOWS.md#5-a-second-moment-for-the-full-sum).
The first line saves $X^{.00665}$ since $c\ge L$. This
proves (2) for the asserted range of conductors.

## 4. A product residue across frequency bands

For the rest of the proof $d=q/c$, $c<L$, and $n=d$
in (6). Use normalized counting measure on $U_d$.
Write $\Pi_d$ for the orthogonal projection onto primitive
characters of $U_d$ and extend those characters by zero
at nonunits. Set $e_d(t)=\mathrm e(t/d)$ and
$$
 \tau_d(\chi)=\sum_{x\in U_d}\chi(x)e_d(x),\qquad
 V_d\chi=\frac{\tau_d(\bar\chi)^2}{d}\chi
             \quad(\chi\text{ primitive}).
$$
The [primitive Gauss sum identities](https://nielsk.nl/pdfs/lseries.pdf#page=5)
make $V_d$ unitary on the primitive subspace. In a term of
(6) the primitive part of the phase is
$$
            (\Pi_d e_d)(H_0 k_0\overline{bm}) .         \tag{9}
$$
This follows by change of variable for unit $H_0k_0$.
When $(H_0k_0,d)>1$ the primitive part vanishes by the same
Gauss sum identity. Formula (9) is then zero by extension.
The remaining condition $(m,c)=1$ stays in the coefficients.

### The two-dimensional Fourier calculation

Write $m=m_0uv$ as in
[the original completion](DUAL_WINDOWS.md#2-exact-completion).
For $T=H_0k_0\overline{b m_0}$ a unit and a primitive $\chi$
we have
$$
 \frac1d \sum_{u,v\in U_d}
       \chi(T\overline{uv})e_d(a u+j v)
    =\frac{\tau_d(\bar\chi)^2}{d}\,\chi(Taj).            \tag{10}
$$
Indeed the two sums on the left separate. This remains
valid for nonunit $a$ or $j$, when both sides vanish.
The factor $1/d$ normalizes the two-dimensional Fourier
transform to preserve the Euclidean norm.

Consequently the normalized completed kernel of (9) is
$G_d(Taj)$ with $G_d=V_d\Pi_d e_d$. The residue
$\lambda=Taj\bmod d$ joins contributions from widely
different frequency bands. The factor $T$ in this definition
is essential. In the case $c=b=1$ with trivial small
characters this is the primitive part of the actual
complete kernel of (4), divided by $q$. In general we first
take the conductor component. The extra periodic weights
on $u,v$ and the restrictions at $c$ may be left in the
physical coefficients when computing (10). Equivalently
they act by additive convolution **after** the transform of
the primitive kernel. A cut made after that convolution
need not give the projection defined here.

### Recombination and the exact terms in (3)

For a function $M$ on $U_d$ define
$$
        R_d(M)=V_d^{-1}\Pi_d(M G_d).                    \tag{11}
$$
This keeps the primitive component on inversion. In particular
$R_d(1)=\Pi_d e_d$. The second projection matters because
multiplication by $M$ need not preserve primitive characters.
Using $M=\mathbf1_{\{\lambda\}}$ in (11) gives the product
residue terms. Explicitly, with $l,g,H_0$ as in Section 2,
$$
 \begin{aligned}
 S_{q,c,b,\lambda}={}&
   B_q\,\mu(b)\,\frac{\varphi(d)}{\varphi(q)}\,l
    \sum_{\substack{m\asymp Y\\(m,q)=1}} A_m
    \sum_{(l/g)k_0\asymp F} C_{(l/g)k_0}\\
 &{}\qquad\times
    R_d(\mathbf1_{\{\lambda\}})(H_0 k_0\overline{bm}) .
 \end{aligned}                                         \tag{12}
$$
The second sum uses the original frequency interval.
Adding (12) over $\lambda$, then $b,c,q$ in this range,
recovers exactly the part with $q/d<L$. No averaging in
shifts, Mellin twists or signs has taken place. This
description applies to the whole sum before narrow cuts.
An arbitrary extra window in $a,j$ cannot simply be inserted
into (12).

## 5. Size of the completed kernel

We need the uniform bound
$$
                          \|G_d\|_\infty\ll X^{o(1)} .  \tag{13}
$$
For $t\in U_d$ put
$$
    K_d(t)=\sum_{x,y\in U_d} e_d(x+y+t\overline{xy}) .
$$
Its multiplicative Fourier coefficient at $\chi$ is
$\tau_d(\bar\chi)^3/\varphi(d)$ by the substitution
$t=zxy$. Hence $G_d=\Pi_d(K_d/d)$ on units.
By (5) the projection has supremum norm at most the number
of divisors of $d$. We include the details for general $d$
because the expanded modulus need not be squarefree.

The Chinese remainder theorem splits $K_d$ into local sums
of the same form with unit arguments. At a prime $p$ use
$|K_p|\le 3p$ by
[Deligne's bound for rank three, in the normalization of (1)](https://arxiv.org/pdf/1609.09628#page=2)
and [purity of the normalized sums, Theorem 2.1](https://arxiv.org/pdf/1903.05491#page=12).
For $p^\nu$ with $\nu\ge2$ write $r_0=\lfloor\nu/2\rfloor$
and $f(x,y)=x+y+t/(xy)$ on units. Split into classes modulo
$p^{\nu-r_0}$ and sum over the last $r_0$ digits. The linear
terms show that only
$$
     x^2y\equiv xy^2\equiv t\pmod {p^{r_0}}
$$
survive. Thus $x=y$ and $x^3=t$ modulo $p^{r_0}$. There
are at most three such classes of pairs, by cyclicity for
odd prime powers and bijectivity of cubing for powers of two.
When $\nu=2r_0$ this gives $3p^{2r_0}$.

When $\nu=2r_0+1$, consider all lifts of one critical class
modulo $p^{r_0}$ together. After removing the constant phase,
the terms at increments $p^{r_0}(u,v)$ form an additive
quadratic sum modulo $p$, repeated $p^{2r_0}$ times.
The linear coefficients are the two derivatives divided by
$p^{r_0}$. The quadratic part modulo $p$ is
$(u^2+uv+v^2)/x$ by expanding both inverses. For $p>3$
its Hessian has determinant $3/x^2$, so the absolute value
of this two-dimensional sum is $p$ by completing squares.
For $p=2,3$ the trivial bound $p^2\le3p$ suffices.
This proves $|K_{p^\nu}|\le9p^\nu$ in every case.
Multiplication over the prime powers proves (13).

## 6. A large sieve across the moduli

We prove (3) by duality. Fix the integers $c,b$ and let $q=cd$
vary with $d\asymp D_1=Z/c$. Choose arbitrary complex masks
$M_d$ with
$$
                  \mathcal N_{c,b}=\sum_d\sum_{\lambda\in U_d}
                                       |M_d(\lambda)|^2 .
$$
Expand $R_d(M_d)$ in primitive characters with coefficients
$w_{d,\chi}$. By (11), (13), unitarity, and the contraction
of the projection,
$$
 \sum_d \sum_{\chi\bmod d}^{*}|w_{d,\chi}|^2
       \le \sum_d\frac1{\varphi(d)}
           \sum_{\lambda\in U_d}|M_d(\lambda)G_d(\lambda)|^2
       \ll X^{o(1)}\mathcal N_{c,b}/D_1 .                \tag{14}
$$
Here a star on a character sum means primitive characters.

After inserting (14)'s expansion in (12), the other two
character factors are
$$
   \sum_{\substack{m\asymp Y\\(m,c)=1}} A_m\bar\chi(m),
        \qquad
   \sum_{k_0\asymp F_0} C_{(l/g)k_0}\chi(k_0).
$$
The factor $\chi(H_0\bar b)$ has modulus at most one.
Coprimality with $d$ is automatic in the character. Crucially
the restriction $(m,c)=1$ is fixed as $d$ varies. So are both
coefficient sequences.

Only **after** applying Cauchy–Schwarz against (14) do we
take the absolute value of the product. Conjugate the first
polynomial, preserving its absolute value. Now the two
polynomials multiply to a single character sum in $m k_0$.
Its coefficients are divisor bounded and their squared norm
is $\ll X^{o(1)}Y F_0$. By the
[multiplicative large sieve, Theorem 3](https://arxiv.org/pdf/1201.6007#page=12),
the sum of the squared product over the primitive characters
and $d$ is at most
$$
     X^{o(1)}(D_1^2+Y F_0)Y F_0
         \ll X^{o(1)} D_1^2 Y F_0 .                     \tag{15}
$$
Indeed $YF_0\ll YF$ and $x+\eta+f<2(x+\delta+\rho-.0133)$.

Combine (14) and (15) with the $O(X^{o(1)}/b)$ coefficient
of (12). The normalized sum against these masks is at most
$$
 \begin{aligned}
   \frac{X^{o(1)}}{b Y Z F}
      \left(\frac{\mathcal N_{c,b}}{D_1}
          D_1^2 Y F_0\right)^{1/2}
       \ll \frac{X^{o(1)}}{c\sqrt b}
             \left(\frac{\mathcal N_{c,b}}{Z Y F}\right)^{1/2}.
 \end{aligned}                                          \tag{16}
$$
Since $\sum_c c^{-2}\sum_{b\mid c} b^{-1}$ is bounded,
Cauchy–Schwarz over $c,b$ proves (3). The identical argument
works if the chosen coordinates are the primitive characters
instead of the product residues. In that case use the
coefficient $\tau_d(\bar\chi)/\varphi(d)$ of $\Pi_d e_d$
directly, of magnitude $\ll X^{o(1)}/\sqrt{D_1}$.

## 7. A centered correlation for the unresolved sum

There is exact cancellation in the kernel across **all**
multiplicative shifts. Fix $d$ and $t\in U_d$. Orthogonality
and the primitive Gauss sum magnitude give
$$
 \begin{aligned}
 \sum_{\lambda\in U_d}
    G_d(t\lambda)\overline{G_d(\lambda)}
   &=\frac{d}{\varphi(d)}\sum_{\chi\bmod d}^{*}\chi(t)\\
   &=\frac{d}{\varphi(d)}
      \sum_{\substack{n\mid d\\t\equiv1\bmod n}}
                \mu(d/n)\varphi(n).                    \tag{17}
 \end{aligned}
$$
In particular for prime $d$ the sum is $-d/(d-1)$ at
**every** $t\ne1$, compared to $d(d-2)/(d-1)$ at 1.
For general $d$, denote the mean over $\lambda$ in (17)
by $m_d(t)$, dividing its right hand side by $\varphi(d)$.
The number of lifts of 1 modulo $n$ gives
$$
                \sum_{t\in U_d}|m_d(t)|
             \le \frac d{\varphi(d)}\sum_{n\mid d}1
             \ll X^{o(1)} .                            \tag{18}
$$

To state the weighted problem, write $I=(q,c,b)$ and
$$
     \frac{S_{q,c,b,\lambda}}{YZF}
                   =G_d(\lambda) W_I(\lambda).
$$
Here $W_I$ is defined by replacing
$\mathbf1_{\{\lambda\}}G_d$ inside (11) by
$\mathbf1_{\{\lambda\}}$ and normalizing (12). This
definition works even at zeros of the kernel.
The proof of (3) with the multiplier $G_d$ omitted gives
$$
              \sum_I\sum_{\lambda\in U_d}|W_I(\lambda)|^2
                         \ll X^{o(1)}/(ZYF).            \tag{19}
$$

There are at most $Z X^{o(1)}$ indices $I$. Apply
Cauchy–Schwarz over these indices, retaining the square
over the product residues. Expanding that square gives
$$
 \sum_{I,t,\lambda}
  G_d(t\lambda)\overline{G_d(\lambda)}
          W_I(t\lambda)\overline{W_I(\lambda)} .
$$
For each $I,t$ the absolute sum of the two weight factors
is at most $\|W_I\|_2^2$ by Cauchy–Schwarz. Thus replacing
the kernel product by $m_d(t)$ gives a contribution at
most $X^{o(1)}/(ZYF)$, by (18) and (19). This handles
the entire mean term, even with absolute values outside
the weight correlation at each shift.

Moreover for **any** sets $E_I\subseteq U_d$ of at most
$X^{\eta-.0133}$ shifts each, the centered terms with
$t\in E_I$ are absolutely bounded in total by
$X^{\eta-.0133+o(1)}/(ZYF)$ by (13) and (19). These two
bounds suffice after the factor $Z X^{o(1)}$ from
Cauchy–Schwarz. In particular we may remove the diagonal
$t=1$ and other exceptional shifts up to that total at
each modulus.

A sufficient estimate for (2) on the rest is therefore
$$
 \boxed{\begin{aligned}
 \left|\sum_I\sum_{t\notin E_I}\sum_{\lambda\in U_d}
 &\big[G_d(t\lambda)\overline{G_d(\lambda)}-m_d(t)\big]\\
 &\quad{}\times W_I(t\lambda)\overline{W_I(\lambda)}\right|
       \ll \frac{X^{-.0132+o(1)}}{ZPF}.
 \end{aligned}}                                         \tag{20}
$$
All shifts here are units modulo the corresponding $d$.
The mean subtraction in (20) is exact up to the separately
bounded contribution above. The step taking absolute values
after the sum over $I$ in (20) is a sufficient condition,
not a claimed equivalence with the original error.

### Removing nonconstant components as well

There is a second way to measure the remaining correlation.
For fixed $I$ put $n=\varphi(d)$ and take normalized
multiplicative Fourier coefficients in $\lambda$ of
$G_d(t\lambda)\overline{G_d(\lambda)}$ and
$W_I(t\lambda)\overline{W_I(\lambda)}$. Denote them by
$A_t(\psi)$ and $B_t(\psi)$. Write $g_\chi,w_\chi$ for the
coefficients of $G_d,W_I$. Orthogonality gives
$$
 A_t(\psi)=\sum_\chi g_\chi\overline{g_{\chi/\psi}}\chi(t),
 \qquad
 B_t(\psi)=\sum_\chi w_\chi\overline{w_{\chi/\psi}}\chi(t).
                                                               \tag{21}
$$
In this notation (20) sums $n A_t(\psi) B_t(\bar\psi)$ over
$\psi\ne1$, the retained shifts and $I$. There is no
conjugation of the second factor in this product.

For any one $\psi$, extending the sum over $t$ back to
**all** units gives
$$
 \left|n\sum_t A_t(\psi)B_t(\bar\psi)\right|
 \le n^2\max_\chi|g_\chi|^2
       \sum_\chi |w_{\bar\chi}w_{\psi\bar\chi}|
 \le \frac d n \|W_I\|_2^2 .                             \tag{22}
$$
Here $\max|g_\chi|^2\le d/n^2$ and Parseval gives
$\sum|w_\chi|^2=\|W_I\|_2^2/n$. Thus without excluding any
shifts, up to $X^{\eta-.0133}$ arbitrary character ratios
per $I$ can be removed.

One can also perform **both** exclusions. For a set $E_I$
of shifts, (21) gives $\sum_t|A_t(\psi)|^2\le d^2/n^2$
and $|B_t(\bar\psi)|\le\|W_I\|_2^2/n$. Hence the correction
to (22) from excluding $E_I$ is at most
$$
 n\sum_{t\in E_I}|A_t(\psi)B_t(\bar\psi)|
       \le \sqrt{|E_I|}\frac d n\|W_I\|_2^2 .
                                                               \tag{23}
$$
Write $D_I$ for the chosen set of nonprincipal character
ratios. By (19), summing (22) and (23) suffices whenever
$|D_I|(1+\sqrt{|E_I|})\ll X^{\eta-.0133}$. Thus in (20)
one may simultaneously omit $X^{\eta-.0133}$ shifts and,
in the expansion (21), $X^{(\eta-.0133)/2}$ character
ratios. Both selections can depend on $I$.

**Remaining gap.** The product residue estimate alone gives
at most $X^{o(1)}/(YF)$ for the left side of (20), since
there may be $O(Z)$ shifts. At $Y=Z$, $x=.206$ this is
short by $X^{.2192}$ in this square. This comparison
describes the loss in this particular argument. The
original bound from the joint square still applies to the
unrestricted sum. The exact cancellation (17) would suffice
if the weight products could be replaced by their averages
with a suitably small error. They depend on the same
residues through the inverse Gauss phases in (11). The
weighted estimate (20), the uniform bound in (19) of the
joint factor note and the $.098$ bound on $J_p$ remain open.

The [paired phase calculation](PHASE_PAIRING.md#2-undoing-the-phases-inside-the-correlation)
uses the inverse phases to reduce (20) to a positive mean
square. It reduces the missing exponent at the upper corner
to $.0132$ for general separated frequency coefficients and
$.0062$ at the natural length for additive frequency weights.

## 8. Verification

[ConductorBands.lean](BitstringSieve/ConductorBands.lean)
contains 21 proofs for finite sums, norm estimates, local
algebra and the exponent budgets. The character projections
as applied to the analytic sums, the prime-power estimate,
the spectral and large sieve arguments and the resulting
analytic statements are outside Lean.
[Independent checks](checks/test_conductor_bands.py) test
the lifts, projections, complete transforms, mask inversion,
kernel correlations and rational exponents, including
non-squarefree moduli and nonunit frequencies.
