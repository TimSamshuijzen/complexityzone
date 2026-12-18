# Separating a prime in the two Kloosterman indices

For the full residual labels $d=a\ell$, $e=a'\ell'$ the
[previous rounding estimate](CONGRUENCE_ERRORS.md#7-what-remains-at-the-full-labels)
controlled frequencies through $X^{.063}$. Here we obtain
$$
 \boxed{0<|k|\le X^{.1999}}
$$
for the weights used in the fixed comparison and in separate
selections of the two residual labels. The natural frequency
length can reach $X^{.214001}$. In the estimate below it is
the repeated prime and frequency in a Cauchy–Schwarz square
that prevents us from covering the whole range.

There is also a result for **all frequencies**. The accessible
product of the two labels increases from $X^{.651}$ to
$X^{.7908}$ under the separation hypothesis in Section 1.
This includes all $as,a's'$ in the sample and part of the
actual $a\ell,a'\ell'$ range, whose exponents sum to between
$.7878$ and $.804$.

The proof uses the modulus average in
[Pascadi, Corollary 5.11, equation (5.31)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A).
The useful feature of the triple $p'a\ell$ is that $p'$ can
be isolated while $a\ell$ is long enough to average the
modulus after squaring. The opposite triple $pa'\ell'$ gives
a long inverse variable. We need no cancellation in either
of its two individual residual primes.

**The bound $\limsup J_p\le .098$ remains open.** These are
bounds on the congruence errors in the enlarged sums, with
consequences on the original rows in Section 7.

The [joint factor estimate](JOINT_FACTORS.md) removes the
repeated term as an obstruction for blocks admitting a
suitable subproduct across the two indices.

## 1. Statement

Use [the notation and smooth weights of the previous note](CONGRUENCE_ERRORS.md#1-the-error-to-be-estimated).
In particular $X$ tends to infinity, $L=\log X$,
$1\le h<K=\lceil40000L^2\rceil$, $M=X/P$,
$p,y=p+2bh$ are primes in $I=[P,1.01P)$ and the step
$b$ is a positive integer of scale $B$. Here $y$ denotes
$p'$. For $mp\equiv2\bmod b$ write $U=(mp-2)/b$,
$V=(my-2)/b$. The small modulus $r$ satisfies
$1\le r\le X^{.000001}$.

We estimate the signed error in counting
$d\mid U,e\mid V$ with a bounded periodic test $\chi$ on
$(b,p,y,m,U,V)\bmod r$. More precisely use the same
$\mathcal R$ as there, namely the sum of $\Psi(m/M)\chi$
over admissible integers $m$, less
$$
 \mathbf1_{(d,p)=(e,y)=(d,e)=1}
 \frac{M}{bde}\bar\chi(b,p,y)\int_{\mathbb R}\Psi(t)\,dt .
$$
Here $\bar\chi$ averages over $U\bmod r$, using
$m=(bU+2)/p$, $V=U+2hm$ in these residues. Define
$$
 \mathcal E=\sum_b W(b/B)
 \sum_{\substack{p,y=p+2bh\in I\\p,y\ {\rm prime}}}
 \sum_{d,e} A_y G_d\, B_{p,e}\,\mathcal R . \tag{1}
$$
The three weight arrays are bounded by one. The separation
of $A_y$ from $G_d$ is essential to this proof. In particular
(1) allows arbitrary separate coefficients $G_d,H_e$ by
taking $A_y=1$, $B_{p,e}=H_e$. It does not cover every
$A_{y,d}$ allowed in the earlier estimate. The labels have
all prime factors greater than $X^{.07}$, allowing 1.
They lie in dyadic blocks of scales $D,E$ and are at most
$X^{.402}$. Use exponents
$$
 x=\log_X P\in[.205,.206],\quad \beta=\log_X B\in[.203,.204],
 \quad \delta=\log_X D,\quad \eta=\log_X E,\quad
 g=\delta+\eta,\quad \rho=\log_X r .
$$

**Estimate.** Each of the following sums is $O(X^{.99998})$.

1. The part of (1) with $0<|k|\le X^{.1999}$ in the
   [Poisson expansion (4)–(5)](CONGRUENCE_ERRORS.md#2-the-modular-inverse-and-its-frequency).
2. The whole of (1) whenever $g\le .7908$. More generally
   it suffices to have
   $g\le 1+\beta-2x-.0002$.

The local cutoff ranges from $.7908$ to $.7938$. The strict
margins below absorb logarithms and bounded rescalings of the
blocks. Product bounds here refer to blocks or separate supports.
An arbitrary subset of pairs selected jointly by $d,e$ would
require another argument.

## 2. Reciprocity and separation

Write $\mathrm e(t)=\exp(2\pi i t)$, $v=y$, $n=pe$, and
put
$$
 Y=PE,\qquad H=rBDE/M .
$$
We start with the actual separated phases in the Poisson formula.
The large phase is $\mathrm e(-4hk\overline{rvd}/n)$.
Because $(rvd,n)=1$, reciprocity replaces this by
$\mathrm e(4hk\bar n/(rvd))$ and a small correction. The latter
combines with the remaining real phase exactly,
$$
 \frac{2k}{bdrpe}-\frac{4hk}{rvdpe}
       =\frac{2k}{bdrve}, \qquad v=p+2bh .
$$

Split $p,v\bmod 2hr$, $d,e\bmod r$ and the small Poisson
residue modulo $r$ as before. This costs $X^{o(1)}r^5$
and leaves a small phase depending only on $k$ for each choice.
For one sign and $|k|\asymp F$ the smooth factors separate
by [Fourier inversion as before](CONGRUENCE_ERRORS.md#separation-of-the-variables),
at total cost $O_J(H^{-1}(1+F/H)^{-J})$ for each fixed $J$.
The new real correction has derivatives of the required size
in scaled variables since $v\asymp P$ and its argument is
$O((F/H)/(PM))$. Include $v/P$ as an extra variable if
needed. The character in $(v-p)/(2hB)$ splits between $v$
and $p$. One can extend the sum to all primes $p,v$ in the
chosen classes since $W$ vanishes for nonpositive steps and
$p=v$ is already excluded by coprimality.

After collecting $(p,e)$ into $n$, at divisor-bound cost
$X^{o(1)}$, the sum to bound is
$$
 \mathcal S=\sum_{n\asymp Y}\sum_{d\asymp D} b_n g_d
       \sum_{\substack{v\asymp P\ {\rm prime},\ k\asymp F\\
                        (n,rdv)=1}}
          a_v c_k\,\mathrm e\left(\frac{4hk\bar n}{rdv}\right).
 \tag{2}
$$
Coefficients may be taken bounded by one. Use positive $k$,
conjugating if necessary. Sharp cutoffs in the frequency block
are allowed. We measure the saving relative to $YDPF$.
Including the separation and residue costs, the exponent of
the trivial bound for (1) on this block is at most
$$
 \mathcal B=1+x-\beta+f+5\rho,\qquad f=\log_X F . \tag{3}
$$
This drops a beneficial factor $1/r$.

By rapid decay we need only $F\le H X^{.000009}$, giving
$$
 0\le f\le x+\beta+g-1+.00001,\qquad
 \delta,\eta\ge .187,\quad f\le .215 . \tag{4}
$$
Indeed without the lower bounds on the labels the frequency
range would be empty. All subsequent exponents allow $o(1)$
losses. We treat multiples $v\mid k$ separately in Section 5.

## 3. A square with a shared modulus factor

In (2) first restrict to $v\nmid k$ and call the sum
$\mathcal S_*$. Cauchy–Schwarz in $(n,d)$ and smooth
majorization of the resulting **nonnegative square** give
$$
 \frac{|\mathcal S_*|^2}{(YDPF)^2}\ll
 \frac1{YD P^2F^2}
 \sum_{n,d} w(n/Y)\phi(d/D)
 \left|\sum_{\substack{v,k\\v\nmid k,\ (n,rdv)=1}}
      a_v c_k\,\mathrm e(4hk\bar n/(rdv))\right|^2. \tag{5}
$$
The smooth nonnegative majorants are supported on fixed
compact subsets of $(0,\infty)$. In particular the $d$ sum
is now over **all integers** in a smooth range. There is no
remaining prime or coefficient condition on $d$ to interfere
with the modulus average.

For two copies $(v,k),(w',l)$ use $w'$ for the second prime
and define
$$
 q=r v w',\qquad c=qd,\qquad
 \Delta=k w'-l v,\qquad A=4h\Delta .
$$
The two unit conditions together are exactly $(n,c)=1$.
A common inverse of $n$ modulo $c$ represents both smaller
inverses and the phase is $\mathrm e(A\bar n/c)$. The
common $rd$ occurs once. This works also for $v=w'$,
when $c$ is allowed to be a nonminimal modulus.

Since $v\nmid k$ and $w'\nmid l$, the equation $\Delta=0$
means $v=w'$ and $k=l$. Its contribution on the right of
(5) is $O(1/(PF))$. **This is the repeated-pair term.**
In the rest of (5) take $\Delta\ne0$. With
$$
 S(m,n;c)=\sum_{u\bmod c}^{*}\mathrm e((mu+n\bar u)/c)
$$
Poisson summation in the integer $n$ gives
$$
 \sum_{(n,c)=1} w(n/Y)\mathrm e(A\bar n/c)
 =\frac{Y}{c}\sum_{t\in\mathbb Z}
       \widehat w(tY/c) S(t,A;c). \tag{6}
$$

### The term at $t=0$

We have $|S(0,A;c)|\le (A,c)$ by the Ramanujan sum formula.
For $A\ne0$,
$$
 \sum_{d\asymp D}(A,qd)\ll X^{o(1)}D(A,q).
$$
Indeed $(A,qd)\le(A,q)(A,d)$ and expanding $(A,d)$ into
divisors proves the estimate. When $v\ne w'$ neither prime
divides $\Delta$, so $(A,q)\le r$ for large $X$.
When $v=w'$ use $(A,q)\le q$ and the fact that there are
only $O(P)$ such prime pairs. After normalization in (5)
the contribution is
$$
 \ll X^{o(1)}\left(\frac1{DP^2}+\frac1{DP}\right). \tag{7}
$$

## 4. The nonzero dual frequencies

Put
$$
 Q=rP^2,\qquad C=QD,\qquad T=C/Y .
$$
Here $T$ is the dual length, unrelated to the number of row
windows. The levels $q$ have size $Q$ and the moduli $c$
run over multiples of $q$ of size $C$. Split nonzero $t,A$
by sign and into dyadic ranges $|t|\asymp T_1$,
$|A|\asymp N$. We have $N\ll hFP$. The extra factor in
(6) is $Y/C$ times a smooth function of $|t|/T_1,c/C$ and
$q/Q$ with derivatives of fixed orders
$O_J((1+T_1/T)^{-J})$, for any fixed $J$. This includes the
factor $\phi(c/(qD))$. Both signs reduce to sums with positive
first argument and either sign in the second.

### Norm at each level

The level determines the unordered pair $\{v,w'\}$ by prime
factorization after dividing by $r$. Split the two orders.
At each level let $b_{a,q}$ collect the coefficients of the
pairs $(k,l)$ giving $|A|=a$ for the chosen sign, with
$v\nmid k,\ w'\nmid l$. The coefficient on the first argument
$|t|$ is 1, common to all levels. For each dyadic block of $a$,
$$
 \sum_{q\asymp Q}\sum_{a\asymp N}|b_{a,q}|^2
       \ll P^2 F^2(1+F/P). \tag{8}
$$
For distinct primes each fixed difference determines $k$
modulo $v$, and $k$ determines $l$. Thus each fibre has
$O(1+F/P)$ elements. Cauchy–Schwarz in the fibres gives
$O(F^2(1+F/P))$ per level. For equal primes the fibre has
$O(F)$ elements, so the total from those levels is
$O(P F^3)$, already included in (8). No cancellation within
a fibre has been used.

### Applying the spectral estimate

Use [Pascadi, Corollary 5.11 (5.31)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A)
([preprint, Corollary 17](https://arxiv.org/pdf/2404.04239#page=36)).
Use both cusps at infinity, common phase $\omega=0$, $Z=1$
and $Y_N=1$. At each nonzero level normalize the second
sequence to Euclidean norm one, and put its norm in the
level weight. The ordinary exceptional large sieve in
Assumption 5.4 then applies. Levels without a represented
prime pair are assigned weight zero. Smooth cutoffs equal
to 1 on the dyadic index blocks meet the support conditions.
The weight may vary with the level and is smooth in the
modulus as required.

In these parameters the bound for the sum of Kloosterman
sums before the prefactor $Y/C$ is at most
$$
 \begin{aligned}
 X^{o(1)}\,&(1+T_1/T)^{-J}
 C\sqrt{QT_1}\, PF(1+F/P)^{1/2}\\
 &{}\times (1+T_1/Q)^{1/2}(1+N/Q)^{1/2}
          (1+C/Q^{3/2})^{2\theta},\qquad \theta=7/64 .
 \end{aligned} \tag{9}
$$
Indeed $C^2/(C+\sqrt{T_1N})\le C$. The terms $T_1N/C^2$
are negligible in the effective range since $T=C/Y$ and
$N\ll hFP\ll YC X^{-.1}$ by (4). The large $T_1/T$ tail is
absorbed by Schwartz decay. The exceptional parameter in
(5.31) is at most $C/Q^{3/2}$, and the quoted spectral
exponent is the unconditional upper bound used there.

Summing the dyadic blocks replaces $T_1$ by $T$ in (9),
even when $T<1$, by rapid decay. Use $N/Q\ll X^{o(1)}F/P$,
$T/Q=D/Y$ and $C/Q^{3/2}\le D/P$. Multiply by $Y/C$ in
(6) and divide by $YDP^2F^2$ in (5). The resulting bound
for the nonzero dual part of the normalized square is
$$
 \boxed{X^{o(1)}\frac{\sqrt{rT}}{DF}
       (1+F/P)(1+D/Y)^{1/2}(1+D/P)^{2\theta}.} \tag{10}
$$
The factor $\sqrt{rT}$ comes from $\sqrt{QT}/P$.
It is important here that (8) bounds the norm **over levels**
and that $d$ is free after (5).

## 5. Frequencies divisible by their prime

For $v\mid k$ write $k=v j$ and $J=F/P$. Such terms require
$F\gg P$. Thus by (4), up to bounded block factors,
$$
 \delta,\eta\ge .388,\qquad J\le X^{.010}.
$$
Fix $v$ and absorb $(v,n)=1$ into $b_n$. The phase becomes
$\mathrm e(4hj\bar n/(rd))$. Relative to $YDPF$, summing over
$v$ now costs a fraction $O(1/P)$ times the largest normalized
sum on $n,d,j$ with $j\asymp J$. For that sum use Cauchy–Schwarz
in $n$ alone and a smooth majorant in $n$. After expansion
the inverse modulus is $c'=r d_1 d_2$ with coefficient
$A'=4h(j_1d_2-j_2d_1)$. The product modulus is valid also
when the labels have common factors, just as in (5).

The fraction of pairs with $A'=0$ is $O(1/D)$ since
$d_1,j_1,j_2$ determine $d_2$. For the others the zero
frequency of completion in $n$ costs at most
$|A'|/c'\ll X^{o(1)}J/D$ in the normalized square. The
nonzero frequencies cost $O(X^{o(1)}\sqrt r D/Y)$ by the
[Weil bound for classical Kloosterman sums, equation (1.4)](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70291).
Indeed the bound on $S(t,A';c')$ is at most
$X^{o(1)}\sqrt{c'}(t,c')^{1/2}$ and
$\sum_{1\le t\le R}(t,c')^{1/2}\ll X^{o(1)}R$ by summing
over divisors of $c'$. Use (6) with $c'$ and Schwartz decay.
Thus the contribution to $|\mathcal S|/(YDPF)$ from these
multiples is at most
$$
 \frac{X^{o(1)}}P\left((J/D)^{1/2}+(rD/Y)^{1/2}\right). \tag{11}
$$
This avoids charging the distinct-prime solutions of
$k w'=l v$ as a second large diagonal term.

## 6. The exponents

Start with $\mathcal B$ in (3). The following upper bounds
for individual contributions allow $o(1)$ losses.

* For (7) the exponent is at most
  $\mathcal B-(\delta+x)/2<.913$ by (4).
* For (11) it is at most
  $\mathcal B-x+\tfrac12\max(f-x-\delta,\rho+\delta-x-\eta)<.93$.
* For (10), after taking a square root and using $T=rPD/E$,
  it is at most
  $$
    \mathcal B+\frac{x-g}{4}-\frac{\min(f,x)}2
      +\frac{\rho}{2}+\frac{(\delta-\eta-x)_+}{4}
      +\theta(\delta-x)_+ < .991. \tag{12}
  $$
  Indeed $(f-x)_+\le.010$, $(\delta-\eta-x)_+\le.010$ and
  $\theta(\delta-x)_+\le.022$. Now use the upper bound on
  $f$ in (4), $g\le.804$, $x\le.206$ and $\beta\ge.203$.
  This estimate covers the entire effective frequency range
  for both full labels.

The only larger contribution to the bound is the repeated
pair from (5). Its exponent is
$$
 \boxed{\mathcal B-(x+f)/2=1+x/2-\beta+f/2+5\rho.} \tag{13}
$$
For $f\le.1999$ this is at most $.999955$. Alternatively
(4) makes it at most
$$
 x+g/2+(1-\beta)/2+.000010 .
$$
This is at most $.99991$ for $g\le1+\beta-2x-.0002$,
in particular for $g\le.7908$. This proves both estimates
in Section 1 with room to absorb $X^{o(1)}$. The bound
$.99998$ is the same one used for the finite small-prime
sieve expansion in [the previous Section 4](CONGRUENCE_ERRORS.md#4-inserting-the-sieves).

### Why the repeated term survives the square

For the full labels one can evaluate the enlarged square itself
to a power-saving error. Let $\mathcal M_2$ denote the right
side of (5), without an implied constant, and put
$$
 \mathcal D_2=\frac{1}{YD P^2F^2}
 \sum_{v,k:\,v\nmid k}|a_v c_k|^2
 \sum_{\substack{n,d\ge1\\(n,rdv)=1}}
             w(n/Y)\phi(d/D).
$$
Here the inner double sum is over all positive $n,d$ subject
to the one indicated coprimality condition. For
$g\ge .7878$ and $\delta,\eta\le .402$ we have
$$
 \boxed{\mathcal M_2=\mathcal D_2+
       O\left(\frac{X^{-.025}}{P F}\right).} \tag{14}
$$
This holds uniformly for bounded $a_v,c_k$ and the smooth
majorants in (5).

Indeed relative to $1/(P F)$ the term (7) costs at most
$X^{o(1)}F/D$. Since $\delta\ge .7878-.402=.3858$, this suffices.
After multiplying (10) by $PF$ its exponent is at most
$$
 \tfrac32 x-\tfrac12 g+(f-x)_++\rho
 +\tfrac12(\delta-\eta-x)_+ +2\theta(\delta-x)_+
 \le .309-.3939+.010+.000001+.005+.044 < -.025 .
$$
This proves (14) with the logarithms absorbed by the margin.

For example, take all the primes $v$ in $I$, the whole
dyadic frequency interval, and unit-modulus coefficients.
Then $\mathcal D_2\ge X^{-o(1)}/(PF)$. There are
$\gg PF/L$ eligible pairs by the prime number theorem and
removal of multiples of $v$. For every $d$ in the central
interval of the majorant the number of $n$ in a fixed
interval of length comparable to $Y$ coprime to $rdv$ is
$\gg Y X^{-o(1)}$ by inclusion-exclusion, since the error
is at most $\tau(rdv)$ and $\varphi(rdv)/(rdv)\gg X^{-o(1)}$.
Thus the size of the repeated term is attained in the
enlarged square for dense weights. This example does not
assert a lower bound for the original signed expression.

## 7. Consequences and the remaining loss

For the fixed comparison and separate selections in the
[previous Sections 5 and 6](CONGRUENCE_ERRORS.md#5-the-enlarged-comparison-on-the-original-rows),
the prime logarithms separate and the label weights have
the form in (1). Thus all the earlier insertions of periodic
tests, including the Bonferroni bounding term, apply on
blocks with $g\le .7908$. In particular the following
conclusions hold.

1. For the [comparison $Z$ on the exact quotient rows](CONGRUENCE_ERRORS.md#5-the-enlarged-comparison-on-the-original-rows),
   coefficients can now run through $d\le X^{.3954}$. The
   mean square in (12) there is still $O((\log L)^{-3})$.
   Centering adds only the label 1. This also extends the
   mixed and pair-weighted comparisons that follow from that
   mean square. All $s$ in the original sample are now allowed
   in $as$, since $.202+.1929=.3949$.
2. With the original prime step, exact $qjf$ and both genuine
   residual factorizations, the [rectangle bound (13)](CONGRUENCE_ERRORS.md#6-a-bound-for-both-genuine-residual-factorizations)
   now holds for sets with individual upper exponents at most
   $.402$ and **sum of upper exponents** at most $.7908$.
   In particular the entire $(as,a's')$ and $(\ell s,\ell's')$
   ranges are covered. For the two full labels $a\ell,a'\ell'$
   the bound covers, for example, all choices of the two $a$
   primes with both $\ell$ exponents at most $.1934$.
   These conclusions still use the enlargement only for
   nonnegative expressions.
3. For the rest of the full label range, the estimate on low
   frequencies is a statement about the finite smooth expansion
   in (1). It does not by itself control a signed Bonferroni
   remainder or a signed sum directly restricted to prime $b$.

The residual difficulty is quite specific. For the largest
labels at $x=.206,\beta=.203,g=.804$, (13) at $F=BDE/M$
gives $1.0065$ even with $r=1$. At this corner an improvement
by a factor slightly exceeding $X^{.0065}$ in the final bound,
or $X^{.013}$ in the normalized square, would be needed. One
can localize the missing range to
$$
 X^{2\beta-x-.0001}<|k|\le H X^{.000009}
$$
by (13). Its global lower endpoint is at least $X^{.1999}$.

The repeated-pair term arises from discarding the outer
coefficients in (5). It is **not** an identified positive
main term of the original signed error. Sharpening the estimate
on the nonzero dual frequencies alone cannot eliminate it.
To improve the cutoff by this route one would need to use the
dependence of the $pe$ and $d$ coefficients on the inner sum
before the square is majorized. Even a complete rounding
estimate would leave the exact complementary factors in
[the signed correlation](SHORT_DETERMINANTS.md#subtraction-at-the-prescribed-prime).

The [next calculation](JOINT_FACTORS.md#6-what-this-removes-from-the-prime-sum)
uses precisely this dependence before the square. In the
six-prime expansion it bounds every block admitting the
specified selection of factors and confines the remaining
Möbius product to $O(X^{.01996})$.

## 8. Verification

[ThreePrimeIndices.lean](BitstringSieve/ThreePrimeIndices.lean)
contains 21 explicit proofs covering reciprocity, the shared
modulus, the ratio and fibre identities, a complex grouped
norm bound, and the exponent budgets. The audit also counts
13 projections and auxiliary theorems generated for the
parameter structure. The Poisson and spectral
arguments above are outside Lean.
[Independent checks](checks/test_three_prime_indices.py)
test the finite identities, the completed sums, and the
exponents by rational arithmetic.
