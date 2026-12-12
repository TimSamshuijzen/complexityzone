# Summing the prime increments up to singleton classes

The [one-prime formula](SHORT_SHIFTS.md#21-what-changes-when-one-prime-is-added)
left a boundary condition. When the primorial reaches the sample
length, every residue class has at most one member and the covariance
is exactly zero. Can one sum the preceding increments to get the
count at gap two?

Here I use **one interval covering the whole sample** at every step.
This makes the residue calculations accessible by multiplicative
characters. It changes the finite model slightly from the version
with many short intervals.

* The actual increments can be summed with arbitrary log accuracy
  up to primorials $W\le X^{13/15-\varepsilon}$. This covers
  asymptotically any fixed fraction below $13/15$ of all steps.
* A coarser partition which remembers only $\gcd(b,W)$ has a
  computable baseline **all the way to singletons of the finer
  partition**. Its own cells remain large on average.
* At the endpoint the remaining discrepancy can be isolated in a
  sum over pairs of Dirichlet characters. Both conductors must
  exceed $X^{13/15-\varepsilon}$, their prime factors must largely
  coincide, and their product character must still have large
  conductor. Section 6 gives the precise test.

The last sum remains open. In particular a boundary value at the
last step cannot by itself justify extending the increment formula.
These are paper arguments using zero-density estimates. The
[Lean module](BitstringSieve/MixedAccumulation.lean) checks finite
identities, an error bound and the conditional limit reduction.

## 1. Chain and exact endpoints

Keep [the same mixed trials and three tests](SHORT_SHIFTS.md#1-count-hits-at-a-fixed-partner).
In brief, write $P=p_N$, $X=P^2$, $L=\log X$,
$L^{-A}\le1-\alpha\le1/10$ with fixed $A>0$ and
$\lambda=\log((2-\alpha)/\alpha)$. For $3\le n<N$ take
$p_n^2\le a+2<p_{n+1}^2$. The composite member $c$ is $a$ for CP
and $a+2$ for PC, with respective signs $\eta=1,-1$. Write $f(c)$
for the indicator that this is a trial, meaning that $c$ is
composite with least prime factor exceeding $p_n^\alpha$.
Extend $f$ by zero. The partner at gap two is $b=c+2\eta$, and
$F(b)=f(b-2\eta)$. Put
$$
 N_f=\sum_c f(c)\sim\lambda X/L,\qquad
 R=\sum_{F(b)=1}1/\log b\sim\lambda X/L^2,\qquad
 \mathfrak S=2\prod_{p>2}(1-(p-1)^{-2}),\quad Z=\mathfrak S R .
$$
Here $Z$ is the **exact** scale used in the tables. It is
asymptotic to the scale named $Z$ in the earlier notes.

Use the domain $0\le b<X$. We may set $G$ equal to zero on even
integers since all the trials and their even shifts have odd partners.
It vanishes also for $b\le1$. In order, the tests are

| Count $C=\sum_bF(b)G(b)$ | Value of $G(b)$ on its odd support | Target $\gamma$ for $C/Z$ |
| --- | --- | ---: |
| $M_2$ | 1 for prime $b$ | $1$ |
| $D_2$ | $2\log d/\log b$ for $b=ds$ with distinct primes $d<s$ | $2\log 2$ |
| $E_2(2)$ | the same weight for coprime whole prime powers $d<s$ | $2\log 2$ |

Let $W(z)=\prod_{p\le z}p$, $W_p=W(p)$ and $W_{p-}=W_p/p$.
Stop at the first prime $p_*$ with $W_*=W_{p_*}\ge X$.
The prime number theorem gives $p_*\sim L$ and
$X\le W_*<Xp_*\ll XL$. In every formula below $W$ is an even
primorial up to this endpoint. For residue classes $S$ modulo $W$
intersected with the domain, omit empty classes and define
$$
 A_W=\sum_S |S|\bar F_S\bar G_S,\qquad
 V_W=C-A_W,\qquad \Delta_p=V_{W_p}-V_{W_{p-}}\quad(p>2).
$$
Bars denote sample averages. Thus $V_W$ is the sum of unnormalized
within-class covariances. For $2\le y<z\le p_*$,
$$
 \sum_{y<p\le z}\Delta_p=A_{W(y)}-A_{W(z)},\qquad
 \boxed{\sum_{y<p\le p_*}\Delta_p=A_{W(y)}-C.}              \tag{1}
$$
The second equality uses $V_{W_*}=0$. The tail has the opposite
sign to the covariance at its starting point.

## 2. Two predictions for the baseline

Put $\rho(p)=(p-1)/(p-2)$ for odd primes,
$\mathfrak S_W=2\prod_{2<p\mid W}(1-(p-1)^{-2})$ and
$$
 w_W(b)=\prod_{\substack{p\mid (b,W)\\p>2}}\rho(p),\qquad
 H_W=\frac1X\sum_{b\ {\rm odd}}G(b)w_W(b),\qquad
 B_W=N_f\mathfrak S_W H_W .
$$
The sums over $b$ are on the indicated domain. This prediction uses
the number of trials and the whole population of partners separately.
In particular no joint gap-two count occurs in it.

For a second comparison keep the actual counts in each gcd class.
For $g\mid W$ put $S_g=\{0\le b<X:(b,W)=g\}$,
$F_g=\sum_{b\in S_g}F(b)$ and $G_g=\sum_{b\in S_g}G(b)$. Define
$$
 Q_W=\frac W X\sum_{g\mid W}\frac{F_gG_g}{\varphi(W/g)} .
$$
The size used for this average is $X\varphi(W/g)/W$. Replacing
it by the actual size on each nonempty group costs $X^{o(1)}$
in total. Indeed inclusion-exclusion gives an error at most
$2^{\omega(W)}$ in each size. The ratio of actual to expected size
is at most $(1+W/X)W/\varphi(W)$ since $|S_g|\le X/g+1$.
Multiply the size error by this ratio using $0\le F,G\le1$,
then sum over $2^{\omega(W)}=X^{o(1)}$ divisors.

**Baseline estimates.** Fix $0<\varepsilon<1/20$. For every fixed
$J>0$ the following estimates hold uniformly in the stated ranges,
with constants allowed to depend on $A,\varepsilon,J$,
$$
 \begin{aligned}
 A_W&= B_W+O_J(XL^{-J}) &&(W\le X^{13/15-\varepsilon}),\\
 Q_W&= B_W+O_J(XL^{-J}) &&(W\le W_*).
 \end{aligned}                                              \tag{2}
$$
Sections 4–5 prove (2). The error for a sum of any number of steps
inside either range costs just the two endpoint errors by (1).

### 2.1 Summation and the size of the known steps

Let $U_p=X^{-1}\sum_{p\mid b,\ b\ {\rm odd}}G(b)w_{W_{p-}}(b)$.
Then $H_{W_p}=H_{W_{p-}}+U_p/(p-2)$ exactly. The baseline change is
$$
 b_p:=B_{W_{p-}}-B_{W_p}
  =\frac{N_f\mathfrak S_{W_{p-}}}{(p-1)^2}
       \big(H_{W_{p-}}-pU_p\big).                            \tag{3}
$$
Here $U_p$ counts every partner divisible by $p$, including $b=p$
in the prime test. The negative term is required even in the
finite whole-sample model.

Uniformly up to $p_*$,
$$
 H_W=\frac{\gamma}{L}+O(L^{-2}),\qquad
 pU_p\ll\frac{\log(2p)}{L^2}.                               \tag{4}
$$
For the prime test use the prime number theorem, as only primes
dividing $W$ have an extra weight. For the other two tests, smaller
and larger blocks of the same base are excluded. Larger blocks
that are higher powers cost $O(X^{3/4}L^{O(1)})$ in the unnormalized
sum by counting possible powers above each smaller block. Discard
$b<\sqrt X$ at negligible cost. A prime larger block exceeds $X^{1/4}$
and so is coprime to $W_*$. Sum over that prime by the prime
number theorem as in [the size calculation](SHORT_SHIFTS.md#5-evaluating-the-models).
The resulting size function is $2\log2+O(1/\log b)$ uniformly.
Indeed the unweighted prime-block integral is
$2\int_0^{1/2}dx/(1-x)$, with error $O(1/\log b)$ by partial
summation using $\sum_{p\le t}\log p/p=\log t+O(1)$.
Extra multipliers and higher powers cost $O(1/\log b)$ by
convergence of the corresponding prime sums. Restricting to
$p\mid b$ forces the smaller block to be $p^j$. The prime upper
bound for the larger block gives
$U_p\ll L^{-2}\sum_{j\ge1}j\log p/p^j$ plus negligible errors.
This proves (4).

It follows that $b_p$ is eventually positive uniformly up to the
endpoint. In the first range of (2) the actual increment
$\Delta_p=b_p+O_J(XL^{-J})$ is also eventually positive. Beyond
that range this conclusion still holds for $Q_{W_{p-}}-Q_{W_p}$.

For fixed $0<a<b<13/15$ choose $\varepsilon$ sufficiently small.
Using (1)–(4) and the prime number theorem gives
$$
 \boxed{\frac1Z\sum_{aL<p\le bL}\Delta_p
      \sim\frac{\gamma}{L\log L}\left(\frac1a-\frac1b\right).} \tag{5}
$$
Indeed $W(bL)=X^{b+o(1)}$, $\mathfrak S_{W_{p-}}/\mathfrak S\to1$
uniformly here, and $\sum_{p>t}(p-1)^{-2}\sim1/(t\log t)$.
From the first modulus through $aL$ the normalized sum tends to
$\gamma(2/\mathfrak S-1)$. For the gcd comparison the analogue
of (5) holds through $p_*$ with $b=1$ since $p_*\sim L$.

## 3. What the endpoint still requires

For $0<a<13/15$ the remaining number of primes is
$(1-a+o(1))L/\log L$. The modeled tail has a known small size.
The actual tail has the exact decomposition, up to arbitrary
log accuracy,
$$
 \sum_{aL<p\le p_*}\Delta_p
   = \underbrace{B_{W(aL)}-B_{W_*}}_{\displaystyle
          \sim Z\gamma(1/a-1)/(L\log L)}
      + Q_{W_*}-C + O_J(XL^{-J}).                          \tag{6}
$$
This follows by inserting both estimates of (2) into (1).
The conjectured limit $C/Z\to\gamma$ is equivalent to each
of the two conditions
$$
 \sum_{aL<p\le p_*}\Delta_p=o(Z),\qquad C-Q_{W_*}=o(Z).
$$
The second is a covariance test within **gcd classes of the final
primorial**, by the size comparison in Section 2. It retains all
prime divisibility information through $p_*\sim L$. Exact residue
classes there are already singletons.

Thus the known positive increments determine differences between
covariances. The absolute level still depends on the tail. A discrepancy on the scale $Z$ would require
an exceptional step of size at least a constant times
$Z\log L/L$ along a subsequence, by the triangle inequality and
the number of remaining steps. That is larger by order $L\log L$
than the individual modeled steps near the endpoint. A uniform
$o(Z\log L/L)$ bound on those actual steps would suffice. Section 6
gives a more selective target.

## 4. A character expansion for the shifted residue counts

Write $h=2\eta u$ with $(u,W)=1$. Work with the dimensionless sum
$$
 T_W(h)=\frac W{X^2}\sum_{c,b:\ b\equiv c+h\bmod W} f(c)G(b)
 \qquad(0\le c,b<X).
$$
For $W\le X^{13/15-\varepsilon}$ we have
$A_W=XT_W(2\eta)+O(W)$. Each residue has $X/W+O(1)$ members,
so changing its denominator to $X/W$ costs $O(1)$ per residue.
At $W_*$ we will instead use the exact factor $X^2/W_*$ to
recover a count from $T_{W_*}$.

In this section and the next, errors $O_J(L^{-J})$ are in the
dimensionless sums. One can discard $c,b<X/L^F$ for large fixed
$F$, as well as either test on any set of $O(X/L^F)$ integers.
Each affected integer has at most $1+X/W$ matches and $W/X\ll L$.
The same is true for $B_W/X,Q_W/X$ with losses of log powers by
the size bounds above. For $B_W$ use $w_W\le L^{O(1)}$.
By [the trial reduction](DETERMINANT.md#1-trial-convention-and-normalization)
the retained $c$ are products of two primes above $X^{0.43}$.
We may discard higher powers as the larger block of $b$. Thus
$(c,W)=1$, while $g=(b,W)$ is 1 or a single odd prime dividing
$W$, since the large prime block exceeds every prime dividing $W$.
All the sums below can first be taken with just these restrictions.

For each such $g$ put $q=W/g$ and use characters $\chi\bmod W$,
$\psi\bmod q$, extended by zero off the units. Define
$$
 a_\chi=X^{-1}\sum_c f(c)\overline{\chi(c)},\qquad
 b_{g,\psi}=X^{-1}\sum_{(b,W)=g}G(b)\overline{\psi(b/g)}.
$$
Write $d,e$ for their primitive conductors. Let $\psi^\uparrow$
be the lift to the units modulo $W$ and put
$t=\operatorname{cond}(\chi\psi^\uparrow)$. Orthogonality gives
$$
 \begin{aligned}
 T_W(h)&=\sum_g\sum_{\chi,\psi} a_\chi b_{g,\psi}
                                  K_g(h;\chi,\psi),\\
 K_g(h;\chi,\psi)
 &=\frac W{\varphi(W)\varphi(q)}
   \sum_{\substack{r\bmod W\\g\mid r+h}}
       \chi(r)\psi((r+h)/g).                               \tag{7}
 \end{aligned}
$$
In the second line the quotient is taken modulo $q$. Multiplication
of $r$ by $u$ gives
$K_g(2\eta u;\chi,\psi)=(\chi\psi^\uparrow)(u)K_g(2\eta;\chi,\psi)$.

**The two principal contributions.** For $h=2\eta$, keeping just
the principal $\psi$ and all $\chi$ gives $Q_W/X$, up to the
discarded terms. Indeed each trial retains the actual gcd of its
partner and sees the mean of $G$ on the $\varphi(q)$ allowed residues.
Keeping both characters principal gives $B_W/X$ for every allowed
$h$. At an odd prime $l\mid q$, the local factor is
$l(l-2)/(l-1)^2$ from excluding $0,-h$. At $l=g>1$, $r=-h$ is
forced and the factor is $l/(l-1)$, a multiplier $\rho(l)$ relative
to the preceding one. The factor at 2 is 2. Hence the coefficient
at the two principal characters is $\mathfrak S_W w_W(b)$ on
the group indexed by $g$.

**Norm bounds.** Both coefficient vectors have Euclidean norm
$O(L^{O(1)})$ by orthogonality and the bound $1+X/W$ on the number
of integers per residue. For example,
$$
 \sum_\chi |a_\chi|^2
  \le \frac{\varphi(W)}{X^2}(1+X/W)\sum_c |f(c)|^2 .
$$
For each $g$ the matrix in (7) has operator norm at most
$W/\sqrt{\varphi(W)\varphi(q)}\ll L^{O(1)}$. Indeed in residue
coordinates the map $r\mapsto(r+h)/g$ is a partial permutation
between unit sets. The scaling is from the two normalized character
tables. Here $g\ll L$. These bounds apply to any rectangular
restriction of the matrix. They allow replacement of the original
sequences by approximations with arbitrarily small log-power errors
in mean square.

**Individual matrix entries.** Write $m=[d,e]$ for the least common
multiple. Uniformly,
$$
 |K_g(h;\chi,\psi)|\ll L^{O(1)}\frac{\sqrt t}{m}
                   \le L^{O(1)}m^{-1/2}.                    \tag{8}
$$
To verify this, use the Chinese remainder theorem. At $l\mid q$
odd the sum is a Jacobi sum up to unit phases. Its magnitude is
$l-2$ for two principal local characters, 1 for exactly one
nonprincipal or for nonprincipal inverses, and $\sqrt l$ for two
nonprincipal characters with nonprincipal product. The first
two cases follow by counting and orthogonality. For inverses use
the substitution $r/(r+h)$. In the last case multiply the two Gauss
sums and group by the sum of their arguments to obtain the Jacobi
sum times the Gauss sum of the product. Each nonprincipal Gauss
sum has magnitude $\sqrt l$ by orthogonality. After the factor
$l/(l-1)^2$ this gives (8) since
$\prod_{l\mid W}(1-1/l)^{-2}\ll L^{O(1)}$. The prime $g>1$
has only one summand and can cost at most an extra factor
$O(g)$, also a log power. At 2 all characters are principal.

There are at most $de$ entries with conductors $d,e$. Their
Frobenius norm (square root of the sum of squared entries) is thus
$$
 \ll L^{O(1)}\sqrt{\frac{(d,e)}{[d,e]}} .                    \tag{9}
$$
With $t$ also prescribed, there are at most $\min(d,e)t$ entries,
since one character and the product determine the other. The
corresponding bound is
$$
 \ll L^{O(1)}\frac{t\sqrt{\min(d,e)}}{[d,e]}.                \tag{10}
$$
There are only $X^{o(1)}$ choices of $d,e,t$ dividing $W$. Therefore
any fixed power saving in (9) or (10) survives summation, by
Cauchy–Schwarz and the vector norm bounds.

## 5. Removing the smaller conductors

Here is the analytic input for (2) and the endpoint reduction. For
each fixed $0<\delta<1/20$, the contribution in (7) from
$$
 \min(d,e)\le X^{13/15-\delta},\qquad \max(d,e)>1
                                                               \tag{11}
$$
is $O_J(L^{-J})$ for arbitrary $J$, uniformly through $W_*$.
The second condition just omits the principal pair.

Indeed if the larger conductor exceeds $X^{13/15-\delta/2}$,
(9) saves $X^{-\delta/4}$ up to log powers. It remains to estimate
a rectangle where both conductors are at most
$D_0=X^{13/15-\xi}$, with $\xi=\delta/2$, omitting the principal
pair. To restrict to (11) one may split this rectangle into two
disjoint rectangles by which of $d,e$ is below the smaller cutoff.
All bounds below permit such restrictions.

### 5.1 Smooth prime sums

We record the approximations needed to use zero density without
assuming a zero-free region for large real characters. Fix
$\kappa=\xi/10$ and $v=\xi/10000$. Up to errors as small as
desired in the vector norms, the coefficients come from sums over
one or two prime variables with the following properties.

* For $f$ use the geometric rectangles in
  [the trial estimate](SHORT_SHIFTS.md#31-reduction-to-two-dirichlet-polynomials).
  Both prime factors exceed $X^{0.43}$ on the retained range.
* For $G$ a prime, use one variable. For the block tests with smaller
  block $r<X^\kappa$, hold $r$ fixed and sum over the prime $s>r$.
  The gcd condition is $(r,W)=g$ and the character on $r/g$ is a
  scalar of modulus one. The total relative coefficients of these
  sums cost only log powers, since the length is at most $X/r$ and
  $\sum_{r<X^\kappa}1/r\ll L$.
* For $r\ge X^\kappa$, discard higher powers $r$ in the full test
  at cost $O(X^{1-\kappa/2}L^{O(1)})$ integers by summing $X/r$
  over those powers. Both factors are now large primes, so $g=1$.
  Split their region into rectangles, with the factor order $r<s$.

For detail, in the last case use mesh ratio $1+L^{-K}$ in both
variables. Strips at product endpoints or the diagonal cost
$O(XL^{1-K}+X^{1-c_\kappa}L^{O(1)})$ integer pairs for some
$c_\kappa>0$, by fixing one variable and counting the allowed
range of the other to within one. There are only log powers of
rectangles. The score can be frozen at a corner with error
$O(L^{-K})$. For fixed small $r$ the interval for $s$ can equally
be split this way. Smooth each interval endpoint over a relative
width $L^{-K'}$, taking $K'$ sufficiently large after $K$.
For prime variables use $\Lambda(n)/\log n$ times the smooth
cutoff, where $\Lambda$ is the von Mangoldt function. The extra
prime powers in a variable of scale $M$ have density
$O(M^{-1/2}L)$. In these constructions a product of two prime
powers has $O(L)$ representations, and a single prime power has
bounded multiplicity as a single variable. Thus all these boundary,
smoothing and prime-power errors can be made $O(XL^{-D})$ in
squared sequence norm for any prescribed $D$. This is done before
the character estimates using the norm bounds in Section 4.
One may use the same approximants if the character is imprimitive,
since all large primes exceed $p_*$. Dropping prime powers of
bases dividing $W$ costs the same negligible sequence error.

Consequently, after normalization by $X$, we have combinations
with total coefficient mass $L^{O(1)}$ of products of one or two
normalized sums
$$
 P_M(\chi)=M^{-1}\sum_n \Lambda(n) w_M(n)\overline{\chi(n)},
$$
where $\chi$ denotes the actual character on the relevant unit group.
Here $w_M$ includes $1/\log n$, has support in $[M/2,3M]$ and
fixed-order logarithmic derivatives bounded by log powers. The
character automatically omits nonunits. The scales satisfy
$M\gg X^\kappa$ and the
product of the scales in any term is at least
$X^{1-\kappa}L^{-O(1)}$. For a single large variable with a fixed
small block the latter bound uses $b\ge X/L^F$.

### 5.2 Two complementary density bounds

For precision in passing to primitive characters, use the actual
characters on the smoothed sums over units. Reinstating the missing
prime powers for the explicit formula costs $O(L^{O(1)}/M)$ per
normalized sum, since the omitted bases divide $W$. This is absorbed
by the bound $L^{O(1)} M^{s_\chi-1}$ below with $s_\chi\ge1/2$.

For a nonprincipal character with primitive zeros $\beta+i\tau$
define
$$
 \begin{aligned}
 E_\chi&=\sum_{\beta\ge0.99}(1+|\tau|)^{-3},\\
 s_\chi&=\max\big(\{1/2\}\cup
     \{\beta:\beta<0.99,\ |\tau|\le X^v\}\big).
 \end{aligned}
$$
The smooth explicit formula yields
$$
 |P_M(\chi)|\ll L^{O(1)}
       \big(E_\chi+X^v M^{s_\chi-1}\big).                   \tag{12}
$$
Indeed shift the Mellin integral of $-L'/L$ for the primitive
character from 2 to $-1/2$. There is no pole at one. In the strip
the transform of $w_M$ is
$\ll_j M^{\Re s} L^{O_j(1)}(1+|\Im s|)^{-j}$. The shifted line
and a possible trivial zero at zero cost $O(L^{O(1)}/M)$ after
normalization by the functional equation. The unit-interval
zero count is $O(\log(2W(2+|\tau|)))$ by the Dirichlet zero-counting
formula. Thus zeros below the real-part cutoff and beyond $X^v$
are negligible for sufficiently large fixed $j$, the others
below the cutoff cost the second term, and the remaining zeros
cost the first. The same contour details as in
[the short-shift argument](SHORT_SHIFTS.md#33-the-remaining-heights)
apply with no height translation.

The same character occurs on both large variables in a product.
Multiplying (12), using $E_\chi\ll L^{O(1)}$ and the trivial
bounds on the prime sums, bounds each nonprincipal coefficient
in either vector by
$$
 L^{O(1)}\big(E_\chi+
        X^{2v-(1-\kappa)(1-s_\chi)}\big).                   \tag{13}
$$
For a mixed term with one $E_\chi$, one may cap each bound
at the trivial bound before multiplying. The log powers here
depend on the requested mesh accuracy, independently of any
subsequent cutoff on the conductor.

**The second term has power-saving squared norm.** For each
divisor $d\mid W$ with $d\le D_0$, use
[Chen, Gupta and Li, Theorem 1.2, version 2](https://arxiv.org/pdf/2507.08296v2#page=3)
at modulus $d$ and height $2X^v$. All prime factors of $d$ are
at most $p_*\ll L$, so the smooth-modulus clause applies.
A primitive character has only one lift to the specified modulus.
Summing over the $X^{o(1)}$ eligible divisors gives, for fixed
$1/2<s<0.99$,
$$
 \#\{\chi:s_\chi\ge s,\ \operatorname{cond}\chi\le D_0\}
 \ll X^{(2-(30/13)(\xi-v))(1-s)+o(1)} .                     \tag{14}
$$
At $s=1/2$ the same bound follows by counting characters.
Partition $[1/2,0.99)$ into a fixed grid of mesh at most $v$.
For an interval starting at $s$, the exponent after multiplying
(14) by the squared second term of (13) is at most
$$
 6v-\big((30/13)(\xi-v)-2\kappa\big)(1-s)+o(1)<0 .
$$
This is where $13/15$ enters. The argument never asks the $o(1)$
in (14) to compete with a real part tending to one.

**The first term has small total mass by conductor.** For
$2\le D\le 2X$,
$$
 \sum_{\operatorname{cond}\chi\le D} E_\chi
       \ll L^{O(1)}D^{0.06},                                \tag{15}
$$
over nonprincipal characters of the specified modulus. Use
[Montgomery's density theorem, stated in Inoue, Lemma 1](https://www.numdam.org/item/10.5802/jtnb.1162.pdf#page=11)
over all primitive characters of conductor at most $D$. At
$\sigma=0.99$ it bounds the number of zeros up to height $T\ge2$
by $\ll (D^2T)^{3(1-\sigma)/(2-\sigma)}\log^{13}(DT)$.
The exponent is below $0.03$, so dyadic summation with the
weight $(1+|\tau|)^{-3}$ gives (15). This includes any exceptional
real zero.

### 5.3 Completing the character estimate

For conductors $\le L^K$ other than the principal character, first
apply Siegel–Walfisz to a large variable in each product. Partial
summation costs log powers. All these coefficients together have
arbitrary log saving for every fixed $K$, since the number of
primitive characters is at most $O(L^{2K})$. The corresponding
rows and columns are negligible by the operator bound.

For the other nonprincipal characters split each coefficient
pointwise into a piece bounded by the first term of (13) and a
remainder bounded by the second, retaining the common log factor.
For example cap its modulus at the first bound, keeping its phase.
Each piece is bounded by the original modulus. The remainders
are negligible by (14) and the operator bound. Keep the principal
coefficients separately, of size $O(L^{O(1)})$.

Group what remains by $D<\max(d,e)\le2D$, $D\ge L^K$.
By (8) and (15), the absolute sum in such a group is
$\ll L^{O(1)}D^{-1/2+0.12}$. Choose $K$ sufficiently large and
sum dyadically. For the order of choices, first fix the sequence
approximation to absorb the norm losses, then take the cutoff $K$
in this last argument, then request the Siegel–Walfisz saving.
Only log powers of $g$ are summed. This proves (11).

For $W\le X^{13/15-\varepsilon}$ every pair except the two
principal characters is covered by (11). At any $W\le W_*$
the terms with principal $\psi$ and nonprincipal $\chi$ are
also covered. Using the principal contributions in Section 4
and the conversion from $T_W$ proves both statements in (2).

## 6. Which character pairs can carry an endpoint discrepancy?

Set $W=W_*$. Fix $0<\varepsilon<1/20$, and keep only the pairs
in (7) satisfying all three restrictions
$$
 \boxed{\quad
 \min(d,e)>X^{13/15-\varepsilon},\qquad
 \frac{[d,e]}{\gcd(d,e)}\le X^\varepsilon,\qquad
 t>X^{13/30-\varepsilon}.\quad}                              \tag{16}
$$
Call this set of pairs $\mathcal H_g$. Since the conductors are
squarefree, the middle quotient is the product of primes dividing
exactly one conductor. For the last condition recall that $t$ is
the conductor of the **product character**, which can be much
smaller than the least common multiple.

To see the effect of this restriction, take $\ell$ prime in
$(X^{1/3},2X^{1/3}]$. These primes are units modulo $W_*$ for
large $X$. Write
$$
 \begin{aligned}
 \mathcal D={X^2\over W_*}\sum_g\sum_{(\chi,\psi)\in\mathcal H_g}
      a_\chi b_{g,\psi}K_g(2\eta;\chi,\psi)
       \left(1-\mathbb E_\ell(\chi\psi^\uparrow)(\ell)\right).
 \end{aligned}                                              \tag{17}
$$
Use the original coefficients in Section 4 with $g=1$ or a
single odd prime divisor of $W_*$. Then
$$
 C-\mathbb E_\ell C_{2\ell}(G)=\mathcal D+O_J(XL^{-J}).      \tag{18}
$$

Indeed $X^2T_{W_*}(2\eta)/W_*$ is the exact count $C$.
The wraparound alternative at the two ends of the interval cannot
occur for a trial since its original partner lies inside $[0,X)$.
For $2\eta\ell$, allowing partners outside the interval and
removing modular wraparound costs $O(\ell)$, negligible here.
This explains the use of $X^2/W_*$ in (17). Substituting $X$ for
that factor when $W_*>X$ could change the main term.

Subtract the two expansions (7). The principal pair cancels
exactly. Use (11) on the smaller conductors for each shift.
Violations of the middle condition of (16) cost a power saving
by (9). With both conductors large, (10) is
$\ll L^{O(1)}t/\sqrt{\max(d,e)}$, so violations of the last
condition cost at most $L^{O(1)}X^{-\varepsilon/2}$ per triple.
The subpower number of triples is harmless. This proves (18)
using the scaling identity after (7).

The [mean over prime shifts](SHORT_SHIFTS.md#1-count-hits-at-a-fixed-partner)
gives $\mathbb E_\ell C_{2\ell}(G)/Z\to\gamma$. Together with
(6) this locates the remaining error,
$$
 \frac{C-Q_{W_*}}Z=\frac{\mathcal D}Z+o(1),\qquad
 \frac1Z\sum_{aL<p\le p_*}\Delta_p=-\frac{\mathcal D}Z+o(1).
$$
Only leading-order equivalence is asserted in this last display.
The global and short-shift finite models need not agree to arbitrary
log accuracy. The proof of (2) and the tail criterion (6) themselves
do not need the prime-shift estimate.

In particular it is **insufficient to sum just the local factors**
or control characters lifted from small divisors of $W_*$. The
remaining task is a signed sum of high-conductor terms with a
specific Jacobi phase and two multiplicative coefficients. Bound
(9) becomes ineffective when $d=e$, even if both are close to
$W_*$. The [equal-conductor calculation](EQUAL_CONDUCTOR.md)
inverts the projection for $d=e$. It distinguishes the first
singleton endpoint from the next primorial and identifies a
single triple of conductors under a finer localization.

## 7. Numerical chain

[The table](checks/accumulation.csv) covers $P=1009,3163,9973$,
both orientations and $\alpha=0.90,0.99$. All counts are divided
by $Z=\mathfrak S R$, with primes through $10^6$ for the numerical
product in $\mathfrak S$. The computation tests the exact finite
identities. The limiting error bounds do not give numerical
tolerances at these sizes.

For $P=9973,\alpha=0.99$ the four-prime steps are as follows.
The model is (3), different for CP and PC only through $N_f/R$.

| added prime | $W_p$ | $\log W_p/L$ | CP step | CP model | PC step | PC model |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 6 | .097 | .39579 | .38874 | .38170 | .38873 |
| 5 | 30 | .185 | .07100 | .07117 | .06705 | .07116 |
| 7 | 210 | .290 | .02780 | .02863 | .03065 | .02863 |
| 11 | 2310 | .421 | .01007 | .00939 | .00714 | .00939 |
| 13 | 30030 | .560 | .00617 | .00629 | .00402 | .00629 |
| 17 | 510510 | .714 | .00462 | .00335 | .00408 | .00335 |
| 19 | 9699690 | .874 | .00280 | .00258 | .00409 | .00258 |
| 23 | 223092870 | 1.044 | −.00073 | .00166 | .00397 | .00166 |

At the step ending at 17 the CP tail is $0.00207$ and the PC tail
is $0.00806$. The last CP increment is negative. Extrapolating
positivity to the end of every finite chain would already fail here.

The difference between the two baselines matters at finite size.
At $W_*$ the empirical residue baseline equals $C$ exactly.

| side | $W$ | empirical $A_W/Z$ | gcd $Q_W/Z$ | local $B_W/Z$ |
| --- | ---: | ---: | ---: | ---: |
| CP | 30030 | 1.24882 | 1.24883 | 1.25543 |
| CP | 510510 | 1.24420 | 1.24504 | 1.25208 |
| CP | 9699690 | 1.24140 | 1.24240 | 1.24950 |
| CP | 223092870 | 1.24213 | 1.24097 | 1.24784 |
| PC | 30030 | 1.26904 | 1.26867 | 1.25540 |
| PC | 510510 | 1.26496 | 1.26409 | 1.25205 |
| PC | 9699690 | 1.26087 | 1.26265 | 1.24946 |
| PC | 223092870 | 1.25690 | 1.26077 | 1.24780 |

At the endpoint the normalized differences $C-Q_{W_*}$ are about
$+0.00116$ and $-0.00387$. In this sample, retaining the observed
gcd counts absorbs much of the difference from the local prediction.
These two observations cannot decide the asymptotic size or sign
of the remaining sum.

### Reproduction and scope

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/accumulation.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The script](checks/accumulation.py) prints the CSV to standard
output. For each of `M`, `D` and `E`, the suffixes `2`, `base`,
`gcd` and `model` give $C,A_W,Q_W,B_W$ on the common scale.
`step` and `pred_step` give the changes from the preceding row,
set to zero at 2. `tail` is $A_W-C$. `diag` is the part of $A_W$
pairing each trial with itself, and `self_weight` is the average
reciprocal size of its residue class. In singleton classes this
weight is exactly one and the diagonal equals the whole count.
[Direct tests](checks/test_accumulation.py) enumerate cells including
partial and singleton cases, compare gcd sums against explicit
residue counts, check the local recurrence and sum each saved tail.
They also construct all characters modulo 30 and 210 to verify (7),
both principal contributions and the change of phase for both signs.

[MixedAccumulation.lean](BitstringSieve/MixedAccumulation.lean)
proves telescoping, the two-endpoint error bound, summation of the
modeled increments given the recurrences, the singleton endpoint
and the limit equivalence given a baseline limit. It also checks
the finite correction for assigned group sizes and the norm bound
for a block of character pairs given an entry bound. The analytic
estimates, including the conductor restrictions, are outside Lean.
