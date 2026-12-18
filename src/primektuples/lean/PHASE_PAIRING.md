# Pairing the two Gauss phases

The weighted sum in
[the conductor calculation (20)](CONDUCTOR_BANDS.md#7-a-centered-correlation-for-the-unresolved-sum)
has more structure than its two factors considered separately.
The phase from the two completions cancels its own inverse
**exactly**. This returns a positive mean square of incomplete
inverse sums. We can bound that square without any exceptional
set of twists.

At $Y=Z$, $x=.206$ and $f=.213$, the exponent missing from
the product-residue estimate in the previous note was $.2192$
in the square. The results here reduce it to

* $.0132$ for arbitrary separated bounded frequency coefficients,
* **$.0062$** for the additive frequency weights arising from
  Fourier separation of the smooth congruence error.

The comparison is with the earlier bound on the weighted square.
The first estimate recovers the strength of the old repeated
term for this stronger mean-square question. The second gains
an additional $X^{.007}$ in the square at this corner.

**The requested estimate is still open.** Sections 5 and 6
remove additional contributions unconditionally and identify
the part of the mean square that still needs a saving.

## 1. Statement

Keep the parameters of
[the separated sum (1)](CONDUCTOR_BANDS.md#1-statement),
$$
 P=X^x,\quad E=X^\eta,\quad Y=PE,\quad
 Z=X^z,\quad z=x+\delta+\rho,\quad F=X^f,\quad H=4h .
$$
Here $.205\le x\le.206$, $.3939\le\eta,\delta\le.402$,
$0\le\rho\le.000001$, $0\le f\le.215$, and $H$ is a
positive integer of size $X^{o(1)}$. We use the representation
$m=pu$ with separate coefficients on $p\asymp P$ and
$u\asymp E$. The frequency is $k\asymp F$, $k>0$.
All the input coefficients are bounded by $X^{o(1)}$.
Write $\mathcal C$ for the **signed expression inside
the absolute value** in (20), with the permitted exclusions
$|E_I|\le X^{\eta-.0133}$.

We prove
$$
     |\mathcal C|\ll \frac{X^{o(1)}}{ZPF}.                \tag{1}
$$
Under the additional assumption
$$
       C_k=\mathrm e(\theta k)\,w(k/F),\qquad
       \|w\|_\infty+\operatorname{Var}(w)\le X^{o(1)}
                                                               \tag{2}
$$
on the frequency interval, for arbitrary real $\theta$, we
obtain
$$
     \boxed{\displaystyle
     |\mathcal C|\ll \frac{X^{o(1)}}{ZPF}
            \left(X^{-.0133}+\min(1,P/F)\right).}        \tag{3}
$$
As usual $\mathrm e(t)=\exp(2\pi i t)$. The same estimates
hold for superpositions of (2) with subpower total absolute
weight, by the triangle inequality for the square root of the
positive mean square below. In the
[separation of the actual error](THREE_PRIME_INDICES.md#2-reciprocity-and-separation)
the small periodic phase is linear in $k$ after fixing the
residues, and the Fourier character in $k/F$ is also linear.
These give (2) term by term, including sharp dyadic endpoints.

The requested right hand side is $X^{-.0132+o(1)}/(ZPF)$.
Thus (3) leaves a gap $(x+.0132-f)_+$ in the high range
$f\ge x$ and $.0132$ below that range.

## 2. Undoing the phases inside the correlation

Use $I=(q,c,b)$, $q=cd$, $c<X^{.0133}$, $b\mid c$,
$(b,d)=1$, and the functions $G_d,W_I$ of
[the previous Section 7](CONDUCTOR_BANDS.md#7-a-centered-correlation-for-the-unresolved-sum).
All norms on units below use counting measure unless normalized
explicitly. Set
$$
                 T_I=\sum_{\lambda\in U_d}G_d(\lambda)W_I(\lambda).
$$
Two elementary identities suffice to relate the question
to this sum. First, the map $(t,\lambda)\mapsto(t\lambda,\lambda)$
is a bijection of $U_d^2$. The full uncentered shift sum
at index $I$ is therefore $|T_I|^2$. Second, for fixed
$t$ the sum of $|W_I(t\lambda)W_I(\lambda)|$ is at most
$\|W_I\|_2^2$. Using the
[kernel bound (13)](CONDUCTOR_BANDS.md#5-size-of-the-completed-kernel)
and estimates (18) and (19) there gives
$$
   \mathcal C=\sum_I|T_I|^2+
       O\left(\frac{X^{-.0133+o(1)}}{ZPF}\right).         \tag{4}
$$
This accounts both for the centering and for the excluded
shifts, since $(1+X^{\eta-.0133})/(ZYF)\ll X^{-.0133}/(ZPF)$.
In particular no choice of the allowed exclusions will by
itself settle the question if the positive square is too large.

To see exactly what remains in $T_I$, put
$n_d=\varphi(d)$, $l=c/b$, $g=(H,l)$, $H_0=H/g$,
$k=(l/g)k_0$, and define
$$
 \begin{aligned}
 L_I&=\frac{B_q\mu(b)n_d\,l}{YZF\varphi(q)},\\
 R_I(\chi)&= L_I
   \sum_{\substack{m\asymp Y\\(m,q)=1}} A_m
    \sum_{(l/g)k_0\asymp F} C_{(l/g)k_0}
           \chi(H_0k_0\overline{bm}) .
 \end{aligned}
$$
Here $A_m$ sums the representations $m=pu$ and $B_q$ is the
original modulus coefficient. For a primitive character $\chi$
write $v_\chi=\tau_d(\bar\chi)^2/d$ and
$a_\chi=\tau_d(\bar\chi)/n_d$. The two expansions from
[the definition of the product terms](CONDUCTOR_BANDS.md#4-a-product-residue-across-frequency-bands)
are
$$
 G_d(\lambda)=\sum_{\chi}^{*} v_\chi a_\chi\chi(\lambda),
 \qquad
 W_I(\lambda)=\frac1{n_d}\sum_\chi^*
           \overline{v_\chi}R_I(\chi)\bar\chi(\lambda).
$$
The second formula follows by taking the Fourier coefficient
of a singleton before applying $V_d^{-1}$. Pair **without**
conjugating $W_I$. Orthogonality sets the two characters
equal and $v_\chi\overline{v_\chi}=1$, giving
$$
                 T_I=\sum_\chi^* a_\chi R_I(\chi).        \tag{5}
$$
Only the original single Gauss sum remains. Expecting a
further gain just from the two opposite phases would count
the same oscillation twice.

## 3. A second projection and the squared normalization

We use the
[unit lift identity (6)](CONDUCTOR_BANDS.md#2-lowering-the-modulus-exactly)
once more, now to expand the **primitive** part in (5).
Write $d=a n$ and use the exact-conductor projector
$\sum_{a\mid d}\mu(a)P_{d/a}$ on the additive character
of frequency $H_0 k_0$ evaluated at $\overline{bm}$.
This works also when the frequency is a nonunit, in which
case the primitive part vanishes. The lift introduces
$s\mid a$ with $(s,n)=1$. Set
$$
 l'=a/s,\quad g'=(H_0,l'),\quad H_1=H_0/g',\quad
 k_0=(l'/g')k_1,\qquad D=ca,\quad B=bs .
$$
From now on $D,B$ are the combined divisors, distinct from
the scales in earlier notes. Then
$$
 q=Dn,\quad B\mid D,\quad (B,n)=1,\quad
 k=\frac{D}{Bgg'}k_1,\qquad
 F_1=\frac{Bgg'}{D}F,\quad N=Z/D.                       \tag{6}
$$
The two lifting coefficients combined, before division
by $YZF$, are exactly
$B_q\mu(b)\mu(a)\mu(s)\varphi(n)ll'/\varphi(q)$.
Their magnitude is at most $X^{o(1)}/B$.
For fixed $c,b,a,s$ the sum left at $n\asymp N$ is
$$
 U_n=\sum_{\substack{p\asymp P,\ u\asymp E\\(pu,Dn)=1}}
      \alpha_p\beta_u \sum_{k_1\asymp F_1}
      C_{D k_1/(Bgg')}\,
      \mathrm e\left(H_1 k_1\frac{\overline{Bpu}}n\right).
                                                               \tag{7}
$$
The intervals are the inherited ones. Empty intervals
are omitted. The coefficient from $\varphi(n)/\varphi(q)$,
the condition $(b,d)=1$ and any further restrictions on
$q$ stay outside (7).

There are $X^{o(1)}$ summands at a given $I$. Bound their
square by the sum of squares times this multiplicity.
For a dyadic range of $D$ there are $O(D X^{o(1)})$ choices
of $c,b,a,s$ in total, since $ca=D$. Hence a uniform bound
$$
           \frac1N\sum_{\substack{n\asymp N\\(n,B)=1}}
                \frac{|U_n|^2}{(Y F_1)^2}\ll X^{o(1)} V
$$
contributes at most
$$
      X^{o(1)}\frac{DN(Y F_1)^2}{(B Y Z F)^2}V
                 \ll \frac{X^{o(1)}}{ZD^2}V              \tag{8}
$$
to the positive square. This formula applies on dyadic
pieces of $D,B$ using the worst bound there. The trivial
$V\ll X^{o(1)}$ suffices for $D\ge X^{.23}$, since
$x+f+.0132<.46$. We now take $D<X^{.23}$.

## 4. Keep the multiplier in the spectral level

For each $n$ apply Cauchy–Schwarz in $u$ only, and enlarge
the resulting nonnegative sums smoothly in $u,n$. This bounds
$V$ by the mean square in
[the joint factor calculation (4)](JOINT_FACTORS.md#2-coprimality-before-the-square)
with $p,k_1$ inside the square, except that $B$ multiplies the
inverse index. Keep $(n,B)=1$ in the smooth sum. The
restriction $(p,D)=1$ is in the inner weight and the condition
$(u,D)=1$ can be dropped on enlargement.

For two copies $(p_1,k_1),(p_2,k_2)$ the combined phase is
$$
     \mathrm e\left(H_1(k_1p_2-k_2p_1)
                        \frac{\overline{B p_1p_2 u}}{n}\right).
$$
There is only **one** copy of $B$. We keep $u$ at length
$E$ and use level $R_0=Bp_1p_2$. Enlarging $u$ to the
multiples $Bu$ would weaken the repeated contribution.

The repetitions $k_1p_2=k_2p_1$ cost $X^{o(1)}/(P F_1)$
by the product multiplicity bound. For the other pairs,
Poisson summation in $u$ gives
$$
    \frac En\sum_{t\in\mathbb Z}\widehat\phi(tE/n)
      S(t\overline{R_0},H_1(k_1p_2-k_2p_1);n),
       \qquad(n,R_0)=1 .
$$
Here $S$ denotes the classical Kloosterman sum. The zero
frequency costs $X^{o(1)}/N$ by the Ramanujan sum bound
and the divisor estimate for the sum of the gcd over $n$.

For clarity, the nonzero dual estimate follows from
[Pascadi, Corollary 5.11 (5.32) and Remark 5.12 (5.33)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A)
with parameters
$$
    R=BP^2,\quad S_{\rm level}=1,\quad C=N,\quad
    T=N/E,\quad J\ll H_1 F_1P,\quad \vartheta=7/64 .
$$
The first spectral index is $|t|$, of effective length $T$,
and the second is the absolute nonzero difference of scale
at most $J$. Levels not divisible by $B$ have weight zero.
After dividing $R_0$ by $B$ the same
[coefficient norm argument](JOINT_FACTORS.md#coefficient-norm)
bounds the total squared norm over levels and differences
by $X^{o(1)}P^2F_1^2(1+F_1/P)$. Indeed for fixed factors
and fixed difference the first frequency is determined
modulo $p_1/(p_1,p_2)$, and the sum of the gcd over pairs
is $O(P^2\log(2P))$.

As in that argument, use first weight 1, normalized second
sequences with their norms in the level weights, and the
ordinary large sieve case with $Y_N=1$. The smooth weight
on $n$ and the Fourier transform allow dyadic summation in
$t$ with arbitrary decay above $T$. This also works for
$T<1$. The supplementary term in (5.33) is absorbed using
$TJ/(RN^2)\ll H_1 F_1/(BYN)\ll X^{o(1)} F/(YZ)$.
Before the Poisson prefactor the result is at most
$$
 X^{o(1)}\sqrt{RT}\,P F_1\sqrt{1+F_1/P}
     \sqrt R\,N\sqrt{(1+T/R)(1+J/R)}(1+N/R)^{2\vartheta}.
$$
Multiply by $E/N$ and divide by $EN P^2F_1^2$ to obtain
$$
 \begin{aligned}
 V\ll X^{o(1)}\bigg(&\frac1{P F_1}+\frac1N\\
 &+\frac{BP\sqrt T}{N F_1}
     \sqrt{(1+F_1/P)(1+T/R)(1+F_1/(BP))}
        (1+N/R)^{2\vartheta}\bigg).                     \tag{9}
 \end{aligned}
$$

Restore (8). Relative to $1/(ZPF)$ the first two terms
cost at most $1/(BD)$ and $PF/(DZ)$ respectively.
The third has exponent at most
$$
 2x-\frac{z+\eta}{2}-\frac{\log_X D}{2}
        +(f-x)_+ +\frac7{32}(z-2x)_+ <-.030 .            \tag{10}
$$
In fact $T/R\ll1$, $F_1\le F$ and
$P F D^{-2}\cdot BP\sqrt T/(N F_1)
 \le P^2/\sqrt{ZED}$. These bounds prove (1) by (4).
They also give the requested estimate for the portion of the
**positive square** with
$$
                             BD\ge X^{.0132}.           \tag{11}
$$
A precise convention for removing portions of that square is
given in Section 6. The estimate for the nonrepeated terms
in (9) is a statement about the enlarged square. These
terms are not a partition of the original signed expression.

## 5. The additive frequency weight

In (2) the subsequence in (7) is another additive twist
times a bounded-variation weight of the same size. This
gives a separate, pointwise estimate
$$
                         |U_n|\ll X^{o(1)}Y .           \tag{12}
$$
We give details to retain uniformity when $Y<n$ or $(H_1,n)>1$.

Collect $pu$ into $m$ with divisor-bounded coefficients.
By partial summation, the inner geometric sum has magnitude
at most
$$
       X^{o(1)}\min(F_1,\|\theta'+H_1\overline{Bm}/n\|^{-1}),
       \qquad \theta'=\theta D/(Bgg'),
$$
where $\|\cdot\|$ denotes distance to the nearest integer.
On nonempty blocks one may replace $F_1$ by $\max(1,F_1)$
at bounded cost. To count the $m$ for which this distance is
at most $\Delta\le1/2$, we use
$$
 \#\{m\asymp Y:(m,n)=1,\ \|\theta'+H_1\overline{Bm}/n\|
                      \le\Delta\}
       \ll X^{o(1)}(Y\Delta+Y/n+\sqrt n).                \tag{13}
$$

Indeed each complete period contains at most
$O((H_1,n)(n\Delta+1))$ such $m$ by the inverse permutation.
For the remaining incomplete period use the finite Fourier
series of the interval of residues in the distance condition.
The zero term costs $O(Y(\Delta+1/n))$. The other normalized
coefficients are $O(1/|j|)$ for $0<|j|\le n/2$.
Completing the incomplete $m$ interval costs a logarithm
and the
[Weil bound (1.4)](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70291)
gives $X^{o(1)}\sqrt{n(j,n)}$ for each such inverse sum.
Here $H_1=X^{o(1)}$ and $(B,n)=1$. Summing
$(j,n)^{1/2}/j$ for positive $j\le n$ costs $X^{o(1)}$
by summing over divisors. This proves (13).

Split distances at $1/F_1$ and dyadically above it.
Using (13), the bound in (12) follows from
$$
      |U_n|\ll X^{o(1)}(Y+Y F_1/n+F_1\sqrt n),
      \qquad F_1\ll n,\quad F_1\sqrt n\ll Y .
$$
Both inequalities follow from the ranges in Section 1
and $D<X^{.23}$. In particular the estimate does not need
a distribution assumption about the prime factors of $m$.

Substituting (12) into (8) gives the bound
$X^{o(1)}/(Z B^2 F^2)$ for each dyadic piece. Together
with (9) this proves (3). Relative to $1/(ZPF)$ the
two estimates give
$$
         X^{o(1)}
          \left(X^{-.030}+\min\left(\frac1{BD},
                                  \frac{P}{B^2 F}\right)\right)
                                                               \tag{14}
$$
before the error in (4). In particular $B^2 F\ge P X^{.0132}$
is a second sufficient condition. At $x=.206$, $f=.213$
only $B<X^{.0031}$ can evade that condition.

## 6. Removing additive Fourier modes

There is a further restriction on the remaining weight.
Fix any of the sums (7) and form the array
$$
     A^{(D)}_m=\mathbf1_{(m,D)=1}
            \sum_{pu=m}\alpha_p\beta_u .
$$
Use a consecutive integer interval of length $M\asymp Y$
containing its support. Take the discrete Fourier expansion
with normalization $1/M$ in the forward transform. Parseval
bounds the sum of the squared coefficients by $X^{o(1)}$.
Keep an arbitrary set of $J$ modes, possibly depending on
$n$ and the lifting indices. Their absolute coefficient sum
is $\ll X^{o(1)}\sqrt J$. The condition $(m,n)=1$ stays in
the inverse sum and is not included in this array.

For each mode $j$ and frequency $k_1$, completion modulo
$n$ and the Weil bound give
$$
 \left|\sum_{\substack{m\text{ in interval}\\(m,n)=1}}
 \mathrm e\left(\frac{jm}{M}+H_1 k_1\frac{\overline{Bm}}n\right)\right|
 \ll X^{o(1)}(1+Y/n)\sqrt{n(k_1,n)} .
$$
Indeed the normalized absolute coefficient sum of the
additively twisted interval modulo $n$ is
$O(1+Y/n+\log(2n))$, by summing the geometric bound over
the equally spaced frequencies. Also the sum of
$(k_1,n)^{1/2}$ over positive $k_1\asymp F_1$ is
$\ll X^{o(1)}F_1$ by the divisor bound. This step permits
arbitrary bounded $C_k$.

By (8), the contribution of the selected modes to the
positive square is therefore at most
$$
 \frac{X^{o(1)}J}{Z D^2}
       \left(\frac1N+\frac N{Y^2}\right)
   \ll \frac{X^{o(1)}J}{Z}
       \left(\frac1Z+\frac Z{Y^2}\right).               \tag{15}
$$
This meets the required bound when
$$
       \log_X J\le
           \min(\delta+\rho,2\eta-\delta-\rho)-f-.0132 .
                                                               \tag{16}
$$
It allows $J=X^{.1575}$ everywhere and $J=X^{.1757}$ with
room at $\delta=\eta=.402$, $f=.213$, $\rho=0$.
Taking the largest modes first leaves an array with
Fourier coefficients $\ll X^{o(1)}J^{-1/2}$.

For example, one can simultaneously remove the largest
$X^{.1575}$ modes and **all** the frequencies satisfying
$$
       \|j/M-a/s\|\le X^{.01}/M
       \quad\text{for some }1\le s\le X^{.0737},\
                      0\le a<s .
$$
Each rational accounts for $O(X^{.01})$ grid points. The
union adds at most $O(X^{.1574})$ modes. At the upper corner
in (16) one can use $.1757$ and $.0828$ in place of
$.1575$ and $.0737$, since $2\cdot.0828+.01=.1756$.

To be precise about these removals, regard the $T_I$ as a
vector with squared norm $\sum_I|T_I|^2$. Split its amplitude
into the terms removed by (11), the additional terms removed
by (14) when applicable, the modes removed by (15), and the
remainder. The first three vectors each have squared norm
$\ll X^{-.0132+o(1)}/(ZPF)$. This uses the divisor multiplicity
in Section 3 and only logarithmically many dyadic choices.
By the triangle inequality in **both** directions and (4),
the requested estimate is equivalent, at this scale, to the
same norm bound on the remainder. No small bound on a
cross term with an as yet uncontrolled remainder is assumed.

## 7. A concrete remaining estimate

In particular consider $c=b=a=s=1$, so $D=B=1$. At this
level (7) becomes the original incomplete inverse sum at each
modulus. The estimates above leave small fixed twists here.
A useful way to state the missing estimate uses a smooth
frequency block $C_k=\mathrm e(\theta k)w(k/F)$ with $w$
smooth and supported in $[1,2]$. Put
$$
      K_F(t)=\sum_{j\in\mathbb Z}\widehat w(F(j-t)),\qquad
      \widehat w(v)=\int w(u)\mathrm e(-vu)\,du .
$$
By Poisson summation the $k$ sum is $F K_F(t)$. The function
$K_F$ has mean zero on a period since $w(0)=0$. It is
negligible to arbitrary power accuracy outside
$\|t\|\le X^\epsilon/F$ for each fixed $\epsilon>0$.
Let $A_m^\perp$ be the remainder after the removal in
Section 6. A sufficient bound for this block is
$$
 \boxed{\displaystyle
 \frac1Z\sum_{q\asymp Z}
 \left|\frac{F}{Y}
       \sum_{\substack{m\text{ in interval}\\(m,q)=1}}
         A_m^\perp K_F\left(\theta+H\frac{\bar m}q\right)
 \right|^2
       \ll X^{f-x-.0132+o(1)} .}                       \tag{17}
$$
At $x=.206$ and $f=.213$ the right side is
$X^{-.0062+o(1)}$. The bound proved here for this normalized
quantity is $X^{o(1)}$ at the corner, by (12), (15) and the
triangle inequality. The missing saving in the root mean
square is $X^{.0031}$. In the general lifted blocks, replacing
$Z,F,H$ by $N,F_1,H_1\bar B$ and the twist by $\theta'$ in
the left side gives the analogous sufficient bound with
right side $B^2 X^{f-x-.0132+o(1)}$ by (8).
For sharp frequency blocks one can work directly with (7).

The unresolved issue is the signed distribution of the
remaining product coefficients in these short intervals of
modular inverses. The uniform estimate in
[the original equation (20)](CONDUCTOR_BANDS.md#7-a-centered-correlation-for-the-unresolved-sum)
and the bound $.098$ on $J_p$ have not been established.

The [Dirichlet GRH calculation](DIRICHLET_BOUNDS.md#5-more-characters-in-the-weighted-estimate)
uses the original prime slots and the small periodic twist. It
bounds any $X^{.4984}$ primitive characters per index at the
largest scales, leaving the full character sum open.

## 8. Verification

[PhasePairing.lean](BitstringSieve/PhasePairing.lean) contains
19 proofs for the paired transform, the positive square and
centering, finite inequalities, lift identities and exponent
budgets. The character and Poisson applications, the spectral
large sieve and the analytic estimates in this note are
outside Lean. [Independent tests](checks/test_phase_pairing.py)
check phase cancellation, the two lifts with nonunits and
prime powers, the common inverse, Fourier restrictions and
the rational budgets.
