# Completing two ordinary factors before the square

The [remaining target (19)](JOINT_FACTORS.md#7-a-smooth-form-of-the-remaining-problem)
asks for a further $X^{.0066}$ saving over the repeated ratio
bound. We obtain this saving in two settings.

* **Uniformly on narrow regions of the completed sum.** This
  includes either coordinate near zero and their intersection.
  The regions may also be away from zero. The estimate can
  handle up to $X^{.008}$ separated bands of the resolution
  specified below. When two ordinary factors belong to the same
  original prime slot, one can cut out a genuinely two-dimensional
  set, with a bound in terms of its area.
* **In mean square for the whole sum with two varying Mellin
  twists.** At the full twist range the exceptional proportion
  for the requested bound is at most $X^{-.0136+o(1)}$. This
  also removes the contribution of high products of the actual
  Fourier parameters in the smooth interval decomposition.

The estimates are unconditional. **A uniform estimate on the
remaining frequencies for fixed twists is still open.** In
particular a small exceptional proportion does not control
the untwisted sum.

## 1. Parameters and results

Use the [six-slot expansion](JOINT_FACTORS.md#6-what-this-removes-from-the-prime-sum).
We work with one of its nonempty remaining blocks. The two
complete indices have scales
$$
 Y=PE=X^{x+\eta},\qquad Z=rPD=X^{x+\delta+\rho},
 \qquad P=X^x,\quad F=X^f .
$$
Here $x\in[.205,.206]$, $\delta,\eta\in[.3939,.402]$,
$0\le\rho\le .000001$ and $0\le f\le .215$. As before
$g=\delta+\eta$, $r=X^\rho$, $h$ is positive and at most
polylogarithmic. Bounded rescalings are allowed throughout.
The sum has phase
$$
   \mathrm e(4hk\overline m/q),\qquad
   m=pa'\ell',\quad q=rp'a\ell,\quad (m,q)=1,\quad k\asymp F ,
   \qquad \mathrm e(t)=\exp(2\pi i t).
$$
A slot is the group of ordinary and small factors replacing
one of the original six prime variables. Each slot contains
at least one ordinary variable of exponent above $.039$.
The coefficients are separated as in
[Section 7 of the previous note](JOINT_FACTORS.md#7-a-smooth-form-of-the-remaining-problem).
The result uses this separation, including when a whole
slot is subsequently collected into one integer.

Let $\mathcal S$ denote this sum before the Fourier prefactors.
We will prove, for the contributions specified below,
$$
  \frac{|\mathcal S_{\rm part}|}{YZF}
     \ll \frac{X^{-.0066+o(1)}}{\sqrt{PF}}. \tag{1}
$$
This suffices for (19). Restoring the budget
$\mathcal B=1+x-\beta+f+5\rho$ with
$\beta\in[.203,.204]$ and $f\le x+\beta+g-1+.00001$
gives an exponent at most $.99991$ before subpower losses.

### Uniform cuts

Complete two ordinary variables of the inverse index $m$.
A scaled dual coordinate for a variable of length $A$ is
$\xi=t A/C$, with $t\in\mathbb Z$ and period $C$ specified
in Section 2. A slot of exponent $b$ has bandwidth parameter
$$
       \alpha_b=x-b+.0133,\qquad
       L_b=X^{\alpha_b+.008},\qquad \mu_b=X^{-\alpha_b}.
       \tag{2}
$$

1. Choose a variable in a slot of exponent $b$. Insert a
   smooth multiplier of $\xi$ supported on a union of
   intervals of total length $O(\mu_b)$, with derivatives
   of order $j$ bounded by $O_j(L_b^j)$. Then (1) holds
   with the other dual coordinate unrestricted. For example
   the union can have $O(X^{.008})$ disjoint smooth bumps
   of width $1/L_b$.
2. If the second variable belongs to a different slot of
   exponent $c$, the first cut can be multiplied by a smooth
   bump of width $\mu_c$ in its dual coordinate, with the
   corresponding scaled derivative bounds. Consequently
   **both strips** of widths $\mu_b,\mu_c$ can be removed
   from the original sum by inclusion-exclusion. For whole
   endpoint and $a'$ slots with $x=.206$ and $b_{a'}=.202$
   these widths are $X^{-.0133}$ and $X^{-.0173}$.
3. For two variables in the same slot of exponent $b$,
   take a joint smooth multiplier of support area $O(\mu_b)$
   with derivatives of orders $i,j$ bounded by $O_{i,j}(L_1^i
   L_2^j)$, where $L_1,L_2\ge 1$ and $L_1L_2=L_b$.
   Then (1) holds for the whole cut, without a separability
   assumption on the multiplier.

Multipliers are fixed functions of the scaled coordinates,
uniformly bounded and compactly supported, and may depend on
$X$. They are independent of the other summation variables.
In particular a rectangle formed from two bumps of widths
$X^{-\sigma_1},X^{-\sigma_2}$ in the same slot works whenever
$\alpha_b\le\sigma_1+\sigma_2\le\alpha_b+.008$ and
$\sigma_i\ge0$. Neither direction alone has to supply the
necessary reduction.

### Full sum with twists

For two ordinary variables $u,v$ in the inverse index, of
lengths $A,B$, include $(u/A)^{it}(v/B)^{is}$ in the sum.
Write the result as $\mathcal S(t,s)$. All other weights are
fixed. For any two intervals of lengths $1\le T_1,T_2\le
X^{.0134}$ we prove
$$
 \int_{I_1\times I_2}
      \frac{|\mathcal S(t,s)|^2}{(YZF)^2}\,dt\,ds
        \ll \frac{X^{o(1)}}{PF}. \tag{3}
$$
The same result holds for independent twists on whole
$a',\ell'$ slots. These are precisely two parameters that
occur in the actual interval decomposition.

## 2. Exact completion

Write $m=m_0uv$. Fix $m_0,q,k$ with $(m_0,q)=1$.
Absorb the characters on $u,v$ of moduli dividing $2hr$
into the periodic kernel
$$
 \mathcal K(u,v)=
  \mathbf1_{(uv,q)=1}\chi_1(u)\chi_2(v)
   \mathrm e(4hk\overline{m_0uv}/q) .
$$
Use period $C=2hrq$ in each variable. This works also
when the character moduli and $q$ have common factors.
Put $\mathcal K=0$ at nonunits. With
$\widehat w(\xi)=\int w(t)\mathrm e(-\xi t)\,dt$, the
smooth weights $w_1(u/A),w_2(v/B)$ give exactly
$$
 \begin{aligned}
 &\sum_{u,v\in\mathbb Z} w_1(u/A)w_2(v/B)\mathcal K(u,v)\\
 &\quad=\frac{AB}{C^2}\sum_{a,d\in\mathbb Z}
       \widehat w_1(aA/C)\widehat w_2(dB/C)\,
          K(a,d),\\
 &K(a,d)=\sum_{i,j\bmod C}\mathcal K(i,j)
                 \mathrm e((ai+dj)/C).
 \end{aligned} \tag{4}
$$
This is Poisson summation in each residue class. For trivial
characters with period $q$, the complete sum is a
three-variable hyper-Kloosterman sum when $4hk$ is a unit.
We keep (4) also in the nonunit cases.

The point of imposing a multiplier **before** Cauchy–Schwarz
is that its contribution can be measured by energy. With a
joint multiplier $M$, put
$$
 G(\xi,\zeta)=M(\xi,\zeta)\widehat w_1(\xi)\widehat w_2(\zeta),
 \qquad g_M=\mathcal F^{-1}G .
$$
By the same Poisson identity, the selected part of the right
side of (4) is exactly the left side with weight
$g_M(u/A,v/B)$. In particular the new weight is independent
of $q$. This independence is needed when the square is
subsequently enlarged. For one-coordinate cuts one uses the
one-dimensional version and leaves the other variable alone.

### Size, support and energy after inversion

In the joint case write $\mu=\mu_b$, $L=L_1L_2$. The
original weights have fixed compact supports and are bounded
by $X^{o(1)}$. Even in the presence of twists their Fourier
transforms have every fixed derivative bounded by $X^{o(1)}$,
by differentiating the character inside the integral.
Consequently
$$
 |g_M(u/A,v/B)|\ll_J X^{o(1)}\mu
  (1+|u|/(AL_1))^{-J}(1+|v|/(BL_2))^{-J}. \tag{5}
$$
In addition
$$
      \sum_{u,v\in\mathbb Z}|g_M(u/A,v/B)|^2
             \ll X^{o(1)} AB\mu . \tag{6}
$$
To see (6), the Fourier series on a rectangle of sides $A,B$
gives $AB$ times the squared $L^2$ norm of the periodization
of $G$ on that rectangle. On each translate the original
Fourier factors have rapid decay beyond $X^{.014}$ because
the twists are $O(X^{.0134})$ and the original scaled
cutoffs have bounded derivatives up to logarithmic factors.
Since $A,B\gg X^{.039}$, all translates except the central
one contribute arbitrarily small errors on a centered
rectangle. The central norm squared is $\ll X^{o(1)}\mu$
by area. Equivalently one can first insert smooth cutoffs
at $X^{.014}$ and apply Parseval without any overlap.
For a single variable (5) and (6) hold with only the first
length and $L_1=L_b$.

The spatial support after inversion may be longer than the
initial interval by $L$. Estimating everything by the maximum
in (5) would charge an extra factor $\mu L$ in the squared
norm. Keeping (6) avoids this factor on the repeated terms.

## 3. The weighted repeated ratios

Collect the **entire** slot of exponent $b$ into the inner
variable $u_0$ in [the joint square](JOINT_FACTORS.md#2-coprimality-before-the-square),
with the other inner variable equal to 1. Thus the original
length of this slot is $U_0=X^b$ and its new coefficients
$c_u$ on positive integers satisfy
$$
      \sup|c_u|\ll X^{o(1)}\mu_b,\qquad
      \sum_u|c_u|^2\ll X^{o(1)} U_0\mu_b . \tag{7}
$$
Indeed, the product map has divisor-bounded multiplicity.
Apply Cauchy–Schwarz in each fibre and then (6), summing
trivially over any unchanged factors in the slot. The two
signs of each inverted variable can be split and the sign
absorbed in the phase. Zero is excluded by coprimality since
$q>1$. Truncate (5) at $X^\epsilon$ times the displayed
lengths with arbitrary power accuracy. All bounds below
absorb $O(\epsilon)$ in exponents, with $\epsilon$ arbitrarily
small. Thus the divisor bounds apply to polynomial ranges.

For an additional bump in a **different** slot let
$\gamma=\alpha_c$ and otherwise put $\gamma=0$.
Its outer length increases by at most $X^\gamma$ and its
maximum decreases by $X^{-\gamma}$, up to subpower factors.
The length of the unchanged outer inverse index was $Y/U_0$.
It follows that in the repeated contribution, after taking
the square root, the extra outer length and coefficient
cancel even with the trivial supremum bound.

For completeness, on each dyadic piece let $M$ be the new
outer inverse length, so $M\le (Y/U_0)X^{\gamma+o(1)}$.
The modulus has length $Z$. Apply Cauchy–Schwarz in this
outer pair and smoothly majorize the square. For the
repetitions we have the exact regrouping
$$
 \begin{aligned}
 \sum_{ku'=k'u}|c_u c_{u'}|
   &=\sum_j\left(\sum_{ku=j}|c_u|\right)^2\\
   &\ll X^{o(1)} F\sum_u|c_u|^2 .
 \end{aligned} \tag{8}
$$
Here $k,k'\asymp F$ are positive. Interchanging them in
the first sum gives the equality. The inequality follows
from the divisor bound on the number of representations of
$j$. The bounded frequency coefficients were discarded
before this step. The estimate also holds for a joint
coefficient bounded in absolute value by $|c_u|$.

The total repeated contribution, divided by $YZF$ after
taking square roots, is therefore
$$
 \ll X^{o(1)} \frac{MZ X^{-\gamma}\sqrt{F U_0\mu_b}}{YZF}
 \le X^{o(1)}\sqrt{\frac{\mu_b}{F U_0}}
 =\frac{X^{-.00665+o(1)}}{\sqrt{PF}}. \tag{9}
$$
This is where the extra saving is obtained. It is the
Fourier energy of the selected part that has decreased.
The repeated term of the unrestricted square has not been
estimated by a smaller power.

## 4. The other terms of the square

We check that the longer inverse index created by the two
completions fits the spectral estimate. Put $z=x+\delta+\rho$.
On a dyadic piece let $X^w$ be the inner length, $X^y$ the
total inverse length. Up to subpower factors write
$$
  w=x+.0213-i,\qquad
  y=x+\eta+\alpha_b+.008+\gamma-i-j,\qquad i,j\ge0 . \tag{10}
$$
Here $i,j$ allow short pieces of the inner and outer ranges.
In particular $y+i+j\ge x+\eta+.0213$ because $b\le x$.
Relative to the original normalization, (5) and the extra
outer bump together cost at most
$$
            X^{y-(x+\eta)}\mu_b X^{-\gamma}
                 =X^{.008-i-j} .
$$

Use the last two terms of
[the estimate (11)](JOINT_FACTORS.md#4-averaging-over-both-level-factors)
with scales $X^y,Z,X^w,F$ in place of $Y,Z,W,F$. In detail
the outer modulus is $q$, the level factors are $u_1u_2$
and 1, and after the square the completed argument is
$4h(k_1u_2-k_2u_1)$. Unchanged here are the coprimality of
the levels, the multiplicity proof of the coefficient norm
and the smooth enlargement of the outer variables. There
is no derivative cost from the new weights in this spectral
step since the outer weights have already been removed.
The additional term absorbed in
[Pascadi, Corollary 5.11 and Remark 5.12](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A)
still has squared ratio $\ll h F/(X^y Z)$, which is small
even for the shortest pieces as $X^y\gg1$ and $Z\gg X^{.5989}$.

The zero frequency of that completion has exponent at most
$.008-z/2<-(x+f)/2-.0066$. The nonzero frequencies have
exponent at most
$$
 \begin{aligned}
 E_*={}&.008-i-j + (3w-y-z)/4-f/2\\
       &+(f-w)_+/2+(z-y-w)_+/4+7(z-2w)_+/64 .
 \end{aligned} \tag{11}
$$
The three positive parts are bounded respectively by
$i$, $2i+j$, and $\delta+\rho-x-.0426+2i$. Thus
$$
 \begin{aligned}
 E_*+(x+f)/2+.0066
 &\le .0146+\frac{3x-g-\rho+.0426}{4}
        +\frac7{64}(\delta+\rho-x-.0426)
        -\frac9{32}i-\frac12 j\\
 &<-.001 .
 \end{aligned} \tag{12}
$$
For the last inequality the maximum occurs at
$x=.206$, $\delta=\eta=.3939$, $\rho=i=j=0$.
This proves (1) with (9). The two-strip assertion follows
by inserting $M_1+M_2-M_1 M_2$ in (4), using the
appropriate slot as the inner variable in each term.

## 5. A second moment for the full sum

There is another way to keep the energy of the two weights.
This time leave all of (4) in place. We can use inversion
to work on its original integer grid. Put the **opposite
endpoint** $p'$ inside the square with $k$, leaving all of
$m=pa'\ell'$ and $n=ra\ell$ outside. This choice keeps both
varying parameters outside. In the notation
$$
 \mathcal S(t,s)=\sum_{m,n} B_{m,n}(t,s)\,H_{m,n},\qquad
 H_{m,n}=\sum_{\substack{v,k\\(m,nv)=1}}a_{v,k}
          \mathrm e(4hk\overline m/(nv)),
$$
we have $v\asymp P$, $n\asymp Z/P$, and $|a_{v,k}|\ll
X^{o(1)}$. The other weights in $B$ are fixed and divisor
bounded.

### The two Gram matrices

Write $N_0=YZ/P$. On the smooth outer ranges,
$$
        \sum_{m,n}|H_{m,n}|^2\ll X^{o(1)} N_0 PF . \tag{13}
$$
To verify this directly use
[the normalized square (4)](JOINT_FACTORS.md#2-coprimality-before-the-square)
with $W=P$. Its repeated term is $O(X^{o(1)}/(PF))$.
The Ramanujan bound $1/Z$ is smaller. The exponent of the
square root of the nonzero dual estimate, relative to
$1/\sqrt{PF}$, is at most
$$
 \frac{3x-g-\rho}{4}+\frac{(f-x)_+}{2}
               +\frac7{64}(\delta+\rho-x)<-.015 .
$$
Here $Z/(YP)\ll1$ and $\delta+\rho-x>0$. Thus the bound
holds for the **enlarged** mean square itself.

For the other matrix take a test function $G$ on
$I_1\times I_2$. With the chosen $u,v$ in the inverse
index, the integral of each $B_{m,n}$ against $G$ is a
sum of $X^{o(1)}$ terms from factorizations of $m,n$.
To avoid a clash with the endpoint variable in (13), write
$u_1,u_2$ for the two varying factors here. For any one
choice of their values the number of remaining tuples
over the whole outer box is $O(X^{o(1)} N_0/(AB))$.
Cauchy–Schwarz in the representation fibres therefore gives
$$
 \sum_{m,n}\left|\int B_{m,n}(t,s)G(t,s)\,dt\,ds\right|^2
 \ll X^{o(1)}\frac{N_0}{AB}
  \sum_{u_1,u_2}
    \left|\int G(t,s)(u_1/A)^{it}(u_2/B)^{is}\,dt\,ds\right|^2 .
 \tag{14}
$$
All integrals in this section are over the two intervals.

The last sum is $\ll X^{o(1)}AB\|G\|_2^2$. Indeed, in one
coordinate the absolute Gram entry between integers $u,u'$
of scale $A$ is at most
$\min(T_1,2/|\log(u/u')|)$ off the diagonal, with diagonal
$T_1$. Its row sum is
$O(T_1+A\log(2A))\ll X^{o(1)} A$ since $T_1\le X^{.0134}$
and $A\gg X^{.039}$. The second coordinate similarly costs
$X^{o(1)}B$. The Gram matrix is a tensor product and the
absolute row sum controls the operator norm by
$2|ab|\le |a|^2+|b|^2$. This proves the asserted dual
inequality. For two whole slots one groups the factors in
each slot first, with only divisor-bounded multiplicity.

Combine (13) and (14) by Cauchy–Schwarz in $m,n$ and take
the supremum over $\|G\|_2=1$. The squared bound is
$X^{o(1)}N_0^2 PF$, which is exactly (3).

## 6. Consequences for actual Fourier parameters

By (3), the set where
$|\mathcal S(t,s)|>YZF X^{-.0066}/\sqrt{PF}$ has area
$\ll X^{.0132+o(1)}$. In a box of side $X^{.0134}$ the
relative measure is thus $\ll X^{-.0136+o(1)}$. For
$T_1T_2\ge X^{.0133}$ the root mean square already satisfies
(1) with $.00665$ in place of $.0066$.

More importantly the interval cutoffs in the original problem
are integrated, not sampled at a prescribed point. On a
dyadic log-frequency block of size $T_i\ge1$ their Fourier
weights are $\ll X^{o(1)}/T_i$, by integration by parts
once. Include frequencies of magnitude at most 1 in the
block $T_i=1$. Thus Cauchy–Schwarz and (3) bound the
normalized contribution of such a box by
$$
                 \frac{X^{o(1)}}{\sqrt{PF T_1 T_2}}. \tag{15}
$$
This works even with an arbitrary restriction within the box.
It removes all boxes with $T_1T_2\ge X^{.0133}$ for the two
residual slots on the inverse side.

### All six interval cuts

Keep the parameters of the smooth amplitude, including the
short step, fixed. They only translate the twists. The six
**independent interval cutoffs** from
[the smoothing argument](JOINT_FACTORS.md#7-a-smooth-form-of-the-remaining-problem)
give parameters $T_i=X^{t_i}$ for $1\le i\le6$. For a
chosen inner slot $i$ of exponent $b_i$, hold its twist fixed
and apply the proof of (3) in the other five variables.

Indeed the five Gram matrices still tensor, the number of
representations of a slot product is divisor bounded, and
the inner square uses $W=X^{b_i}$ on either side of the
inverse. The spectral exponent relative to $1/\sqrt{WF}$
is at most
$$
 \frac{5b_i-2x-g-\rho}{4}
 +\frac{(f-b_i)_+}{2}+\frac7{64}(z-2b_i)_+ .
$$
This is increasing in $b_i$ and is negative at $b_i=x$ by
Section 5. The zero dual bound is smaller as well. Integrate
over the inner twist at bounded absolute cost. Writing
$t_*=\sum_i t_i$, the generalization of (15) is
$$
             X^{o(1)}(X^{b_i} F X^{t_*-t_i})^{-1/2}. \tag{16}
$$
For (1) it is enough that any one of
$t_*-t_i\ge x-b_i+.0133$ holds. Failure for every slot implies
$$
           5t_*<4x-g+6\cdot.0133+O(1/\log X).
$$
At $x=.206,g=.804$ this leaves only
$\prod_i T_i\ll X^{.01996}$. The same product bound holds
throughout the full label range if one asks for the aggregate
error $O(X^{.99995})$ instead of (1). For $g\le.7907$ the
[previous estimate](JOINT_FACTORS.md#5-exponent-budgets)
already suffices. For larger $g$ replace $.0133$ by
$g-.7907$ in the test. The resulting exponent after restoring
the costs is at most $.99986$ before subpower losses, and
$$
        5t_*<4x+5g-6\cdot.7907+O(1/\log X)
                     \le .0998+O(1/\log X). \tag{17}
$$
This bound concerns the sizes of the **Fourier parameters**.
It holds in addition to the earlier bound on the product
of small arithmetic factors. It imposes no smallness
assumption on the independent parameter of the step weight.

### Using the short step too

There is a further gain for an inner residual slot. Then
both endpoints are outside the square, so the step frequency
can replace the smaller of the two interval frequencies.
In (16) one can increase $t_*-t_i$ to
$$
          t_*-t_i+(x-\beta-\min(t_p,t_{p'}))_+. \tag{18}
$$

To see this use [the scaled log ratio](JOINT_FACTORS.md#keep-the-short-step-while-splitting-the-endpoints).
Up to a fixed Fourier convention the step parameter $\xi$
translates the two endpoint twists by $(-D\xi,D\xi)$,
where $D=P/(2hB)$. Suppose $T_p\le T_{p'}$ and $D>T_p$.
Hold the $p$ interval frequency fixed. The map from
$(\xi,\text{interval frequency of }p')$ to the two final
twists has absolute determinant $D$. Consequently the
squared integral of the sum in these parameters gains
$1/D$ upon applying the five-variable version of (3).
The translated parallelogram fits in a box of side lengths
$O(X^{.0134})$ after restricting $|\xi|\le X^{.00001}$
by Schwartz decay. The absolute $L^2$ cost of the two
Fourier weights in the original coordinates is at most
$X^{o(1)}T_{p'}^{-1/2}$ after removing the common smooth
prefactor. Thus the gain from the endpoints is
$(DT_{p'})^{-1/2}$ in place of $(T_pT_{p'})^{-1/2}$,
up to subpower factors. The other ordering is symmetric.
This argument uses the full signed sums on the Fourier
boxes before any dual cuts.

For example, at $x=.206$, $\beta=.203$ a residual inner
slot of exponent $.202$ needs an outer parameter product
of exponent $.0173$ in (16). When both endpoint interval
parameters have bounded size, the three other residual
parameters need only supply $.0143$ using (18).

## 7. What the completion leaves

Choose the two ordinary variables in the $p,a'$ slots for
example. The part left in (4) has multiplier
$(1-M_1)(1-M_2)$, where the $M_i$ equal one near zero on
the scales in (2). For the integrated problem we can first
discard the high products in Section 6, then remove the
strips on the remaining parameter boxes by (1). Both
normalized dual coordinates in the remainder have magnitude
at least a constant times their respective bandwidth and
at most $X^{.014}$ up to an arbitrarily small tail.

The reason one cannot simply add the narrow estimates is
quantitative. A fixed interval of scaled frequencies of
length one needs $\asymp 1/\mu_b$ strips of width $\mu_b$.
The gain in (9) is only the square root of that bandwidth
relative to the bound with slot $b$. Nor does the mean
square (3) exclude an exceptional unit box near the origin.
Thus the simplest six-whole-slot block with small twists
and both dual coordinates of order one is still unresolved.

The next estimate needed is cancellation **between** the
different bands of the complete sum $K(a,d)$ in (4) for
small fixed twists. A bound on the absolute values of the
individual bands at the scale of (9) cannot supply this.
The unrestricted error at label product $X^{.804}$ and the
bound $.098$ on $J_p$ remain open.

The [conductor calculation](CONDUCTOR_BANDS.md) combines the
bands at fixed twists. It removes small conductors and proves
a square sum over product residues. The
[centered weighted correlation](CONDUCTOR_BANDS.md#7-a-centered-correlation-for-the-unresolved-sum)
describes the remaining obstruction.

## 8. Verification

[DualWindows.lean](BitstringSieve/DualWindows.lean) contains
17 proofs of finite Fourier and Gram identities, weighted
collision bounds, exceptional-set arithmetic and the
exponent budgets. The Poisson, spectral and continuous
mean-square arguments are in the note, outside Lean.
[Independent checks](checks/test_dual_windows.py) test
finite completion, energy, repeated ratios, Gram sums
and the estimates on the exponents.
