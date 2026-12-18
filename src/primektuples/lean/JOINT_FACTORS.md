# Using factors from both Kloosterman indices

In the [three-prime calculation](THREE_PRIME_INDICES.md#why-the-repeated-term-survives-the-square)
the repeated-pair bound has exponent $1.0065$ at the largest
labels. The enlarged mean square really has a term of this size
after taking the square root and restoring the normalization.
Here we change the variables **before** Cauchy–Schwarz.

We prove the following results.

* If the two coefficient sequences can together supply a
  separated product of size $P X^\tau$ with
  $.01325\le\tau\le.0341$, both the repeated and nonrepeated
  terms save a power at the full labels, including the upper
  frequency range. The product can draw factors from either
  side of the modular inverse.
* In the expansion of the six prime weights, this removes
  every block with such a subproduct. In the remaining blocks
  **all the small variables taken together** have product
  $O(X^{.01996})$ using the local cutoff in Section 5. All Möbius
  variables are among them. Each larger variable in this
  expansion is an ordinary integer with a constant or logarithmic
  weight before the interval and phase restrictions.
* If only the four residual primes are expanded, the two
  endpoint primes can be kept and the corresponding aggregate
  small-variable exponent is below $.0133$.

The original six primes are individually too large to supply
the extra short factor and too small to serve as the selected
product alone. The result is a reduction of the prime-weighted
sum. **The surviving blocks, the unrestricted rounding estimate
at $X^{.804}$ and the $.098$ bound on $J_p$ remain open.**

## 1. The sum after separation

Keep the [smooth congruence setup](THREE_PRIME_INDICES.md#1-statement),
including the small modulus $r\le X^{.000001}$ and
$1\le h<\lceil40000(\log X)^2\rceil$. Use
$$
 P=X^x,\quad .205\le x\le.206,\quad B=X^\beta,\quad
 .203\le\beta\le.204,\quad D=X^\delta,\quad E=X^\eta .
$$
Here $d=a\ell\asymp D$, $e=a'\ell'\asymp E$, and
$g=\delta+\eta$. The exponents of $a,a'$ are in $[.201,.202)$
and of $\ell,\ell'$ in $(.1929,.2]$. Thus
$.3939\le\delta,\eta\le.402$ up to $O(1/\log X)$ from the
dyadic blocks. We write $\rho=\log_X r$.

After [reciprocity and Fourier separation](THREE_PRIME_INDICES.md#2-reciprocity-and-separation)
the phase for a positive frequency $k\asymp F=X^f$ is
$$
 \mathrm e\left(4hk\frac{\overline{p a'\ell'}}{r p'a\ell}\right),
 \qquad \mathrm e(t)=\exp(2\pi i t).
$$
The indices are coprime. Negative frequencies follow by
conjugation. We use $X^{o(1)}$ for factors which can be bounded
by $O_\epsilon(X^\epsilon)$ for every fixed $\epsilon>0$.
With $H=r B D E P/X$, the effective range and an upper
exponent for the trivial count, including residue classes, are
$$
 0\le f\le x+\beta+g-1+.00001,\qquad
 \mathcal B=1+x-\beta+f+5\rho . \tag{1}
$$
This budget allows the full lengths $Y=PE$ and $Z=rPD$ for
the two indices, including the small multiplier in $Z$.
Indeed $YZF/H=XPF/B$ and there are at most
$X^{o(1)}r^5$ residue choices. The tail beyond $H X^{.000009}$
uses Schwartz decay as before.

### A choice across the two sides

Suppose the first index factors as $m u$ and the second as
$n v$, with scales
$$
 M U=Y,\qquad N V=Z,\qquad W=UV=X^{x+\tau}.
$$
Letters $m,n$ in this note are the remaining factors of the
indices. In particular $m$ here is not the quotient $qjf$.
For any bounded coefficients consider
$$
 \mathcal S=\sum_{m,n} b_m g_n
    \sum_{\substack{u,v,k\\ (mu,nv)=1}} a_{u,v,k}
        \mathrm e\left(4hk\frac{\overline{mu}}{nv}\right).
 \tag{2}
$$
The variables are positive and in their own dyadic intervals,
including the option of a singleton at 1. The selected variables
$u,v$ and the frequency $k$ can have a joint coefficient.
The outer weights may equally be one joint bounded weight in
$m,n$. The separation needed here is between the inside and
outside of the square. Divisor-bounded coefficients are harmless.

**Theorem.** For
$$
                  .01325\le\tau\le.0341, \tag{3}
$$
the contribution of (2) to the smooth error with the costs in
(1) is $O(X^{.99995})$. In particular this estimate is uniform
for the whole effective frequency range. The small-prime
expansion in [the sieve calculation](CONGRUENCE_ERRORS.md#4-inserting-the-sieves)
costs at most another $X^{.0000008+o(1)}$ for the individual
periodic tests. To apply this to a full sieve one must first
bound *all* the blocks, including the remainder in Section 6.

For example, take $v=p'z$ with $z$ of exponent $.008$ from
the $a\ell$ expansion, and take $u$ of exponent $.008$ from
the $a'\ell'$ expansion. At the upper corner the exponent
$1.0065$ falls to $.9985$ before small losses. Selecting
only one of these two factors would leave $1.0025$.
The product $uv$ in (2) is responsible for this difference.

## 2. Coprimality before the square

When expanding a square, two pairs satisfying $(u_i,v_i)=1$
need not satisfy $(u_1u_2,v_1v_2)=1$. This matters for the
spectral estimate. Give every relevant prime an independent
red or blue colour, each with probability $1/2$. Exactly,
$$
 \mathbf1_{(u,v)=1}=
 \mathbb E\left[
 2^{\omega(u)+\omega(v)}
 \mathbf1_{\text{all primes of }u\text{ red}}
 \mathbf1_{\text{all primes of }v\text{ blue}}\right].
$$
Shared primes make the event impossible. Otherwise precisely
$\omega(u)+\omega(v)$ distinct colours are prescribed. The
multiplier is $X^{o(1)}$ by the divisor bound. Take the average
of the original sum **before** estimating it. For each colouring
every surviving $u$ is now coprime to every surviving $v$.
No count of the possible colourings is paid.

Apply Cauchy–Schwarz in $m,n$ and majorize the nonnegative
square by smooth functions $\phi(m/M),\psi(n/N)$ on positive
compact intervals. Thus up to $X^{o(1)}$ we bound
$|\mathcal S|^2/(MNWF)^2$ by
$$
 \frac1{MN W^2F^2}\sum_{m,n}\phi(m/M)\psi(n/N)
 \left|\sum_{\substack{u,v,k\\(mu,nv)=1}} a_{u,v,k}
       \mathrm e\left(4hk\frac{\overline{mu}}{nv}\right)\right|^2 .
 \tag{4}
$$
The coloured weights are understood. In particular $m,n$
now range over all integers in smooth ranges.

For two copies $(u_i,v_i,k_i)$ set
$$
 w_i=u_i v_i,\quad R_0=u_1u_2,\quad S_0=v_1v_2,\quad
 c=n S_0,\quad \Delta=k_1w_2-k_2w_1,\quad A=4h\Delta .
$$
The two coprimality conditions together say
$(m,c)=(R_0,c)=1$. The inverse of $m R_0$ modulo $c$,
multiplied by $u_2$ or $u_1$, supplies the original inverses.
The combined phase is
$$
 \boxed{\mathrm e\left(A\frac{\overline{mR_0}}{n S_0}\right).} \tag{5}
$$
This identity also works for repeated factors and for
nonminimal moduli.

## 3. Repeated ratios and the zero dual frequency

If $\Delta=0$, the same positive integer of size $O(FW)$ is
represented as both $k_1 u_2 v_2$ and $k_2 u_1 v_1$. Each
integer has $X^{o(1)}$ representations as an ordered triple.
Summing the squares of these counts bounds the number of
pairs by $X^{o(1)}FW$. Estimating the $m,n$ sum trivially
gives the following contribution to (4),
$$
                         \ll X^{o(1)}/(WF). \tag{6}
$$
This includes unequal pairs with equal ratio $k/w$. Primality
of $u,v$ and coprimality of $k,w$ are unnecessary.

For $\Delta\ne0$, complete the smooth $m$ sum by Poisson
summation. With the convention
$S(a,b;c)=\sum_{z\bmod c}^*\mathrm e((az+b\bar z)/c)$,
the substitution $z=mR_0\bmod c$ gives
$$
 \frac Mc \sum_{t\in\mathbb Z}\widehat\phi(tM/c)
        S(t\overline{R_0},A;c),\qquad (n,R_0)=1. \tag{7}
$$
The coprimality of $R_0,S_0$ is already guaranteed by the
colouring.

For $t=0$ the Ramanujan sum has absolute value at most
$(A,c)$ by its formula in terms of $\mu$ and $\varphi$
([for example, Lemma 2.4](https://arxiv.org/pdf/2611.34917#page=7)).
Since $A\ne0$, summing over divisors of $A$ gives
$$
 \sum_{n\asymp N}(A,n S_0)
       \ll X^{o(1)}N(\Delta,S_0).
$$
Here $4h=X^{o(1)}$. Cross coprimality implies
$$
 (\Delta,S_0)
 \le (\Delta,v_1)(\Delta,v_2)
 \le (k_1,v_1)(k_2,v_2)(v_1,v_2)^2 .
$$
For each $v$, summing $(k,v)$ over $k\asymp F$ costs at
most $X^{o(1)}F$. Also
$\sum_{v_1,v_2\asymp V}(v_1,v_2)^2\ll V^3$ by summing
$d^2 O((V/d)^2)$ over possible common divisors $d\ll V$.
Thus after the $M/c$ in (7) the contribution to (4) is
$$
 \ll X^{o(1)}\frac{M U^2 F^2 V^3}{V^2 MNW^2 F^2}
       = X^{o(1)}/Z . \tag{8}
$$

## 4. Averaging over both level factors

Write $R=U^2$, $S=V^2$ and $T=SN/M$. Split $t,A$ by sign
and into dyadic ranges $|t|\asymp T_1$, $|A|\asymp J\ll hFW$.
The two level factors $R_0,S_0$ run over a bounded number
of dyadic intervals at scales $R,S$.

### Coefficient norm

For a fixed sign, group the products of the inside weights
with $|A|=a$ into $b_{a,R_0,S_0}$. Then
$$
 \sum_{R_0,S_0}\sum_{a\asymp J}|b_{a,R_0,S_0}|^2
       \ll X^{o(1)}W^2F^2(1+F/W). \tag{9}
$$
Indeed $R_0,S_0$ determine $u_1,u_2,v_1,v_2$ up to
$X^{o(1)}$ choices by factorization. Cauchy–Schwarz over
these choices costs only that multiplicity. For one choice
and fixed $\Delta$, the first frequency lies in one residue
class modulo $w_1/(w_1,w_2)$ and determines the second.
The squared norm is therefore at most
$X^{o(1)}F^2(1+F(w_1,w_2)/W)$ for this choice. Sum over
$w_i\asymp W$ with divisor-bounded multiplicity, using
$\sum_{w_1,w_2\asymp W}(w_1,w_2)\ll W^2\log(2W)$.
This proves (9) including repeated levels.

### Spectral input

Use [Pascadi, Corollary 5.11 (5.32) and Remark 5.12 (5.33)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A)
([preprint, Corollary 17](https://arxiv.org/pdf/2404.04239#page=36)).
The match to the sum in (7) is
$$
 (r,s,m_{\rm sp},n_{\rm sp},c_{\rm sp})
       =(R_0,S_0,|t|,a,n),\qquad
 S(|t|\overline{R_0},\pm a;S_0 n).
$$
The first two letters here are the paper's level variables.
In particular its modulus summation has scale $C=N$ and the
condition $(n,R_0)=1$. Changing both signs in a Kloosterman
sum has no effect. Use $\omega=0$, smoothness parameter 1,
and $Y_N=1$ in the paper. Normalize each nonzero sequence
in $a$ to Euclidean norm one, putting its norm into the level
weight. This is the ordinary large sieve case of Assumption
5.4. Unrepresented levels have zero weight.

After removing $M/(SN)$, the remaining smooth factor is
$$
 \psi(n/N)\frac{SN}{S_0 n}
        \widehat\phi\left(\frac{tM}{S_0 n}\right).
$$
With smooth cutoffs equal to one on the two index blocks,
its derivatives of fixed orders in the three scaled variables
are $O_L((1+T_1/T)^{-L})$ for each fixed $L$. By (9), before
restoring $M/(SN)$ we obtain, with $\theta=7/64$,
$$
 \begin{aligned}
 \ll X^{o(1)}& (1+T_1/T)^{-L}
       (1+N/(R\sqrt S))^{2\theta}
       \sqrt{RS T_1}\, WF\sqrt{1+F/W}\\
 &{}\times S\sqrt R\,N
       \sqrt{(1+T_1/(RS))(1+J/(RS))}.
 \end{aligned} \tag{10}
$$
The additional term $\sqrt{T_1J}$ in (5.33) is absorbed
here because $TJ/(S^2RN^2)\ll hF/(YZ)$, using extra
Schwartz decay for large $T_1/T$. One can truncate at a
fixed sufficiently large power of $X$ by the trivial bound
in (7). Summing dyadically replaces $T_1$ by $T$ in (10),
also if $T<1$.

Restore $M/(SN)$ and divide by $MNW^2F^2$. As $RS=W^2$,
we have $J/(RS)\ll hF/W$. This bounds the nonzero dual
frequencies in (4) by
$$
 X^{o(1)}\frac{U\sqrt T}{NF}
 (1+F/W)\sqrt{1+T/(RS)}\,(1+N/(R\sqrt S))^{2\theta}.
$$
The key simplification is
$$
 \frac{U\sqrt T}{N}=\frac{W^{3/2}}{\sqrt{YZ}},\qquad
 \frac T{RS}=\frac Z{YW},\qquad
 \frac N{R\sqrt S}=\frac Z{W^2}.
$$
Thus the spectral cost too depends on the selected factors
only through their **product**. Taking square roots in
(4), (6), (8) and the last bound gives
$$
 \boxed{\begin{aligned}
 \frac{|\mathcal S|}{YZF}\ll X^{o(1)}\bigg[
 &\frac1{\sqrt{WF}}+\frac1{\sqrt Z}\\
 &+\left(\frac{W^3}{YZ}\right)^{1/4}
 \frac{(1+F/W)^{1/2}}{\sqrt F}
 \left(1+\frac Z{YW}\right)^{1/4}
 \left(1+\frac Z{W^2}\right)^\theta\bigg].
 \end{aligned}} \tag{11}
$$

## 5. Exponent budgets

In fact (3) can be enlarged to the local range
$$
          \max(0,g-.79075)\le\tau\le.0341 . \tag{12}
$$
In this range $F\le W$ by (1), and $Z/(YW)\ll 1$ since
$\delta-\eta+\rho<x$. Adding the exponents in (11) to
$\mathcal B$ gives the respective upper bounds
$$
 \begin{aligned}
 \mathcal B-\tfrac12(x+\tau+f)
 &\le 1+\tfrac12(g-.791-\tau)+.000010
       \le .999885,\\
 \mathcal B-\tfrac12(x+\delta+\rho)&<.93,\\
 \mathcal B+\tfrac14(x-g-\rho+3\tau)-\tfrac12 f
       +\tfrac7{64}(\delta+\rho-x-2\tau)_+&<.99995 .
 \end{aligned} \tag{13}
$$
For the last line the positive part is active throughout the
stated full-label ranges. After using (1) the expression
increases in $x,\delta,\eta,\rho,\tau$ and decreases in
$\beta$. At their extreme values it is at most
$.98145+.53125\tau\le .99957$. This proves the theorem with
room for the $X^{o(1)}$ losses. The first line explains why
an extra exponent just over $.013$ suffices at the corner.

A useful variant takes $W=P$ regardless of $g$. The last
line still applies with an extra $(f-x)_+/2\le .005$, so
the nonzero dual part has exponent less than $.991$. If
the outer weight has support of size at most
$X^{-.09+o(1)}MN$, Cauchy–Schwarz saves a further
$X^{.045-o(1)}$ in the bound for $|\mathcal S|$. In this
case even the repeated term has exponent below $.97$.

## 6. What this removes from the prime sum

Here take the six primality restrictions with their interval
weights, allowing powers of logarithms and fixed smooth
cutoffs. This step uses their actual form. An arbitrary array
on $pa'\ell'$ need not admit the separation below. We work
only in the already transformed inverse sum, where one can
expand the prime indicators exactly. No interpretation of
composite endpoints as prime determinant solutions is needed.

### Keep the short step while splitting the endpoints

The weight of $b=(p'-p)/(2h)$ needs care. An additive
character in $p$ may oscillate on scale $B$ and cannot just
be assigned to one factor of $p$. Instead repeat the smooth
Fourier separation in Section 1 with the coordinates
$$
 \lambda=\frac{2hB}{P},\qquad
 z=\lambda^{-1}\log(p'/p),\qquad y=\log(p/P).
$$
Here $\lambda=o(1)$ uniformly, and exactly
$$
 \frac bB=\exp(y)\frac{\exp(\lambda z)-1}{\lambda},
 \qquad \frac{p'}P=\exp(y+\lambda z). \tag{14}
$$
On the original support $y,z$ lie in fixed compact sets.
The quotient in (14) equals $z\int_0^1\exp(t\lambda z)\,dt$,
so **all fixed derivatives are uniformly bounded**.
Use the remaining coordinates $\log(d/D),\log(e/E),k/F$.
The smooth amplitude including the transform of the quotient
weight and the real reciprocity correction has derivatives
$O_L(H^{-1}(1+F/H)^{-L})$ for each fixed order and $L$,
as in [the original separation](CONGRUENCE_ERRORS.md#separation-of-the-variables).
Insert smooth cutoffs equal to one on the required support.
Fourier inversion has the same absolute integral bound.
In particular
$$
 \mathrm e(\xi z+\nu y)
   = (p'/p)^{2\pi i\xi/\lambda}(p/P)^{2\pi i\nu}
$$
splits over *every* multiplicative factor with modulus one.
The possibly large $\xi/\lambda$ costs nothing in (2).
This avoids paying a power of $P/B$ in the expansion.

Keep the residue choices used in (1). All original primes
are units for the relevant moduli. For a fixed unit class
the indicator on a product is the average of Dirichlet
characters twisted by the conjugate character of that class.
Hence it too separates with absolute coefficient sum one.
Coprimality of the two complete indices stays in (2).

### Opening the prime weights

On each prime interval write the prime indicator as
$\Lambda(n)/\log n$ less the contributions $1/j$ on proper
prime powers $n=p_0^j$, $j\ge2$. The terms with a proper
power in any one slot have density at most $X^{-.09+o(1)}$
in that slot, since its scale is at least $X^{.1929}$.
Put a whole endpoint on the inside, choosing the other
endpoint if necessary so the proper power lies outside.
Thus $W=P$ and the sparse variant of Section 5 disposes of
all these terms. The multiplicities of the products of the
other variables cost $X^{o(1)}$.

Use the following form of the
[Heath-Brown identity](https://msp.org/ant/2014/8-9/ant-v8-n9-p.pdf#page=62).
For Dirichlet convolution $*$ write $\epsilon$ for the
identity, $\mathbf1$ for the constant one function and
$$
 \mu_0=\mu\mathbf1_{n\le X^{.019}},\qquad
 T_0=\epsilon-\mathbf1*\mu_0 .
$$
Then in all six slots,
$$
 \Lambda=\log *\mu_0 *\sum_{j=0}^{10}T_0^{*j}. \tag{15}
$$
Indeed $\log=\Lambda*\mathbf1$ and the right hand side is
$\Lambda*(\epsilon-T_0^{*11})$. The support of $T_0$ lies
above $X^{.019}$, and $11\cdot.019=.209>.206$.

Expand (15), split each positive variable dyadically, and
allow singleton 1. This gives only $X^{o(1)}$ blocks since
the number of variables is bounded. An original interval
condition on a product still separates at logarithmic cost.
In the logarithm of the scaled product, place its endpoints
between consecutive integers in the original variable and
smooth on width $X^{-2}$. The values on integers are exact.
The Fourier transform is bounded by
$O(\min(1,|\xi|^{-1},X^2|\xi|^{-2}))$ by integration by
parts, giving $O(\log X)$ in absolute integral. The same
argument accommodates smooth multipliers and the logarithmic
weights. The sum of the factor exponents in each slot equals
its prescribed exponent up to $O(1/\log X)$ on nonempty
blocks. The fixed number of dyadic rescalings is harmless.

### Which blocks are left

Choose any subset of the factors, putting the selected
factors from $pa'\ell'$ in $u$ and from $p'a\ell$ in $v$.
Keep $r$ in $n$. After the separations above, grouping the
remaining factors into $m,n$ costs only divisor multiplicity.
Thus (11) applies simultaneously to all these choices in
the sense that **one successful choice suffices per block**.

For $g\le.7907$ simply take $W=P$. Otherwise set
$\alpha=g-.7907\in(0,.0133]$. Test the factor exponents
for a subset whose sum lies in
$$
                   [x+\alpha,\ x+.034]. \tag{16}
$$
The slack between (16) and (12) covers bounded rescalings.
Call a factor small if its dyadic exponent is at most $.020$.
Start with a whole slot of exponent $b_i$ and add small
factors from outside it until first reaching $x+\alpha$.
Since each step is at most $.020$, the sum would then be
at most $x+.0333$.

* **Four residual expansions.** Leave $p,p'$ prime. Start
  with $p'$ and add small factors from either residual pair.
  Failure implies that their combined exponent is less than
  $\alpha\le.0133$, up to $O(1/\log X)$.
* **Six expansions.** Let $s_i$ be the sum of small exponents
  in slot $i$ and $s=\sum_i s_i$. Failure for each starting
  slot implies $s-s_i<x+\alpha-b_i+O(1/\log X)$. Summing
  and using $\sum b_i=2x+g+O(1/\log X)$ gives
  $$
    5s\le 4x+5g-6\cdot.7907+O(1/\log X)
       \le .0998+O(1/\log X). \tag{17}
  $$
  Consequently $s\le .01996+O(1/\log X)<.020$ for large
  $X$. With the fixed threshold $\alpha=.0133$ alone the
  same argument gives only $s<.0233$.

In both versions a factor outside the small set with exponent
through $.034$ would work by adjoining an entire endpoint
from a different slot. Hence every larger variable left has
exponent above $.034$. All Möbius variables are small by
(15). In the six-slot version the remaining sum therefore
has a combined Möbius product $\ll X^{.01996}$ and only
ordinary integer variables with constant or logarithmic
base weights beyond the small set, still subject to the
separated twists and the original cuts.

## 7. A smooth form of the remaining problem

One can also limit how fast the weights on the ordinary
integers oscillate. For the six original prime intervals
smooth the endpoints over relative width $X^{-.0133}$,
before expanding the primality restrictions. Telescope the
six changes one at a time in the inverse sum. Each difference
is supported on an interval of relative length
$O(X^{-.0133})$ in one slot. Keep this slot outside and
put an unaffected whole endpoint inside, so $W=P$.
By the same support argument as for proper powers the
repeated term now has exponent at most
$$
          1.00651-.0133/2=.99986 .
$$
The other two costs already save a power at $W=P$. This
justifies the smoothing at the required precision.

In log coordinates the new smooth interval functions have
Fourier transforms of $L^1$ norm $O(\log X)$ by the argument
after (15). For every fixed $j\ge1$ their $j$th derivatives
have $L^1$ norm $O_j(X^{.0133(j-1)})$.
Thus frequencies beyond $X^{.0134}$ give arbitrarily large
power savings by integration by parts. The Fourier parameters
of the smooth amplitude in (14) can first be restricted to
$X^{.00001}$ by the same reasoning. Their rescaling by
$1/\lambda\ll X^{.003}$ stays well within this allowance.

Use smooth dyadic partitions on the unrestricted factors
in (15). We have reduced the remaining analytic problem to
blocks with the following simultaneous properties.

1. The small factors have product $\ll X^{.01996}$ and
   contain all the Möbius weights.
2. Each slot contains **one to five** ordinary variables,
   each of exponent above $.039$. Indeed any piece in
   $(.034,.039]$ works together with an entire $\ell$ or
   $\ell'$ slot distinct from its own. Their sum lies
   between $.2269$ and $.239$, within (16) up to bounded
   rescalings. Now six ordinary pieces exceed $.206$, and
   the small product cannot fill even the shortest slot.
3. On each ordinary variable $z_0$ the weight is a smooth
   dyadic cutoff times a character of modulus dividing
   $2hr$, a twist $z_0^{it}$ with $|t|\ll X^{.0134}$ and
   possibly $\log z_0$. The small variables may be fixed
   before estimating these sums. The coprimality condition
   of (2) is still present.

There is a useful exact test on the ordinary variables
alone. If a subset of their exponents has sum $w$ in
$$
                 [x+\alpha-s,\ x+.034], \tag{18}
$$
then this block was already covered. If $w<x+\alpha$, append
small factors until first crossing, as in Section 6. Conversely
a successful selection in (16) gives such a subset by deleting
its small factors. Therefore in a remaining block **every**
subset of the ordinary variables avoids (18).

### A limit of this argument

At the largest labels choose the six slot exponents
$(.206,.206,.202,.202,.200,.200)$. Give each slot one
small piece in the respective list
$$
       (.00665,.00665,.00265,.00265,.00064,.00064)
$$
and one ordinary piece making up the difference.
Here $s=.01988$. One ordinary piece even with **all** small
pieces has exponent at most $.19936+.01988=.21924$, while
two ordinary pieces already exceed $.2401$. Hence even the
wider window (12) misses this block. These are scale
parameters for the factor expansion, with no assertion of
a lower bound on the resulting signed sum.

The simplest unresolved case has just the six whole scales
and no small pieces. There the old diagonal cost is still
$X^{1.0065}$ at the corner. This is a limitation of the
regrouping proof. The smooth description above suggests
trying completion in two ordinary factors before enlarging
the outer square.

More precisely, it would suffice on the remaining blocks to
improve the bound $YZF/\sqrt{PF}$ for the repeated part of
(11) at $W=P$ by $X^{.0066}$ in the **original sum**, leaving
the other two bounds unchanged. Indeed the largest resulting
exponent is at most $1.00651-.0066=.99991$. Equivalently a
sufficient uniform target on these blocks is
$$
 \frac{|\mathcal S|}{YZF}
  \ll X^{o(1)}\left[
     \frac{X^{-.0066}}{\sqrt{PF}}+
     X^{.991-\mathcal B}\right]. \tag{19}
$$
This formulation refers to the signed sum before (4).
The repeated part inside the enlarged square itself cannot
satisfy that improvement for arbitrary bounded coefficients.
The target is open even for the smooth rounding problem.

The [two-variable completion](DUAL_WINDOWS.md) proves the
saving in (19) on narrow regions of the completed sum.
Its [mean-square argument](DUAL_WINDOWS.md#6-consequences-for-actual-fourier-parameters)
also bounds the contribution from large products of the
interval parameters. Both results leave the case of small
fixed twists and dual coordinates of order one open.

## 8. Verification

[JointFactors.lean](BitstringSieve/JointFactors.lean) contains
21 proofs covering the finite colouring count, common inverse,
phase and collision identities, the convolution polynomial,
first crossings and exponent inequalities including the
adaptive cutoff. The analytic estimates, prime expansion
and their application to the smooth error are outside Lean.
[Independent checks](checks/test_joint_factors.py) exercise
the identities, finite completion, level multiplicities,
convolution, short-step separation, exact rational budgets
and the examples above.
