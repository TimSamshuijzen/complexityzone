# One and two columns from the sum

This research note concerns the full prime multiset grid. It proposes analytic proofs of Theorems 1 and 2 below. The [Lean project](README.md#one-and-two-columns-from-the-sum) verifies the finite arguments, the prime number theorem in fixed progressions, several Fourier bounds and the deductions from the remaining estimates. The proposed proofs of the estimates on the major and minor arcs have not been independently reviewed or fully formalized. Neither theorem gives a lower bound for the number of new twin primes.

For the correspondence between the mathematical estimates and the Lean hypotheses, see [§9](#9-lean-formalization).

## What the two distances measure

An entry of $C(r,k)$ has $k$ prime factors with multiplicity and largest prime factor $p_r$. In a representation $A+B=n$ in that cell, put $g=\gcd(A,B)$. The distance is $d=k-\Omega(g)$. The row of $g$ is still $r$, since both summands are divisible by $p_r$.

The proof of [`gcdCount_eq_hits`](Multisets/GcdSums.lean) shows that distance one occurs precisely when $n/p_r$ has a prime divisor $t$ with $t-2$ prime. At distance two, each of $A/g,B/g,n/g$ has two prime factors. We will use the identity

$$
st=2a+bc,\qquad s,t,a,b,c\ \text{prime}.
\tag{1}
$$

For large odd primes $s,t$, if $a=s$, equation (1) says $bc=s(t-2)$. This is possible exactly when $t-2$ is prime. In that case the common factor $s$ cancels and the distance is one. If $a\notin\{s,t\}$, the gcd of $2a$ and $bc$ is 1, since any common prime would divide $st$. This gives distance two as soon as $st\mid n/p_r$ and all the primes are at most $p_r$. Take $g=n/(st)$ and multiply (1) by $g$.

## Results

**Theorem 1.** Fix $0<\eta<1/2$ and $0<\delta<1/33$. Write $L=\log x$ and $H=x^{1-\delta}$. For every fixed $D>0$, all but $O_{\eta,\delta,D}(x^2/L^D)$ ordered prime pairs

$$
\eta x\le s,t\le (1-\eta)x
$$

have $\gg_{\eta,\delta} H/L^3$ solutions to (1), with $H\le a-s\le 3H$, $a\ne t$, and $b/x,c/x$ in a fixed compact subinterval of $(0,1)$. Interchanging $b,c$ counts at most twice. In particular, for every $\varepsilon>0$ one may impose $0<a-s\le x^{32/33+\varepsilon}$ by choosing $\delta$ sufficiently close to $1/33$.

The interval for $a$ can also be placed below $s$ by using $(u-2H,u-H]$ for a bin $(u,u+H]$ in §2. Neither conclusion forces the value at the center. For example, $11\cdot17=2\cdot13+7\cdot23$ has $a-s=2$ and neither 9 nor 15 is prime.

**Theorem 2.** Let $F_r^{(2)}$ be the fraction of $C(r,r)$ with no representation at distance **exactly** two. Then

$$
F_r^{(2)}=4^{-r+o(r)}.
\tag{2}
$$

The same exponential rate holds for the fraction with neither distance one nor distance two. Even conditional on failure at distance one, the probability of failure at distance two tends to zero exponentially. The proof of (2) only needs a version with a fixed relative width, which has a shorter proof in §6.

**Consequence for the conjecture.** Let $d_{\min}$ be the least distance of any representation, with value $\infty$ when there is none. Write $F_r$ for the project's distance-one failure fraction. Then

$$
0\le F_r-\Pr(d_{\min}=2)=\Pr(d_{\min}>2)=4^{-r+o(r)}.
$$

If there are finitely many twin pairs, say $T$, the limiting probabilities of $d_{\min}=1,2$ are respectively $1-2^{-T}$ and $2^{-T}$ by the project's theorem `zeroFraction_finite_limit`. If infinitely many exist they are $1,0$. Thus the entire unresolved mass is at distance two, up to the stated error.

## 1. Proof of the grid estimate

Set $x=p_r$. On the first $r$ primes, join distinct $s,t$ if there exists a solution of (1) with all factors at most $x$ and $a\notin\{s,t\}$. By Theorem 1 and the prime number theorem, the number of missing edges in the interval $[\eta x,(1-\eta)x]$ is $o_\eta(r^2)$. At most $(2\eta+o(1))r$ primes are outside this interval. Letting $\eta$ decrease to zero, the entire graph has $o(r^2)$ missing edges. Its largest independent set therefore has size $j_r=o(r)$.

For an entry with no distance-two representation, the prime support of $n/p_r$ is independent. A support of size $j$ has $\binom{r-2}{j-1}$ choices of positive multiplicities summing to $r-1$. Consequently there are at most

$$
\sum_{1\le j\le j_r}\binom rj\binom{r-2}{j-1}=\exp(o(r))
$$

such entries, using $\binom rj\le (er/j)^j$. There is at least one entry with no representation at any distance, the least entry $p_r2^{r-1}$. The denominator is $\binom{2r-2}{r-1}=4^{r+o(r)}$, proving both exponential rates.

For a first conditional estimate, every prime $t>5$ with $t\equiv2\bmod 3$ has $3\mid t-2$ and $t-2>3$. There are $(1/2+o(1))r$ such primes by the prime number theorem in progressions. Restricting the free multiset to these primes alone gives at least $2^{(1/2+o(1))r}$ entries with no distance-one representation. Indeed choose an arbitrary subset excluding one reserved prime, then fill the remaining slots with the reserved prime. The numerator for joint failure is $\exp(o(r))$.

In fact the conditional failure rate is also $4^{-r+o(r)}$. For a fixed finite set $P$ of odd primes, a sufficiently large twin upper prime must avoid the residue 2 modulo each $\ell\in P$ in addition to being a unit. The prime number theorem for the fixed modulus $\prod_{\ell\in P}\ell$ gives

$$
\limsup_{r\to\infty}\frac{T_r}{r}
\le\prod_{\ell\in P}\left(1-\frac1{\ell-1}\right).
$$

The product tends to zero as $P$ exhausts the odd primes, since the reciprocal prime sum diverges. Thus $T_r=o(r)$ and the number of multisets on the $r-T_r$ allowed primes is $\binom{2r-2-T_r}{r-1}=4^{r+o(r)}$. Dividing the joint failure count by this number proves the claim.

## 2. Analytic setup and minor arcs

Throughout, $e(z)=\exp(2\pi i z)$. Take a nonnegative smooth weight $w$ compactly supported in $(0,1)$, positive on $[\eta,1-\eta]$. Write

$$
B(\alpha)=\sum_{b,c\ \mathrm{prime}} w(b/x)w(c/x)\log b\log c\, e(\alpha bc),\qquad
W(y)=\int_0^\infty w(v)w(y/v)\,\frac{dv}{v}.
$$

$W$ is smooth and bounded below by a positive constant on $[\eta^2,(1-\eta)^2]$, by taking $v$ near $\sqrt y$. For a bin $u<s\le u+H$ of a translated partition of the line, take $I_s=(u+2H,u+3H]$ and set

$$
A_s(\alpha)=\sum_{a\in I_s\ \mathrm{prime}}\log a\, e(2a\alpha).
$$

We are estimating the coefficient at $st$ of $A_sB$. It is a nonnegative weighted count for (1). We will choose a translation of the partition that can depend on $x$ and $D$. For all but $O_D(x^2 L^{-D})$ prime pairs the coefficient will equal

$$
H W(st/x^2)\left(2\prod_{\ell>2\ \mathrm{prime}}
\left(1-\frac{1}{(\ell-1)^2}\right)+o(1)\right).
\tag{3}
$$

There are at most two ordered factorizations when $a=t$, so discarding them costs $O(L^3)$. This proves Theorem 1 since an individual weight is $O(L^3)$.

Choose constants

$$
3\delta<\kappa<1/11,\qquad
3\kappa<2\lambda<1/2-5\kappa/2.
\tag{4}
$$

Put $Q=x^\kappa$, $\Delta=Q/x$. Use a smooth cutoff $\psi$ equal to 1 on $[-1,1]$, supported in $[-2,2]$, and bounded between 0 and 1. The major arcs have weights $\psi((\alpha-d/q)/\Delta)$ at all reduced fractions $d/q$ with $q\le Q$, on the circle. Their supports are disjoint for large $x$. Use the complementary weight on the minor arcs.

On the minor arcs, Dirichlet approximation applied to $2\alpha$ with denominator bound $\lceil 2x/Q\rceil$ gives a reduced fraction with denominator $m>Q/2$. Otherwise halving that fraction places $\alpha$ in the region of weight 1. Thus $Q/2<m\le 3x/Q$. The [Vinogradov estimate in Theorem 5.3 of Zorin-Kranich](https://arxiv.org/pdf/1403.4085#page=12) applied to the two endpoints, subtracting prime powers, gives $|A_s|\ll x^{1-\kappa/2}L^4$. Unique factorization gives $\int_0^1 |B|^2\ll x^2L^4$.

Within each bin the $A_s$ are identical and $st$ occurs at most twice. By Parseval, summing over $O(x^\delta)$ bins, the sum of squared minor-arc errors is

$$
\ll x^{4+\delta-\kappa}L^{12}\ll_D x^2 H^2 L^{-D}
$$

for every fixed $D$, by (4). This bound holds for every translation of the bins.

## 3. Mellin estimates for the prime factors

For each primitive character $\chi$ of conductor $f\le Q$, including conductor 1, set

$$
P_\chi(v)=\sum_{p\ \mathrm{prime}}w(p/x)\log p\ \chi(p)(p/x)^{-iv},
\qquad T=CxQ
$$

with $C$ a sufficiently large fixed constant. An induced character modulo $q\le Q$ has the same sum because the primes in the support exceed $Q$. Call $v$ large for $\chi$ if $|P_\chi(v)|\ge V=x^{1-\lambda}$. Let $\mathcal L_\chi$ denote those $v$ in $[-T,T]$. We need the bounds

$$
\sum_\chi\int_{\mathcal L_\chi}|P_\chi|^2\,dv\ll x^2L^4,\qquad
\sum_\chi\int_{[-T,T]\setminus\mathcal L_\chi}|P_\chi|^4\,dv
\ll x^{4+3\kappa-2\lambda}L^3.
\tag{5}
$$

All sums in (5) are over primitive characters. For the second bound use $|P_\chi|^2<V^2$ for two factors. Integrating the other two by expanding the square gives $\ll (T+xL)xL^2$ per character, since $|\log(n/m)|\gg|n-m|/x$ on the support. There are $O(Q^2)$ characters.

Here are details for the first bound. Select points $(\chi_j,v_j)$ where the sum is large, separated by at least 1 for each fixed character. Use the vectors $(\chi_j(n)(n/x)^{-iv_j})_{n\asymp x}$ on the integer interval containing the fixed support. Their mutual inner products are bounded by

$$
\ll \mathbf 1_{\chi_j=\chi_k}\frac{x}{1+|v_j-v_k|}
       +x^{1/2+5\kappa/2}.
\tag{6}
$$

To see this, the product $\chi_j\overline{\chi_k}$ has period $m\le Q^2$ and has mean zero unless the primitive characters coincide. For $z=|v_j-v_k|\le\sqrt x$, summation by parts after removing the period mean costs $O(m(1+z))$. The mean term is bounded by the integral of the oscillating power plus $O(1+z)$, giving $O(x/(1+z)+1+z)$. For $\sqrt x<z\le c x/m$, sum on the $m$ progressions. The derivative of the phase in cycles is monotone, of size $\asymp mz/x$, and stays below $1/2$ for small enough $c$. The first derivative bound gives $O(x/z)$ in total. For $z>c x/m$ the [second derivative bound](https://people.math.harvard.edu/~elkies/M259.06/vdc.pdf) gives $O(m\sqrt z+x/\sqrt z)$ in total. These estimates give (6) since $z\le 2T$.

If there are $J$ samples, the Gram matrix has absolute row sums $\ll xL+J x^{1/2+5\kappa/2}$. Applying the resulting operator norm bound to the prime weights of squared norm $O(xL^2)$ gives

$$
JV^2\le\sum_j|P_{\chi_j}(v_j)|^2
\ll x^2L^3+Jx^{3/2+5\kappa/2}L^2.
$$

By (4) the last term is $o(JV^2)$, so the sum of squares is $\ll x^2L^3$. Integrating over translates of the unit lattice gives the first assertion of (5).

For $f\le L^B$ there is also a uniform approximation for any fixed $A,B$,

$$
P_\chi(v)=\mathbf 1_{f=1} x U(v)+O_{A,B}(xL^{-A}),
\quad U(v)=\int_0^\infty w(y)y^{-iv}\,dy,\qquad |v|\le T.
\tag{7}
$$

For $|v|\le L^M$ this follows by partial summation from [Siegel–Walfisz, Theorem 5.4](https://arxiv.org/pdf/1403.4085#page=12) with arbitrarily many powers saved. For $L^M\le |v|\le T$ use [Matomäki, Radziwiłł and Tao, §2.4, (29) and Lemmas 2.6–2.7](https://arxiv.org/pdf/1707.01315#page=19). They establish (29) for the von Mangoldt function. Apply it in residue classes with extra logarithmic savings to cover the sum over classes, taking $M$ sufficiently large. Partial summation removes $n^{-1/2}$ and inserts $w(n/x)$, at cost $O(\sqrt x)$, and prime powers cost $O(\sqrt x L^2)$. The smooth transform $U$ is rapidly decreasing.

Consequently, for each fixed $A,B$,

$$
\sum_{f\le L^B}\ \sum_{\chi\ \mathrm{primitive}\bmod f}
\int_{-T}^T |P_\chi(v)^2-\mathbf 1_{f=1}x^2 U(v)^2|^2\,dv
\ll_{A,B}x^4 L^{-A}.
\tag{8}
$$

Indeed on $\mathcal L_\chi$ use (7) for the difference and the first part of (5) for the sum factor, together with $\int |U|^2\ll 1$. On its complement, the second part of (5) handles $P_\chi^2$. There the possible main term $xU$ has supremum $\le V+O_{A',B}(xL^{-A'})$ by (7), so its fourth moment also saves arbitrary logarithms using its second moment. One chooses $A'$ as large as needed.

## 4. Reconstructing the product sum on the arcs

For $\chi\bmod q$ let $\chi^*$ denote its primitive character of conductor $f$. Write $\tau_q(\bar\chi)=\sum_{d\bmod q}^*\bar\chi(d)e(d/q)$, where the star restricts to units. For $|\beta|\le 2\Delta$ the exact expansion is

$$
B(d/q+\beta)=
\sum_{\chi\bmod q}\frac{\tau_q(\bar\chi)}{\phi(q)}\chi(d)
 \sum_{b,c} w(b/x)w(c/x)\log b\log c\,\chi(bc)e(\beta bc)
\tag{9}
$$

for $(d,q)=1$, with $b,c$ prime. The Gauss sum has absolute value $\le\sqrt f$. Indeed, including the coprimality condition by Möbius inversion leaves only the divisor $q/f$ of $q$ when this divisor is coprime to $f$, and gives zero otherwise. The remaining primitive sum has modulus $\sqrt f$ by additive orthogonality and primitivity. In particular for the principal character the sum is $\mu(q)$.

Take $\rho$ smooth, compactly supported in $(0,\infty)$ and equal to one on the support of $W$. In the inner sum of (9) replace the weighted point masses at $y=bc$ by the density

$$
\frac{\rho(y/x^2)}{2\pi y}
\int_{-T}^T P_{\chi^*}(v)^2(y/x^2)^{iv}\,dv.
\tag{10}
$$

This costs $O_N(x^{-N})$ for every fixed $N$ in the integral against $e(\beta y)$. Indeed the Fourier transform in $z=\log(y/x^2)$ of the test function $\rho(e^z)e(\beta x^2e^z)$ is $O_j(|v|^{-j})$ outside $[-T,T]$ by repeated integration by parts. The phase derivative has magnitude $\gg |v|$ there for sufficiently large $C$, and the higher derivatives are $O(|v|)$. Inside the integral (10) is ordinary Fourier inversion of the measure against that test function.

For a replacement error $E_{\chi^*}(v)$ in $P_{\chi^*}(v)^2$, Plancherel first in $y$, then in $\log(y/x^2)$, bounds the squared $L^2(d\beta)$ error for the inner transform by

$$
\ll x^{-2}\int_{-T}^T |E_{\chi^*}(v)|^2\,dv.
$$

Summing the squared error over $d$ for each $q$ by character orthogonality introduces the factors $|\tau_q(\bar\chi)|^2/\phi(q)\le f/\phi(q)$. The total for all inductions of one primitive character is $O(L^2)$ since $\sum_{q\le Q,\ f\mid q} f/\phi(q)\ll L^2$. Here and below $q/\phi(q)\ll\log(2q)$ suffices. The disjoint cutoffs preserve the bound.

Put $R=L^B$, with $B$ a large fixed constant to be chosen. For $q\le R$ replace $P_{\chi^*}^2$ by its main term in (8). For $R<q\le Q$ retain only $v\in\mathcal L_{\chi^*}$ in (10). By (5), (8) and (4), the discarded part of the total major-arc function of $\alpha$ has squared norm $\ll_{A,B}x^2L^{-A}$ for any fixed $A$.

**The moving interval.** Write $e_m$ for the Fourier coefficients of this discarded function. Its contribution to the count for a pair $s,t$ is

$$
\sum_{a\in I_s\ \mathrm{prime}}\log a\ e_{s(t-2)-2(a-s)}.
$$

For fixed integer $h=a-s$, the map $(s,t)\mapsto s(t-2)-2h$ has multiplicity at most two. Indeed the shifted-back positive integer is at most $x^2$, hence has at most two distinct prime divisors $\ge\eta x$ for large $x$, and $t$ is determined by $s$. Cauchy–Schwarz in $h$ and Parseval therefore bound the total squared error by $\ll H^2 L^2\sum_m|e_m|^2\ll_{A,B}H^2 x^2 L^{-A}$, increasing the input exponent. This step avoids losing a factor equal to the number of bins.

### The terms with $q\le R$

Under the main-term replacement, extending the $U$ integral to the real line has negligible cost. Mellin inversion gives precisely the density $W(y/x^2)$, since $U(v)^2=\int W(y)y^{-iv}\,dy$. The sum (9) now has factor $\mu(q)/\phi(q)$. Let

$$
K(z)=\int_{\mathbb R}\psi(\beta/\Delta)e(-\beta z)\,d\beta
$$

so $\int K=1$, $\int|K|\ll1$ and $\int |zK(z)|\,dz\ll 1/\Delta$. The coefficient at $m=st-2a$ from the arc is the density convolved with $K$ at $m$, times $e(-dm/q)\mu(q)/\phi(q)$. The convolution is $W(st/x^2)+O(1/x)$ uniformly, since $a\ll x$. This error is negligible even after summing all the small arcs and $a$.

To average the prime $a$ in its interval use [Koukoulopoulos, Theorem 1.2](https://arxiv.org/pdf/1405.6592#page=3). Let $E(y,H;q)$ denote the largest absolute error from $H/\phi(q)$ in the sum of $\log a$ over primes of any reduced residue class in $(y,y+H]$. The theorem, applied on finitely many dyadic intervals comparable to $x$, gives

$$
\int_{\eta x/2}^{2x} \sum_{q\le R} E(y,H;q)\,dy\ll_{A,B,\eta} Hx L^{-A}.
$$

Its hypotheses hold since $H=x^{1-\delta}$, $\delta<1/33$, and $R$ is polylogarithmic. Averaging the bin translation over $[0,H)$, there is a choice with the sum of these errors over the left endpoints of the relevant $I_s$ (once per bin) and $q\le R$ at most $O_{A,B}(xL^{-A})$. Each bin has $O(H)$ possible anchors and $O(x)$ possible partners. Replacing the sums over primes $a$ by uniform sums on reduced residues thus costs $\ll_{A,B}Hx^2 L^{-A}$ in total absolute error, because the number of small moduli, numerators and residues costs only fixed powers of $L$, absorbed by increasing the input exponent.

Let $q'=q/(q,2)$. Averaging $e(2da/q)$ over reduced classes gives $\mu(q')/\phi(q')$. Summing $e(-dst/q)$ over $d$ gives $\mu(q)$ since $(st,q)=1$. This gives the main term

$$
H W(st/x^2)\sum_{q\le R}
\frac{\mu(q)^2}{\phi(q)}\frac{\mu(q')}{\phi(q')}.
$$

The absolutely convergent series has local factor 2 at 2 and $1-1/(\ell-1)^2$ at each odd prime $\ell$. It gives the positive constant in (3).

## 5. The remaining large values for $R<q\le Q$

We must account for the retained terms in (10). A large value for one primitive character can occur again at its induced moduli. Treat all these moduli together.

Fix $\chi^*$ of conductor $f$, $v\in\mathcal L_{\chi^*}$, and the convolution variable $z$. For each multiple $q$ of $f$ let $\chi_q$ be the induced character. Define

$$
D_f(m)=
\sum_{\substack{R<q\le Q\\ f\mid q}}
 \frac{\tau_q(\overline{\chi_q})}{\phi(q)}
 \sum_{d\bmod q}^*\chi_q(d)e(-dm/q),
\qquad
G_v(y)=\rho(y/x^2)\frac{x^2}{y}(y/x^2)^{iv}.
$$

The dependence of $D_f$ on $\chi^*$ is understood. The quantity to bound for fixed $s$ is

$$
J(t)=\sum_{a\in I_s\ \mathrm{prime}}\log a\ D_f(st-2a)G_v(st-2a-z).
$$

It will be integrated against $K(z)\,dz$ and $P_{\chi^*}(v)^2\,dv/(2\pi x^2)$. We can restrict to $|z|\le x$, since $\Delta x=Q$ is a fixed positive power and $K$ decays rapidly outside its scale. All other factors have at most polynomial size. The function $G_v$ is bounded independently of $v$.

Divide the $t$ range into blocks of length $M=\lfloor x^{1/3}\rfloor$, permitting the last block to be shorter. In one block starting at $t_0$ factor out the unit scalar $(st/x^2)^{iv}$ from $G_v$. In the remaining expression replace $t$ by $t_0$. This costs $O(MQ/x)$ per weight, because

$$
\left|\frac{d}{dt}\log\left(1-\frac{2a+z}{st}\right)\right|\ll x^{-2},
\qquad |v|\le CxQ,
$$

and the nonoscillating factor has derivative $O(1/x)$. Trivially $|D_f|\le Q^{3/2}$. The resulting pointwise error in $J$ is $\ll HL M Q^{5/2}/x$, which saves a fixed power of $x$ by (4).

After this replacement the summand weights $u_a$ apart from $D_f$ are independent of $t$ and bounded by $O(L)$. The phases in $t$ have distinct frequencies $-ds/q\bmod 1$, separated by at least $Q^{-2}$ since $s$ is prime and exceeds $Q$. Their squared coefficient sum is

$$
\begin{aligned}
&\le \sum_{\substack{R<q\le Q\\f\mid q}}
\frac{f}{\phi(q)^2}\sum_{d\bmod q}
\left|\sum_a u_a e(2da/q)\right|^2\\
&\ll H^2 L^2 \sum_{\substack{q>R,\ q\le Q\\ f\mid q}}
\frac{f}{\phi(q)^2}
\ll H^2 L^4/R.
\end{aligned}
$$

For the first estimate, orthogonality leaves pairs with $q\mid 2(a-a')$, giving at most $O(H^2)$ after including the factor $q$, since $H\ge Q$. For the second, $\sum_{q>R,\ f\mid q} f/q^2\ll 1/R$ uniformly in $f$.

Summing the square over all integers $t$ in a block costs a factor $O(M+Q^2\log(2Q))=O(M)$ multiplying this squared coefficient sum. Indeed the geometric progression bound and the separation bound give this absolute row sum for the Gram matrix. Cauchy–Schwarz and summation over the blocks give, for some $\gamma>0$,

$$
\sum_{t\ \mathrm{prime}}|J(t)|\ll xH(L^2/\sqrt R+x^{-\gamma}).
$$

This is uniform in $s,\chi^*,v,z$ in the stated ranges. Summing over $s$, integrating in $z$ with $\|K\|_1\ll1$, and using the first bound of (5) with the normalization $1/(2\pi x^2)$, the total absolute contribution of all retained terms is

$$
\ll x^2H L^4(L^2/\sqrt R+x^{-\gamma}).
$$

For any prescribed $D$, take $B$ sufficiently large. The absolute errors are then $\ll_D x^2 H L^{-D-2}$, and the squared errors are $\ll_D x^2H^2 L^{-D-3}$. Thus all but $O_D(x^2 L^{-D})$ pairs have combined error $O(H/L)$ apart from the uniformly vanishing tail of the singular series. This proves (3).

## 6. Shorter proof of the estimate needed for Theorem 2

Here one can use **one fixed interval** for $a$, say $(\eta x/4,\eta x/2]$. It is disjoint from the range for $s,t$. No control over $a-s$ is needed for the graph argument. The following proof bypasses the large-value bound (6), the estimate in §5 and any theorem on primes in short intervals.

Use §2 with $H$ now the length of this interval and $Q=L^B$, $\Delta=Q/x$. There is just one sum $A$. For any prescribed logarithmic saving in the minor-arc mean square choose $B$ large enough, by the same Dirichlet approximation and Parseval argument. On the major arcs use (7) for all characters, with $T=CxQ$. Here the elementary mean-square bound in §3 gives $\int_{-T}^T |P_\chi|^2\ll x^2 L^{B+3}$. Thus (7) alone gives (8) with arbitrary savings by bounding the difference factor in supremum norm and the sum factor in mean square.

Apply (9)–(10) and the two Plancherel bounds to all $q\le Q$. The discarded $B$ has squared norm $O_A(x^2 L^{-A})$ for arbitrary $A$, which is sufficient since $|A(\alpha)|\ll xL$. In the main term the full-interval Siegel–Walfisz theorem handles every $q\le Q$ directly. The same positive singular series gives (3) with the fixed interval length in place of $H$. This proves that the number of missing edges in the interior is $O_{\eta,D}(x^2L^{-D})$ for every fixed $D$, as required in §1.

## 7. Exact finite check

The accompanying script [check_grid.py](check_grid.py) uses **all** primitive equations $u+v=w$ with two prime factors on each side and $\gcd(u,v)=1$. This includes even $w$. An unordered pair of primes, allowing repetitions, is forbidden in a multiset avoiding distance two exactly if its product occurs as $w$. The recursion counts nondecreasing multisets avoiding these pairs. In rows 3 through 7 it also checks the results against enumeration of every pair of entries in the actual diagonal cell.

| Row | Cell size | No distance one | No distance two | Neither |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 924 | 84 | 84 | 34 |
| 9 | 12,870 | 495 | 170 | 26 |
| 10 | 48,620 | 2,002 | 164 | 39 |
| 12 | 705,432 | 12,376 | 318 | 103 |
| 16 | 155,117,520 | 1,307,504 | 2,130 | 150 |
| 20 | 35,345,263,800 | 141,120,525 | 4,109 | 488 |

For a concrete entry in row 9 take $g=23\cdot 2^6$. Then $26g+161g=187g$ is a distance-two relation in $C(9,9)$. The free factors of $187g$ are six twos, 11 and 17. None is the upper prime of a twin pair, so this entry has no distance-one representation.

## 8. What would be needed at the center

The restriction $a=s$ converts a generic product $st-2a$ into $s(t-2)$ with a known divisor. In the proof above, one prescribed prime $a$ contributes at most $O(L^3)$ to the weighted count, even at this special value. This is smaller than the allowed error $H/L^A$ for every fixed $A$. Adding or deleting the central term in a window containing it cannot be detected by such estimates.

There is also a concrete change in the proof of §5. The bound for the squared coefficient sum uses $H\ge Q$. For a single shift the sum over $d\bmod q$ of the squared modulus of its exponential sum equals $q$ times its squared weight. This removes the saving used to sum over induced moduli. Reaching the center needs a way of using the known factor $s$ while distinguishing primality of the remaining factor $t-2$. The results above leave that distinction open.

There is a large family where proximity and exact equality can be separated rigorously. Restrict both $s$ and $t$ in Theorem 1 to primes congruent to 2 modulo 3. By the prime number theorem in progressions their ordered pairs number

$$
\left(\frac{(1-2\eta)^2}{4}+o(1)\right)\frac{x^2}{\log^2 x}.
$$

Taking $D>2$ leaves almost every pair in this family with the stated approximations. Yet once $s,t>5$, both $s-2$ and $t-2$ are composite. Neither choice of which factor to cancel can work. Even the positive main term (3) therefore holds on a family of positive relative density where the desired central terms all vanish.

There is a stronger statement for the full row that requires no approximation estimate. Write $T_r$ for the number of upper twin primes at most $p_r$. By the two center equivalences, the number of ordered pairs for which **neither** center works is exactly $(r-T_r)^2$. The unconditional estimate $T_r=o(r)$ below gives limiting proportion one. The assertion that almost every such pair **also** has a nearby shift still depends on the moving-interval estimate.

## 9. Lean formalization

The default build checks transitive axiom dependencies. Every input in a theorem signature is a hypothesis of an implication. There are now unconditional proofs of `PrimeScaling` and `FixedResidues`. The two remaining inputs for the prime-product estimates are `CircleEstimates` and `FixedIntervalEstimate`. They give **alternative** routes to Theorem 2. Only the moving route gives Theorem 1 here.

### Prime counting and the fixed-modulus sieve

For $a$ a unit modulo a **fixed** $q$, [PrimeProgressions.lean](Multisets/PrimeProgressions.lean) applies the proved Wiener–Ikehara theorem in [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/426b540a86d5b4a103cec5528e68168ea172da66/PrimeNumberTheoremAnd/Wiener.lean#L2157) to the von Mangoldt function restricted to $a$. Mathlib provides the continuation of the Dirichlet series after subtracting the pole of residue $1/\phi(q)$. The Chebyshev bound follows by comparison with the unrestricted sum. [PrimeWeights.lean](Multisets/PrimeWeights.lean) removes higher prime powers by dominated convergence and splits the count at $x^\alpha$, then lets $\alpha$ increase to one. In particular `progression_count` states

$$
\frac{\log x}{x}\#\{p\le x:p\text{ prime},\ p\equiv a\bmod q\}\longrightarrow\frac1{\phi(q)}.
$$

Taking $q=1$ gives the ordinary prime number theorem. Evaluating at fixed multiples of the row prime gives `primeScaling`, the limit $\pi(yp_r)\log(p_r)/p_r\to y$ for each fixed $y>0$.

[PrimeIntervals.lean](Multisets/PrimeIntervals.lean) gives a limited extension to growing moduli. For any fixed $0<\alpha<\beta$, there is a function $R(x)\to\infty$ such that for every natural $D$, eventually

$$
\max_{q\le R(x)}\ \max_{(a,q)=1}
\left|\frac{1}{x}\sum_{\substack{\alpha x<p\le\beta x\\p\equiv a\bmod q}}\log p
-\frac{\beta-\alpha}{\phi(q)}\right|<\frac{1}{R(x)^D}.
$$

Here $q$ is positive and the sum runs over primes. For each fixed $k>0$ the bound $k^{-k}$ is eventually valid simultaneously for the finitely many moduli through $k$ and their reduced classes. Take the largest admissible $k\le\lfloor x\rfloor$, allowing zero as a fallback. Every fixed $k$ eventually qualifies, so this maximum tends to infinity. This is `intervalUniform_growing`. It gives **no lower bound** on the growth of $R$. In particular it does not supply $R=L^B$ or errors $O_A(L^{-A})$ in §6.

[FixedResidues.lean](Multisets/FixedResidues.lean) counts primes $t\equiv 2\bmod q$ with $\ell\nmid t-2$ for every $\ell$ in a finite set $P$ of odd primes, with $q$ odd and coprime to every member of $P$. When inserting another such prime $p$, the excluded terms are counted by the same problem with modulus $qp$. Induction gives the limiting fraction

$$
\frac1{\phi(q)}\prod_{\ell\in P}\left(1-\frac1{\ell-1}\right).
$$

For $q=1$ this proves `fixedResidues`. [Residues.lean](Multisets/Residues.lean) bounds the finite exceptional set and uses divergence of the sum of prime reciprocals. The result is `sparseTwins`, or $T_r/r\to0$. Consequently `zeroFraction_log_limit` gives $\log F_r/r\to0$ for the distance-one failure fraction. This does not decide whether $F_r$ tends to zero.

### Counting the exceptional entries

[SupportBound.lean](Multisets/SupportBound.lean) gives a slightly different proof of §1. In the free factors of an entry, mark the distinct primes other than 2. There are $r-1$ possible marks. If the count is $j$ and the entry fails at distance two, all $j^2$ ordered pairs of marks belong to the missing set, where we include the diagonal by convention. The exact frequency of $j$ marks is $\binom{r-1}j^2$ by `diagonal_layer`. Thus with $B$ missing pairs and $d=\min(r-1,\lfloor\sqrt B\rfloor)$, for $0<z\le1$,

$$
|\mathrm{missTwo}(r)|\,z^{2d}
\le\sum_{j=0}^d \binom{r-1}j^2 z^{2j}
\le (1+z)^{2(r-1)}.
$$

Under $B=o(r^2)$, take logarithms, divide by $r$, then let $z$ decrease to zero. The least entry supplies a positive lower bound of 1 for both failure counts. [DiagonalRates.lean](Multisets/DiagonalRates.lean) and [DistanceLimits.lean](Multisets/DistanceLimits.lean) verify this argument, the corresponding denominator limits and the deductions about the minimum distance.

### Common Fourier and main-term estimates

[PrimeProfile.lean](Multisets/PrimeProfile.lean) uses a smooth bump $w$ supported in $[\eta/4,1-\eta/4]$ and equal to one on $[\eta/2,1-\eta/2]$. If $r_0=\sqrt y\in[\eta,1-\eta]$, both weights in $W(y)$ equal one for $r_0\le v\le r_0+\eta/2$. Integrating gives $W(y)\ge\eta/2$. For the singular constant $\mathfrak S$ in (3), the partial products satisfy

$$
2\prod_{2<p\le N+2}\left(1-\frac1{(p-1)^2}\right)
\ge 2\prod_{j=2}^{N+1}(1-j^{-2})
=\frac{N+2}{N+1}.
$$

They decrease to a limit $\mathfrak S\ge1$. This proves positivity and convergence of the Euler product. Identifying this constant in the evaluation of the major arcs is a separate step.

All norms below use probability Haar measure on $\mathbb R/\mathbb Z$. [PrimeFourier.lean](Multisets/PrimeFourier.lean) and [MovingCounts.lean](Multisets/MovingCounts.lean) identify the actual log-weighted prime counts with the coefficients of $AB$ and $A_sB$. Bessel's inequality and unique factorization give

$$
\|B\|_2^2\le 2\pi(x)^2L^4\le 2x^2L^4.
$$

Using the proved prime number theorem sharpens this to $8x^2L^2$ for all sufficiently large $x$. These estimates are unconditional.

### Fixed interval

Write $A$ for the polynomial with $a$ in $(\eta x/4,\eta x/2]$ and $M=(\eta/4)\mathfrak S W$. The bound $M\ge\eta^2/8$ holds on the interior. Let $S$ be the set `roughInterior` of integers $m$ with $m/x^2\in[\eta^2,(1-\eta)^2]$ and every prime divisor at least $\eta x$. For the Lean deduction from §6 it suffices to find a major-arc cutoff $\chi$ and a model $V$ satisfying the following three bounds for large $x$.

$$
\|(1-\chi)A\|_\infty\le x/L^4,\qquad
\|\chi B-V\|_2^2\le x^2/L^6,\qquad
\sup_{m\in S}\left|\widehat{AV}(m)-xM(m/x^2)\right|\le x/L^3.
$$

These bounds constitute `PrimeFourier.FixedArcBounds`. The [fixed-arc analysis](Fixed-arcs.md) proves the first and third inequalities together on the whole rough set, with exact coefficient interpolation. It characterizes the minimum possible middle error and proves all three bounds on sufficiently small sets of rough indices, including densely occupied short intervals. The scalar test now reduces to normalized signed real coefficients satisfying the [remaining inequalities](Fixed-arcs.md#exact-remaining-condition). **Controlling the middle error while fitting the full set remains open in Lean.**

[FixedArcs.lean](Multisets/FixedArcs.lean) decomposes $AB=(1-\chi)AB+A(\chi B-V)+AV$. For the three unnormalized errors, the sums of squares are bounded by $8,4,2$ times $x^4/L^6$, respectively. Here $\|A\|_\infty\le2x$ eventually and $|S|\le2x^2$. Thus `fixed_transfer` bounds the combined squared error by $42x^4/L^6$. After dividing each coefficient by $x$ this is at most $x^2/L^4$ eventually. This is precisely the bound in `FixedIntervalEstimate`. [FixedInterval.lean](Multisets/FixedInterval.lean) checks restriction to products of two interior primes, multiplicity at most two and conversion to graph density.

### Moving intervals

[MovingArcs.lean](Multisets/MovingArcs.lean) and [MovingCounts.lean](Multisets/MovingCounts.lean) prove the two energy estimates for §2 and §4.

* For $J$ distinct shift polynomials, if $\|(1-\chi)A_s\|_\infty\le U$ for each, the total minor-arc square error is at most $4JU^2x^2L^4$. This uses the multiplicity bound within each bin.
* A common discarded signal $E$ contributes at most $32 H^2 L^2\|E\|_2^2$ to the sum of squared errors when $H\ge1$, $\eta x>2$ and $(\eta x)^3>x^2$. The identity in §4 is proved by changing variables to $h=a-s$. For each $h$, three different first primes giving the same frequency would have product greater than $x^2$ and would all divide $s(t-2)\le x^2$. Each first prime determines its partner. This removes any factor $J$ from the common error.

[MovingTransfer.lean](Multisets/MovingTransfer.lean) states the remaining estimates as `PrimeFourier.MovingArcBounds`. Lean checks that every translation $\tau\in[0,H]$ gives admissible intervals and $J\le4x^\delta$. For an anchor $s$ use the bin with right endpoint $b=H\lceil(s+\tau)/H\rceil-\tau$ and take $I_s=(b+H,b+2H]$. Given $\eta,\delta,\kappa$ in the indicated ranges and any natural $D$, one must still find a translation, $\chi$ and a retained signal $V$ with $U\le Cx^{1-\kappa/2}L^4$ and

$$
\|\chi B-V\|_2^2\le x^2/L^{D+3},\qquad
\sum_{s,t}\left|\frac{\Re\widehat{A_sV}(st)}{H}
  -\mathfrak S W(st/x^2)\right|\le x^2/L^{D+1}.
$$

The sum runs over the interior prime pairs. These bounds **remain unproved in Lean**. The estimates for prime exponential sums in §2 and the uniform character sums, reconstruction and averaging in §§3–5 are the outstanding work on this route. The slowly growing cutoff above provides no such quantitative control.

`circle_of_arcs` proves that these bounds imply `CircleEstimates`. After division by $H$, the minor-arc squared error is at most $x^2 L^{13}/x^{\kappa-3\delta}$ eventually. The other two errors together cost at most $x^2/L^D$ in the mixed norm of `PrimeMoments`. [PrimeEstimates.lean](Multisets/PrimeEstimates.lean) and [PrimeCoverage.lean](Multisets/PrimeCoverage.lean) check the parameter range, exceptional set, removal of $a=t$, the $32/33+\varepsilon$ conclusion and conversion to graph density.

### Consequences for the diagonal

[AnalyticResults.lean](Multisets/AnalyticResults.lean) gives `rates_of_fixed` and `rates_of_circle` with one remaining input each. Either yields all three rates in Theorem 2, using `sparseTwins` for conditional failure. `noCenters_limit` proves the unconditional obstruction at the end of §8. Under `CircleEstimates`, `near_noCenters_limit` gives limiting density one for pairs that admit a close shift and neither center. The subfamily in [Obstruction.lean](Multisets/Obstruction.lean) with both primes above 5 and congruent to 2 modulo 3 has limiting density $1/4$ under the same hypothesis. In these whole-row statements $x=p_r$.
