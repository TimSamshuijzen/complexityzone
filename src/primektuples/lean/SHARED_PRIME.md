# Distinct trials sharing their smaller prime

Why was the centered count of distinct pairs in
[the row experiment](ALIGNMENT.md#6-the-remaining-question)
negative? There is a negative contribution even in the local
divisibility model. Its size, in the normalization of that
experiment **before division by total prime mass**, is
$$
 \boxed{\quad \mathcal B_{\rm loc}
          =-\left(\tfrac14+o(1)\right)\pi(P).\quad}            \tag{1}
$$
This is an average over the actual prime rows, with their actual
interval lengths and individual logarithmic weights. It amounts
to a deficit of one quarter per row in the limit. The calculation
allows a shrinking exponent strip. The main term comes from
excluding zero separation in an average of singular series.

We also prove a bound for **actual** prime pairs. No family
containing a vanishing fraction of the available separations,
measured as in Section 2, can carry a leading discrepancy. Even
the most favorable local coincidences obey this restriction.

The scale matters. The term in (1) is comparable in scale to the
number of rows and is $o(Z)$ on the scale of the mixed-pair problem.
The estimate needed for the primes is a one-sided bound on the
remaining signed correlation over a dense set of separations.
It is still open. Sections 2–5 are analytic arguments outside Lean.

## 1. The count and its local model

Use the [rows from the alignment study](ALIGNMENT.md#1-rows-and-the-main-statement).
Write $P=p_N$, $X=P^2$, $L=\log X$ and
$L^{-A}\le\delta=1-\alpha\le1/10$ with $A$ fixed. Use $h=2$ for
CP and $h=-2$ for PC.
A row is indexed by a prime $p$. It contains all integers $n\ge p$
with $pn\ge X/L^F$ and
$$
 p_j^2\le pn+\max(h,0)<p_{j+1}^2,\quad
 3\le j<N,\qquad p>p_j^\alpha .
$$
Take $F$ sufficiently large and fixed, in particular $F>24$.
Use only nonempty rows $I_p$ and set $H_p=|I_p|$. Both variables
lie between $X^{0.43}$ and $X^{0.57}$ for large $X$, and $p<P$.
Define
$$
 \begin{aligned}
 f_p(n)&=\mathbf1_{n,\ pn+h\ \mathrm{both\ prime}},\\
 \mathfrak S&=2\prod_{\ell>2}(1-(\ell-1)^{-2}),\qquad
 S_p=\mathfrak S\frac{p-1}{p-2},\\
 w_p(n)&=\frac{S_p}{\log n\log(pn+h)},\qquad
 N_p=\sum_{n\in I_p} f_p(n),\qquad W_p=\sum_{n\in I_p}w_p(n).
 \end{aligned}
$$
Products indexed by $\ell$ are over primes. The factor at $p$ in
$S_p$ is $p/(p-1)$ because the second form never vanishes there.
This uses the full singular series of the two linear forms. The
previous finite baseline used $S_v\,p/(p-1)$, where $S_v$ is the
twin series through $v$. The ratio of our new weight to it is
$(\mathfrak S/S_v)(1+1/(p(p-2)))$. With the asymptotic cutoff
of that study this changes the first and second moment tests by
$o(Z)$, since the ratio differs from one by less than any inverse
log power and $N_p/W_p\ll L^2$. The numerical change can be
visible. Throughout,
$$
 Z=\mathfrak S\sum_{c\ \mathrm{trial}}1/\log(c+h)
 \sim \sum_p W_p\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2 .
$$
Here the trials are the original composite trials, as in the
linked study. The small discarded initial segment is negligible.

### 1.1 Four local forms

Fix $p$ and a positive separation $d$. At $\ell$ let $a_\ell$
be the number of residues allowed by the two forms $n,pn+h$
and $b_\ell(d)$ the number simultaneously allowed at $n,n+d$.
In these counts allowed means nonzero modulo $\ell$. Put
$$
 K_{p,\ell}(d)=\frac{\ell b_\ell(d)}{a_\ell^2},\qquad
 K_p(d)=\prod_\ell K_{p,\ell}(d).
$$
Averaging a local factor over $d\bmod\ell$ gives one by counting
ordered pairs of allowed residues. At 2 and 3 there is a single
allowed residue, giving the combined factor $6\mathbf1_{6\mid d}$.
At $p$ the forbidden residue is zero, giving
$$
 K_{p,p}(d)=\frac{p(p-2)}{(p-1)^2}
       \left(1+\frac{\mathbf1_{p\mid d}}{p-2}\right).
$$
For $\ell\ge5$, $\ell\ne p$, put $u=-h/p\bmod\ell$. The forbidden
set is $\{0,u,-d,u-d\}$. It has size 2 for $d=0$ modulo $\ell$,
3 for $d=\pm u$, and 4 otherwise. Consequently
$$
 K_{p,\ell}(d)=
 \left(1-\frac4{(\ell-2)^2}\right)
 \left(1+\frac{2\mathbf1_{\ell\mid d}
     +\mathbf1_{\ell\mid pd-2}+\mathbf1_{\ell\mid pd+2}}{\ell-4}\right).
                                                               \tag{2}
$$
Only one indicator can be nonzero. This is independent of the
orientation. The constant product converges and only finitely
many indicators occur for each positive $d$.

### 1.2 What has to be bounded

Use **ordered** distinct indices, writing $d=|n-m|$. The local
prediction and the actual centered term are
$$
 \begin{aligned}
 Q_p&=\sum_{n\ne m\in I_p} K_p(d)w_p(n)w_p(m),\\
 \mathcal B_{\rm loc}&=\sum_p(Q_p/W_p-W_p),\\
 \mathcal B&=\sum_p\left(N_p(N_p-1)/W_p-2N_p+W_p\right).
 \end{aligned}
$$
Thus the residual in the experiment is exactly
$$
 \mathcal R=\mathcal B-\mathcal B_{\rm loc}
     =\sum_p\left(\frac{N_p(N_p-1)-Q_p}{W_p}-2(N_p-W_p)\right).
                                                               \tag{3}
$$
The linear correction uses the observed first moment. Dropping
it would presume control of the discrepancy in question.

For a version indexed by individual separations, put
$z_p(n)=f_p(n)-w_p(n)$ and
$$
 C_p(d)=\frac2{W_p}\sum_{n,n+d\in I_p}
 \left(z_p(n)z_p(n+d)-(K_p(d)-1)w_p(n)w_p(n+d)\right)
       \quad(1\le d<H_p).
$$
Expanding the product shows
$$
 \sum_{p,d} C_p(d)
 =\mathcal R+2\sum_p\frac{\sum_n z_p(n)w_p(n)}{W_p}
 =\mathcal R+O(\pi(P)).
$$
The last estimate uses $|z_p(n)|\le 1$ for large $X$.
Since $\mathcal V=\sum_p(N_p-W_p)^2/W_p=\sum_p N_p/W_p+\mathcal B$
and $\sum_p N_p/W_p\ll PL^2=o(Z)$, (1) gives
$$
 \boxed{\quad\mathcal V=o(Z)
 \quad\Longleftrightarrow\quad
 \limsup_{X\to\infty}\frac1Z\sum_{p,d} C_p(d)\le0.\quad}        \tag{4}
$$
By [the first-harmonic criterion](ALIGNMENT.md#6-the-remaining-question)
this is equivalent to absolute cancellation across prime rows.
It is sufficient for the original signed mixed-pair limit.

## 2. A restriction on actual prime pairs

For each $p$ choose any $T_p\subseteq\{1,\ldots,H_p-1\}$. Define
$\rho=\sum_p|T_p|/\sum_p H_p$. Then
$$
 \boxed{\quad\sum_p\sum_{d\in T_p}|C_p(d)|
              \ll \sqrt\rho\, Z+X^{2/3}L^{O(1)}.\quad}        \tag{5}
$$
In particular one can delete any $o(1)$ fraction of separations
in this measure in (4), even a choice made from the data.

### 2.1 Uniform local sums

For $1\le T\le X$ the following bounds hold uniformly in the rows.
$$
 \sum_{1\le d\le T}(K_p(d)-1)\ll L^4,\qquad
 \sum_{1\le d\le T}K_p(d)^2\ll T+L^8.                        \tag{6}
$$
The first bound is in absolute value. Truncate the Euler products
at $X^4$, well beyond $|pd\pm2|$ and $d$. This loses a relative
$O(X^{-4})$ on the nonzero entries. Expand the positive factors
in (2) and the analogous factor at $p$. Each choice of congruences
costs at most one in the interval count by the Chinese remainder
theorem. The sum of the coefficients, including the bounded
factors at the small primes, is
$\ll\prod_{5\le\ell\le X^4}(1+4/(\ell-4))\ll L^4$
by Mertens' theorem. The main coefficient is one by the local
mean identity. For the square the sum of coefficients costs
$O(L^8)$ since the local sum is $1+8/\ell+O(\ell^{-2})$ after
removing the constant. The local mean of the square is
$1+O(\ell^{-3})$ for $\ell\ge5$ by (2) and mean one, also at $p$.
This proves (6).

### 2.2 Four simultaneous prime tests

Let $A_p(d)=\sum_{n,n+d\in I_p} f_p(n)f_p(n+d)$. We claim
$$
 A_p(d)\ll (H_p-d)K_p(d)/L^4+X^{1/6}L^{O(1)}.               \tag{7}
$$
If $6\nmid d$ there are no hits since all four forms exceed 3.
Otherwise apply the [elementary block sieve](ALIGNMENT.md#21-a-common-truncation-argument)
on the interval of $H_p-d$ possible $n$. Use fixed sufficiently
large $s$, $k=4s+4$, $z=X^{1/(6k)}$, and sieve the four forms
through $z$. The proof there applies with at most four forbidden
classes per prime. In fact the local forbidden proportions are
$\le\min(4/\ell,4/5)$, so each block still has bounded sum of
proportions and survival bounded below. For a squarefree modulus
$r$ the endpoint cost is at most $4^{\omega(r)}$. Its sum through
$z^k$ is $O(X^{1/6}L^{O(1)})$ by comparison with the fourfold
divisor function. The survival product is
$$
 \prod_{\ell\le z} \frac{b_\ell(d)}\ell
   = \prod_{\ell\le z} (a_\ell/\ell)^2
            \prod_{\ell\le z} K_{p,\ell}(d)
   \ll L^{-4} K_p(d).
$$
Indeed the omitted local ratios are bounded below by
$1-O(1/\ell^2)$ even when there are collisions. Every desired
prime pair survives. This proves (7).

The same argument on one pair of forms gives
$N_p\ll H_p/L^2+X^{1/6}L^{O(1)}$. Expand $C_p(d)$, use these
two bounds, $w_p(n)\asymp L^{-2}$ and $W_p\asymp H_p/L^2$.
The sum over any selected separations in a row is bounded by
$$
 \sum_{d\in T_p}|C_p(d)|
 \ll L^{-2}\sum_{d\in T_p}(1+K_p(d))+X^{1/6}L^{O(1)} .
$$
The endpoint errors cost only this much because $|T_p|\le H_p$.
Cauchy–Schwarz and (6) give (5) after summing, since
$\sum H_p\asymp ZL^2$ and $PL^8=o(\sum H_p)$.

For instance the active separations $d\le \epsilon H_p$ cost
$O(\epsilon Z)+o(Z)$ by the first estimate in (6). Separations
with $K_p(d)>B$ cost $O(Z/B)+o(Z)$ for fixed $B\ge1$ by the
second. One can thus look for a leading discrepancy at long
separations with bounded local enhancement. Neither restriction
controls the sign in (4).

### 2.3 Restriction to admissible separations

Although $A_p(d)$ is zero unless $6\mid d$, the linear centering
in $C_p(d)$ can be nonzero at other separations. There is a way
to move the centering to admissible separations too. Set
$$
 C_p^*(d)=\frac{2}{W_p}\sum_{n,n+d\in I_p}
 \big[f_p(n)f_p(n+d)-K_p(d)\big(
    f_p(n)w_p(n+d)+w_p(n)f_p(n+d)-w_p(n)w_p(n+d)\big)\big].
$$
This vanishes identically for $6\nmid d$. For any fixed $n$,
apply (6) on each side of $n$ with the monotone $w_p$ weights.
It gives
$$
 \sum_{m\in I_p,\ m\ne n}(K_p(|m-n|)-1)w_p(m)\ll L^2.
$$
The change in the sum of centered terms is therefore
$O(L^2\sum_p\sum_n |z_p(n)|/W_p)=O(PL^4)=o(Z)$.
Thus (4) holds unchanged with $C_p^*$. So does (5), since
the linear terms acquire a factor $K_p(d)$ already allowed by
its proof. In particular it would suffice to prove the one-sided
bound for $C_p^*$ on $6\mid d$, $\epsilon H_p<d<H_p$,
$K_p(d)\le B$, with an upper error tending to zero as
$\epsilon\downarrow0$ and $B\to\infty$ after the upper limit
in $X$. The error bound for this change of centering is $o(Z)$.
It exceeds the finer scale of (1).

## 3. The missing zero separation

First average the local ratios as if $p$ were uniform on the
units modulo each $\ell\ge5$. Section 5 justifies this replacement
in the required **signed sum** over primes. For $\ell\nmid d$,
two of the $\ell-1$ possibilities give a cross collision. When
$\ell\mid d$ the factor does not depend on the unit. This gives
$$
 K_0(d)=C_0\,\mathbf1_{6\mid d}
          \prod_{\substack{\ell\mid d\\\ell\ge5}}
          (1+2/(\ell-3)),\qquad
 C_0=6\prod_{\ell\ge5}\left(1-\frac2{(\ell-1)(\ell-2)}\right).
                                                               \tag{8}
$$
In particular this is a product of local means. Its use does not
assume independence of real prime residues over large moduli.

### 3.1 An elementary divisor sum

Let $g(b)$ be supported on squarefree $b$ coprime to 6, with
$g(b)=\prod_{\ell\mid b}2/(\ell-3)$ there. Then
$$
 \frac{C_0}{6}\sum_b g(b)/b=1,\qquad
 C_0\sum_{b\le t}g(b)=\frac{(\log t)^2}{2\mathfrak S}
                       +O(\log(2t))\quad(t\ge1).             \tag{9}
$$
The first equality follows by multiplying local factors. For
the second, factor the Dirichlet series of $g$ as
$\zeta(1+s)^2G(s)$. At $\ell\ge5$ the remaining factor is
$(1+2\ell^{-s}/(\ell-3))(1-\ell^{-1-s})^2$.
The coefficients of $G$ are absolutely summable even with
a small positive power weight, by cancellation of the first-order
terms in $1/\ell$. Hence convolving with $\tau(n)/n$ gives (9)
using $\sum_{n\le t}\tau(n)/n=\tfrac12\log^2 t+O(\log(2t))$
by the harmonic sum twice. The constant $C_0G(0)=1/\mathfrak S$
follows prime by prime. At 2 and 3 the factor
$6(1-1/2)^2(1-1/3)^2=2/3$ accounts for the two smallest primes.
The same absolute convolution and $\sum_{n\le t}\tau(n)\ll t\log(2t)$
give
$$
 \sum_{b\le t}b g(b)\ll t\log(2t),\qquad
 \sum_{b>t}g(b)/b\ll\log(2t)/t.
$$
For the tail use dyadic intervals. In particular
$\sum_{d\le t}(K_0(d)-1)\ll\log^2(2t)$ by counting multiples
of $6b$.

### 3.2 Triangular averaging

For $a\le H$, writing $\theta=\{H/a\}$, direct summation gives
$$
 2\sum_{1\le j\le H/a}(1-aj/H)
       =H/a-1+(a/H)\theta(1-\theta).
$$
The $-1$ is important. The zero separation has been omitted
and the two orders of the pair have both been counted. Expand
(8) over $a=6b$ and use (9) on the three terms. The first is
$H+O(\log(2H))$ by the tail estimate, and the fractional part
costs $O(\log(2H))$. Thus
$$
 2\sum_{1\le d<H}(1-d/H)K_0(d)-H
       =-\frac{\log^2 H}{2\mathfrak S}+O(\log(2H)).           \tag{10}
$$

### 3.3 The actual lengths and weights

Call a row central if
$$
 P/L^8\le p\le P-P/L^8 .
$$
Here $F>24$ makes the lower endpoint exactly $p$. All these
primes have rows for large $X$, and uniformly
$$
 P/L^{A+10}\le H_p\le P L^8,\qquad
 w_p(n)=w_*\big(1+O_A(\log L/L)\big),\qquad
 w_*=\frac{2\mathfrak S}{L^2}.                              \tag{11}
$$
Indeed $pn+\max(h,0)<\min(X,p^{2/\alpha})$ suffices for the
upper cutoff. The available length before rounding is at least
$\min(X/p-p,\ p(p^{2/\alpha-2}-1))-O(1)$, giving (11).
The rows outside this range are $O(P/L^8)$ in number. Their
individual contribution to $\mathcal B_{\rm loc}$ is $O(L^2)$
by (6) and partial summation using the decreasing weights below.
The same is true with $K_0$.

For a central row write $H=H_p$ and $w_i=w_p(p+i)$ for
$0\le i<H$. Define, with value zero for $d\ge H$,
$$
 B_p(d)=\frac1{W_p}\sum_{0\le i<H-d}w_i w_{i+d},\qquad
 a_p(d)=B_p(d)-B_p(d+1).
$$
The sequence $B_p$ is decreasing and $B_p(0)\ll L^{-2}$.
For $0\le d<H$,
$$
 W_p a_p(d)= w_{H-1-d}w_{H-1}+
    \sum_{i=0}^{H-2-d} w_i(w_{i+d}-w_{i+d+1}).
$$
The second term is at most $w_0(w_0-w_{H-1})$. Hence
$a_p(d)=(w_*/H)(1+O_A(\log L/L))$. For any kernel $K$ the row
contribution has the exact form
$$
 2\sum_{1\le d<H} B_p(d)K(d)-W_p
  =-B_p(0)+2\sum_{1\le t<H}a_p(t)\sum_{1\le d\le t}(K(d)-1).
                                                               \tag{12}
$$
This avoids multiplying an error in the weights by the entire
main term. For $K_0$, the prefix bound after (9) permits
replacing $a_p(t)$ by $w_*/H$ and $B_p(0)$ by $w_*$, at cost
$O_A(\log L/L)$ per row. By (10) the answer is
$$
 -\frac{\log^2 H_p}{L^2}+O_A(\log L/L)
       =-\frac14+O_A(\log L/L).
$$
Thus the quarter comes from the two leading logarithms of
the spacing sum and $\log H_p\sim\tfrac12\log X$. It is
unrelated to the four projections of the Jacobi phase.

## 4. Averaging the inverse of the row prime

The remaining issue in (1) is that $K_p$ contains divisors of
$pd\pm2$, with $p$ prime. A distribution theorem for small
progressions alone would leave moduli as large as $P$ times
powers of $L$. We give the needed estimate here.

Write $e_m(t)=\exp(2\pi i t/m)$. For any fixed $C,D>0$, any
squarefree $m\le P L^C$ coprime to 6, any unit $a$ modulo $m$,
any interval $J\subseteq[P/L^8,P]$ and $0\le R<m$,
$$
 \sum_{\substack{p\in J\ \rm prime\\p\nmid m}}
 \left(\mathbf1_{1\le [a\bar p]_m\le R}
   -\frac{\#\{1\le j\le R:(j,m)=1\}}{\varphi(m)}\right)
       \ll_{C,D} P L^{-D}.                                  \tag{13}
$$
Brackets denote least nonnegative residues and the bar denotes
inversion. The case $m=1$ is zero. This also applies to an
initial interval of any length by cancelling complete periods.

### 4.1 Reduction to exponential sums

Expand the interval indicator in additive characters on
$\mathbb Z/m\mathbb Z$. The sum of the absolute normalized
coefficients is $O(\log(2m))$ by the geometric progression.
Subtract its uniform unit average term by term. The constant
term cancels. A frequency with reduced denominator $q\mid m$
gives a phase $e_q(c\bar p)$, $(c,q)=1$, with unit mean
$\mu(q)/\varphi(q)$. The restrictions at primes of $m/q$ cost
at most $O(L)$ prime terms. Use Siegel–Walfisz when $q\le L^B$,
where $B$ can be any sufficiently large fixed number. For larger
$q$ the unit mean itself is negligible since
$1/\varphi(q)\ll L/q$. It suffices to show
$$
 \sum_{\substack{j\in J\\(j,q)=1}}\Lambda(j)e_q(c\bar j)
       \ll_{C,D'} P L^{-D'}\qquad (L^B<q\le P L^C)            \tag{14}
$$
for any fixed $D'$ with $B$ sufficiently large. Remove prime
powers at cost $O(\sqrt P L^2)$ and use partial summation.
The constants can depend on the fixed log exponents.

We include the proof to cover both sides of $q=P$. It uses the
reciprocal sum method of [Korolev, Section 2](https://doi.org/10.1070/SM8939).
The length in his main theorem is bounded by the modulus. We
only need the bilinear argument near that endpoint.

### 4.2 Decomposition and the shorter moduli

Use Dirichlet convolution $*$, let $\mathbf1$ be the constant
sequence one and put $U=P^{1/5}$. Subscripts restrict support.
The identity
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le U}*\mathbf1
          +\Lambda_{\le U}
          +(\mu_{>U}*\mathbf1)*\Lambda_{>U}
$$
follows by splitting $\mu*\log$ and using $\log=\mathbf1*\Lambda$.
The isolated short term vanishes on $J$. In the first two
convolutions the outer product is at most $U^2$ and has
coefficient bounded by $O(\tau(j)L)$. For the inner interval
of length $Y$ the unweighted reciprocal sum with unit frequency
is bounded by
$$
 O(Y/q+1+2^{\omega(q)}\sqrt q\log(2q)).
$$
Complete periods give Ramanujan sums. Complete the remaining
interval by additive Fourier inversion and use
[Weil's bound, Harcos, Theorem 1](https://users.renyi.hu/~gharcos/weil.pdf#page=1)
at each prime by the Chinese remainder theorem. A zero additive
coefficient gives a sum of magnitude one. Partial summation pays
for the possible logarithm. The total is
$\ll PL^{O(1)}/q+P^{9/10+o(1)}$, which suffices.

In the last convolution split the variables into dyadic intervals
of sizes $M,N$ with $M,N\gg P^{1/5}$ and
$P/L^{O(1)}\ll MN\ll P$. The coefficients have modulus at most
$\tau(j)L$. One can use rectangles with only a log-power loss.
Indeed subdivide into a geometric mesh of relative width
$L^{-E}$ and keep the cells inside the product restriction.
For a given dyadic box the cells meeting either hyperbola have
$O(MN L^{-E}+M+N)$ integer points by summing in one variable.
Cauchy–Schwarz and $\sum_{j\le t}\tau(j)^2\ll t\log^3(2t)$
make this error negligible for $E$ large after $D'$. Choose $B$
after the mesh.

On one rectangle the sum is
$T=\sum_{x,y}\alpha_x\beta_y e_q(c\bar x\bar y)$, with zero
coefficients on nonunits. First suppose $q\le P/L^B$.
Group by inverse residues and use the Fourier matrix norm
$\sqrt q$. Each residue has multiplicity at most $1+2M/q$
or $1+2N/q$. The second moments of the original coefficients yield
$$
 |T|\ll MN L^{O(1)}
       \left(\frac q{MN}+\frac1M+\frac1N+\frac1q\right)^{1/2}.
$$
This suffices since $q>L^B$.

### 4.3 Moduli close to the length

Now $P/L^B<q\le PL^C$. Both variables are below $q$ and
$M,N\ll P^{4/5}$. Let $J_q(Y)$ count ordered quadruples of
units in $[1,Y]$ with equal sums of two inverses modulo $q$.
For $Y\ll P^{4/5}$ we need
$$
 J_q(Y)\ll P^{o(1)}Y^2(1+Y^{3/2}/\sqrt q).                  \tag{15}
$$
For each sum $\lambda$ count representations by $x,y$. There
are at most $Y$, and $Y^2$ in total over all sums. Dirichlet
approximation supplies integers
$1\le t\le T_0=\lfloor\sqrt{Yq}\rfloor$,
$|s|\ll q/T_0$, $s\equiv t\lambda\bmod q$.
If $s\ne0$, then
$$
 sxy-t(x+y)=kq,\qquad
 (sx-t)(sy-t)=t^2+skq.
$$
There are $O(1+Y^2/T_0+YT_0/q)$ possible $k$. The right side
cannot be zero since $q$ is squarefree and $0<t<q$. The divisor
bound gives $P^{o(1)}$ pairs for each $k$, proving the required
contribution by multiplication by the total number of pairs.
If $s=0$, then $g=(\lambda,q)\ge q/T_0$ and $g\mid x+y$.
There are $O(Y^2/g)$ pairs for a given $g\le2Y$, and none above
$2Y$. Each pair determines $\lambda$. Sum over the $P^{o(1)}$
divisors $g$ and multiply by the trivial maximum $Y$ for the
second representation. This costs $O(P^{o(1)}Y^3T_0/q)$,
also within (15).

For clarity, Cauchy–Schwarz first in $x$ and then in the pair
$y_1,y_2$ gives
$$
 |T|^4\ll P^{o(1)} M^2 N^2
  \sum_{y_1,y_2}\left|\sum_x
     e_q(c\bar x(\bar y_1-\bar y_2))\right|^2
$$
where the variables are restricted to units in their intervals.
Expanding the square leaves a bilinear Fourier sum on differences
of inverses. The squared norms of their multiplicities are bounded
by $J_q(2M)$ and $J_q(2N)$ by rearranging the equality of
differences. The Fourier matrix norm gives
$$
 \left|\frac{T}{MN}\right|^8
 \ll P^{o(1)}\frac{qJ_q(2M)J_q(2N)}{(MN)^4}
 \ll P^{-3/10+o(1)}.
$$
Indeed $q/(MN)^2=P^{-1+o(1)}$, either single extra factor in
(15) costs at most $P^{7/10+o(1)}$, and their product term costs
$P^{1/2+o(1)}$. This completes (14) and (13).

## 5. From local unit averages to the prime rows

Here we prove the replacement required in Section 3. This step
uses cancellation **across row primes**, so it does not assert an
asymptotic for every single row.

### 5.1 The divisor expansion and its tail

Restrict to the central rows and $1\le d\le T_*=P L^8$.
Temporarily use the expression on the right of (2) also at
$\ell=p$. This changes the ratio by a relative
$O(1/p^2+\mathbf1_{p\mid d}/p)$ on its support. Since the ratios
are $O(L^4)$ by the coefficient bound in (6), the total change
over $d\le T_*$ is $O(L^{O(1)}/P)$ per row. Write $K'_p$ for
the resulting kernel and $C_4=6\prod_{\ell\ge5}(1-4/(\ell-2)^2)$.

Use squarefree $b,m$ coprime to each other and to 6. Write
$g_4(r)=\prod_{\ell\mid r}1/(\ell-4)$. On expanding (2),
choose $\ell\mid b$ for a divisor of $d$ and $\ell\mid m$ for a
cross collision. For each of the $2^{\omega(m)}$ choices of
signs let $\rho$ be the class prescribed by $pd\equiv\pm2$ at
the primes of $m$. In this section $b$ denotes a divisor. The
corresponding term in $K'_p(d)$ is
$$
 C_4\,2^{\omega(b)} g_4(bm)\,
     \mathbf1_{6b\mid d}\,\mathbf1_{pd\equiv\rho\bmod m}.
                                                               \tag{16}
$$
In $K_0(d)$ the last indicator is replaced by
$\mathbf1_{(d,m)=1}/\varphi(m)$, by the local averaging in
(8). This expansion also follows directly by multiplication.

In **both** expansions one may restrict to $bm\le P L^C$
for sufficiently large fixed $C$, with total discarded mass
over $d\le T_*$ at most $O_D(L^{-D})$ in each row, for any
prescribed $D$. We give the tail details since a pointwise
divisor bound of size $P^{o(1)}$ would not justify a log cutoff.

For the averaged expansion sum first over $d$, using $T_*/(6b)$
multiples at most. Write $Y=P L^C$. Grouping by $r=bm$ bounds
the tail by
$$
 \ll T_* \sum_{r>Y}\frac{4^{\omega(r)}}{r^2}
                      \prod_{\ell\mid r}
                     \frac{\ell}{\ell-4}\frac{\ell}{\ell-1}
 \ll (T_*/Y)(\log(2Y))^{O(1)}
$$
on the squarefree support prime to 6, by Mertens' theorem,
$4^{\omega(r)}\le\tau_4(r)$ and dyadic summation.

For (16) with a fixed $p$, every contributing $bm$ divides
$D_d=d(pd-2)(pd+2)\le P^6$ for large $P$. The coefficient of
each choice in the tail is
$\ll 2^{\omega(b)}L^{O(1)}/Y$. Summing choices gives an upper
bound $L^{O(1)}5^{\omega(D_d)}/Y$. We claim
$$
 \sum_{d\le T_*}5^{\omega(D_d)}\ll T_* L^{O(1)}.
$$
To check it, discard the at most 24 prime factors above $P^{1/4}$
at constant cost. Partition the remaining distinct factors greedily
into blocks of product $\le P^{1/2}$, starting a new block when
that bound would be exceeded. Each finished block except possibly
the last has product $>P^{1/4}$. There are at most 25 blocks.
Some block contains at least a 25th of the remaining factors.
Hence $5^{\omega(D_d)}$ is bounded up to a constant by
$\sum_{e\mid D_d,\ e\le P^{1/2}}(5^{25})^{\omega(e)}$ over
squarefree $e$, including 1. There are at most
$3^{\omega(e)}$ possible classes of $d$ modulo $e$ since each
prime gives at most three roots, also at 2 and $p$. Summing
$O(3^{\omega(e)}T_*/e)$ with these weights gives the claim
by the Euler product. This very large log exponent is only for
an existence bound. Choose $C$ after the bound. The same
argument controls every prefix of the tail by positivity.

### 5.2 The discrepancy on a prefix

For **any** interval $J$ of central primes, any $t\le T_*$,
and every fixed $D>0$, we now have
$$
 \left|\sum_{p\in J}\sum_{d\le t}
       (K_p(d)-K_0(d))\right|\ll_D P L^{-D}.                \tag{17}
$$
The contribution of changing $K_p$ to $K'_p$ is negligible by
Section 5.1. In a term of (16) with $p\nmid m$, put $d=6bj$.
The new congruence is
$j\equiv \rho\overline{6b}\,\bar p\bmod m$ and the comparison
is $\mathbf1_{(j,m)=1}/\varphi(m)$. They have equal mass on
every complete period of $j$. For the last incomplete period
use (13), with $R$ the remainder of $\lfloor t/(6b)\rfloor$
modulo $m$. For primes $p\mid m$ the actual congruence is
impossible. The comparison count is at most $1+t/(6bm)$
by periods, which costs only a log power since $p\ge P/L^8$.
There are at most $O(L)$ such prime divisors per term.
The total sum of absolute coefficients, including the choices
of signs, is $\ll L^4$ as in (6). The saving in (13) is
arbitrary after fixing the cutoff. This proves (17).

### 5.3 Varying the interval and the logarithmic weights

We need the sum in (12), with weights that depend on the very
prime being averaged. Let $\operatorname{Var}_p$ denote total
variation along the increasing central primes. We will use
the following bound.
$$
 \sum_{1\le t\le T_*}
 \left(\sup_p |a_p(t)|+\operatorname{Var}_p a_p(t)\right)
       \ll L^{O_A(1)}.                                      \tag{18}
$$
Here $a_p(t)$ is zero beyond the row. We verify (18) including
the jumps of the exact prime-square cutoff.

Let $B(p)$ be the smaller of $P$ and the first prime $\ge p^{1/\alpha}$.
Then
$$
 H_p=\left\lfloor\frac{B(p)^2-1-\max(h,0)}p\right\rfloor-p+1
$$
in the central range. Indeed the first disallowed window starts
at $B(p)^2$. Monotonicity of $B(p)$, the product rule for
variation, and a rounding error of at most one per endpoint
give $\operatorname{Var}_p H_p\ll PL^8$.

Here are bounds for one step $p\to p'$ with lengths $H,H'$.
Let $E=|p'-p|+|H'-H|$. In the following estimates each log
power has a fixed exponent depending at most on $A$.
Extend $w_i=w_p(p+i)$ up to $T_*$ before truncation. Differentiation
of its explicit formula on the central range gives
$$
 |w_i|\ll 1,\quad |\partial_p w_i|+|\partial_i w_i|
   \ll L^{O(1)}/P,\quad |\partial_p\partial_i w_i|
   \ll L^{O(1)}/P^2.
$$
The derivatives use real $p,i$ only in that formula.
Consequently $|W_{p'}-W_p|\ll E L^{O(1)}$, while
$W_p\gg P/L^{O_A(1)}$ by (11). In the expression for
$W_p a_p(t)$ following (11), the endpoint product changes by
$O(E L^{O(1)}/P)$ for each $t<\min(H,H')$. The summands on
the common range change by $O(E L^{O(1)}/P^2)$ each, and
at most $|H'-H|$ additional summands have size
$O(L^{O(1)}/P)$. Dividing by $W_p$ and allowing its change gives
$|a_{p'}(t)-a_p(t)|\ll E L^{O_A(1)}/P^2$ there.
The remaining $|H'-H|$ indices cost $O(L^{O_A(1)}/P)$ each.
Sum first in $t$, then over steps, using the variation bound
for $H_p$. The supremum term follows from (11) and the formula
for $a_p$. This proves (18).

Apply summation by parts in $p$ for each $t$ in (12) using
(17) and (18). The signed change from $K_p$ to $K_0$ across
central rows is $O_D(P L^{-D})$ for every fixed $D$.
The omitted rows cost $O(P/L^6)$ by Section 3.3. We conclude
$$
 \mathcal B_{\rm loc}=-\frac{\pi(P)}4+
           O_A\left(\pi(P)\frac{\log L}{L}\right)
$$
by the prime number theorem. This proves (1). In particular
the sign is eventually negative in the local model. Nothing
in the unit averaging argument replaces the actual joint prime
indicator by that model.

## 6. Numerical comparison

[The data](checks/shared_prime.csv) keep $\alpha=0.99$, $p>43$
and the original window cutoff as in the
[previous experiment](ALIGNMENT.md#5-numerical-check). There is no
lower product cutoff here. Both rows of a given endpoint use the
same three constant products through five million. All varying
prime factors of $d(pd-2)(pd+2)$ are included. The two orientations
use the indicated sign of the gap in the weights and prime tests.

Each numerical column below is divided by the **number of rows**.
The observed column is $\mathcal B$ using the weights from Section 1.
The local column is $\mathcal B_{\rm loc}$. The unit average uses
$K_0$ in place of $K_p$. The final column takes the absolute value
of (3) in each row before averaging.

| $P$ | Side | Observed | Local | Unit average | Residual | Mean absolute residual |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 1009 | CP | -0.163167 | -0.272164 | -0.271940 | 0.108997 | 0.841049 |
| 1009 | PC | -0.519236 | -0.272166 | -0.271945 | -0.247070 | 0.814332 |
| 3163 | CP | -0.269730 | -0.278008 | -0.278079 | 0.008278 | 0.759136 |
| 3163 | PC | -0.367732 | -0.278009 | -0.278081 | -0.089723 | 0.769389 |
| 9973 | CP | -0.311930 | -0.281466 | -0.281505 | -0.030463 | 0.694876 |
| 9973 | PC | -0.317509 | -0.281467 | -0.281506 | -0.036042 | 0.732097 |
| 31607 | CP | -0.272234 | -0.286102 | -0.286121 | 0.013868 | 0.709904 |
| 31607 | PC | -0.305197 | -0.286102 | -0.286122 | -0.019095 | 0.696850 |
| 100003 | CP | -0.283621 | -0.288933 | -0.288957 | 0.005312 | 0.699958 |
| 100003 | PC | -0.289763 | -0.288933 | -0.288957 | -0.000830 | 0.700679 |

At $P=100003$ the local term is about $-0.289$ per row in both
orientations. The two observed means differ from their predictions
by about $0.0053$ and $-0.0008$. The mean absolute residual is
about $0.70$ in each orientation. The agreement in the signed
mean is much closer than it is in individual rows. The successive
endpoints share observations. The finite values of the model
even move farther from $-1/4$ over these sizes. Formula (11)
only controls the lengths asymptotically.

The old values used a finite $S_v$ and were divided by total model
mass. Recomputing both the weights and the normalization is necessary
for a comparison on this finer scale. Truncating the constant
products at $M$ costs a relative $O(1/M)$ in each positive product
by comparison with $\sum_{n>M}(n-2)^{-2}$. The local term itself
subtracts two quantities of the order of the mean row weight.
The displayed digits describe the specified computation, with no
claim of that precision for the infinite products.

### Reproduction and verification

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/shared_prime.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/shared_prime.py) reuses the segmented row
sieve for $N_p$. For $d=6j$ it sieves $j$, $3pj-1$ and $3pj+1$
to form (2). The weighted sums at each separation are computed
by zero-padded Fourier autocorrelation, so opposite ends of an
interval are never paired by wraparound. [Tests](checks/test_shared_prime.py)
compare the local factors with residue enumeration, the convolution
with ordered pair enumeration, the triangle and unit counts with
finite sums, and all ten hit counts with the alignment data.

[MixedSharedPrime.lean](BitstringSieve/MixedSharedPrime.lean)
checks the forbidden classes and their cardinalities, the local
factor identities, triangular sum, integer factorization used
in (15), finite centering and distinct-index formulas, the
sparse-set Cauchy bound and a conditional variance equivalence.
The sieve, reciprocal prime sums and asymptotic evaluation in (1)
are outside Lean. The missing step is the signed upper estimate
in (4) for the actual prime indicators.

The [next study](PRIME_STEPS.md) shows that the same variance can
be recovered from a sparse set of separations $d=6kr$ with $r$
prime, using weights that grow with the multiplier and the prime.
It gives an equivalent signed test and a separate sufficient test
on powers of a primorial.
